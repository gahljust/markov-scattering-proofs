import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Basic

/-!
Two endpoint updates whose pair compositions are full exchange and whose
overlapping triple updates commute determine a product of two registers.
The proof does not assume the individual updates are involutions.
-/

namespace MarkovScattering.ParticleInternalAlgebra

variable {X A B : Type*}

abbrev Pair (X : Type*) := X × X

abbrev Triple (X : Type*) := X × X × X

def on12 (p : Pair X → Pair X) (xyz : Triple X) : Triple X :=
  ((p (xyz.1, xyz.2.1)).1, (p (xyz.1, xyz.2.1)).2, xyz.2.2)

def on23 (q : Pair X → Pair X) (xyz : Triple X) : Triple X :=
  (xyz.1, (q xyz.2).1, (q xyz.2).2)

def firstEndpoint (p : Pair X → Pair X) (x y : X) : X := (p (x, y)).1

def Column (f : X → X → X) :=
  {c : X → X // ∃ y, (fun x => f x y) = c}

def column (f : X → X → X) (y : X) : Column f := ⟨fun x => f x y, ⟨y, rfl⟩⟩

def swapLeft (x y : A × B) : Pair (A × B) := ((y.1, x.2), (x.1, y.2))

def swapRight (x y : A × B) : Pair (A × B) := ((x.1, y.2), (y.1, x.2))

def returnCount [Fintype X] [DecidableEq X] (p : X → X) : ℕ :=
  (Finset.univ.filter fun x => p x = x).card

private theorem commutes_full_swap (p q : Pair X → Pair X)
    (pq : ∀ z, p (q z) = z.swap) (qp : ∀ z, q (p z) = z.swap) (z : Pair X) :
    p z.swap = (p z).swap := by
  rw [← qp z, pq (p z)]

private theorem endpoint_pair (p : Pair X → Pair X)
    (commutes : ∀ z, p z.swap = (p z).swap) (x y : X) :
    p (x, y) = (firstEndpoint p x y, firstEndpoint p y x) := by
  refine Prod.ext ?_ ?_
  · rfl
  · exact (congrArg Prod.fst (commutes (x, y))).symm

/-- Full pair exchange in either composition order, fixed equal inputs
for the first update, and mixed overlapping triple commutation suffice
to reconstruct the two independent partial exchanges. -/
theorem reconstruct_partial_exchange (p q : Pair X → Pair X)
    (pq : ∀ z, p (q z) = z.swap) (qp : ∀ z, q (p z) = z.swap)
    (diag : ∀ x, p (x, x) = (x, x))
    (overlap : ∀ z, on12 p (on23 q z) = on23 q (on12 p z)) :
    ∃ frame : X ≃ Column (firstEndpoint p) × Column (firstEndpoint q),
      (∀ x y, (frame ((p (x, y)).1), frame ((p (x, y)).2)) = swapLeft (frame x) (frame y)) ∧
      (∀ x y, (frame ((q (x, y)).1), frame ((q (x, y)).2)) = swapRight (frame x) (frame y)) := by
  let f := firstEndpoint p
  let g := firstEndpoint q
  have hp (x y : X) : p (x, y) = (f x y, f y x) :=
    endpoint_pair p (commutes_full_swap p q pq qp) x y
  have hq (x y : X) : q (x, y) = (g x y, g y x) :=
    endpoint_pair q (commutes_full_swap q p qp pq) x y
  have fd (x : X) : f x x = x := congrArg Prod.fst (diag x)
  have gd (x : X) : g x x = x := by
    have hh := qp (x, x)
    rw [diag x] at hh
    exact congrArg Prod.fst hh
  have f_g (x y : X) : f (g x y) (g y x) = y := by
    have h := pq (x, y)
    rw [hq] at h
    exact congrArg Prod.fst h
  have g_f (x y : X) : g (f x y) (f y x) = y := by
    have h := qp (x, y)
    rw [hp] at h
    exact congrArg Prod.fst h
  have col_f_g (x y : X) : column f (g x y) = column f x := by
    apply Subtype.ext
    funext z
    exact congrArg (fun xyz : Triple X => xyz.1) (overlap (z, x, y))
  have col_g_f (x y : X) : column g (f x y) = column g x := by
    apply Subtype.ext
    funext z
    have h := congrArg (fun xyz : Triple X => xyz.2.2) (overlap (y, x, z))
    change (q (x, z)).2 = (q ((p (y, x)).2, z)).2 at h
    rw [hp, hq, hq] at h
    exact h.symm
  have col_f_f (x y : X) : column f (f x y) = column f y := by
    have h := col_f_g (f x y) (f y x)
    rw [g_f] at h
    exact h.symm
  have col_g_g (x y : X) : column g (g x y) = column g y := by
    have h := col_g_f (g x y) (g y x)
    rw [f_g] at h
    exact h.symm
  let decode (x : X) := (column f x, column g x)
  have decode_f (x y : X) : decode (f x y) = (column f y, column g x) :=
    Prod.ext (col_f_f x y) (col_g_f x y)
  have decode_g (x y : X) : decode (g x y) = (column f x, column g y) :=
    Prod.ext (col_f_g x y) (col_g_g x y)
  have injective : Function.Injective decode := by
    intro x y h
    have hf : (fun z => f z x) = fun z => f z y :=
      congrArg (fun v => v.1.val) h
    have hg : (fun z => g z x) = fun z => g z y :=
      congrArg (fun v => v.2.val) h
    have hxy : f x y = x := (congrFun hf x).symm.trans (fd x)
    have hyx : f y x = y := (congrFun hf y).trans (fd y)
    have hgxy : g x y = x := (congrFun hg x).symm.trans (gd x)
    have hprod := g_f x y
    rw [hxy, hyx, hgxy] at hprod
    exact hprod
  have surjective : Function.Surjective decode := by
    rintro ⟨⟨_, ⟨y, rfl⟩⟩, ⟨_, ⟨x, rfl⟩⟩⟩
    exact ⟨f x y, decode_f x y⟩
  refine ⟨Equiv.ofBijective decode ⟨injective, surjective⟩, ?_, ?_⟩
  · intro x y
    rw [hp]
    exact Prod.ext (decode_f x y) (decode_f y x)
  · intro x y
    rw [hq]
    exact Prod.ext (decode_g x y) (decode_g y x)

/-- Any genuine product frame passes the overlapping-triple test. -/
theorem overlap_of_product_frame {p q : Pair X → Pair X} (e : X ≃ A × B)
    (hp : ∀ x y, (e ((p (x, y)).1), e ((p (x, y)).2)) = swapLeft (e x) (e y))
    (hq : ∀ x y, (e ((q (x, y)).1), e ((q (x, y)).2)) = swapRight (e x) (e y))
    (xyz : Triple X) : on12 p (on23 q xyz) = on23 q (on12 p xyz) := by
  let frame : Triple X ≃ Triple (A × B) := Equiv.prodCongr e (Equiv.prodCongr e e)
  let left (z : Pair (A × B)) := swapLeft z.1 z.2
  let right (z : Pair (A × B)) := swapRight z.1 z.2
  have h12 (z : Triple X) : frame (on12 p z) = on12 left (frame z) := by
    obtain ⟨x, y, z⟩ := z
    have hfirst := congrArg Prod.fst (hp x y)
    have hsecond := congrArg Prod.snd (hp x y)
    exact Prod.ext hfirst (Prod.ext hsecond rfl)
  have h23 (z : Triple X) : frame (on23 q z) = on23 right (frame z) := by
    obtain ⟨x, y, z⟩ := z
    exact Prod.ext rfl (hq y z)
  apply frame.injective
  rw [h12, h23, h23, h12]
  rfl

private theorem equivalent_factor {C : Type*} (key : X → A) (readout : X → C)
    (keyOnto : Function.Surjective key) (readoutOnto : Function.Surjective readout)
    (equivalent : ∀ x y, readout x = readout y ↔ key x = key y) :
    ∃ e : A ≃ C, ∀ x, e (key x) = readout x := by
  classical
  choose chooseX correct using keyOnto
  let map (a : A) := readout (chooseX a)
  have hmap (x : X) : map (key x) = readout x :=
    (equivalent _ _).2 (correct (key x))
  have injective : Function.Injective map := by
    intro a b h
    have heq := (equivalent _ _).1 h
    rw [correct, correct] at heq
    exact heq
  have surjective : Function.Surjective map := by
    intro c
    obtain ⟨x, rfl⟩ := readoutOnto c
    exact ⟨key x, hmap x⟩
  exact ⟨Equiv.ofBijective map ⟨injective, surjective⟩, hmap⟩

/-- On a nonempty register every product frame identifies exactly the
same factors, up to separate relabeling of those factors. -/
theorem product_frame_unique [Nonempty X] {p q : Pair X → Pair X} (e : X ≃ A × B)
    (hp : ∀ x y, (e ((p (x, y)).1), e ((p (x, y)).2)) = swapLeft (e x) (e y))
    (hq : ∀ x y, (e ((q (x, y)).1), e ((q (x, y)).2)) = swapRight (e x) (e y)) :
    ∃ (a : A ≃ Column (firstEndpoint p)) (b : B ≃ Column (firstEndpoint q)),
      ∀ x, a (e x).1 = column (firstEndpoint p) x ∧ b (e x).2 = column (firstEndpoint q) x := by
  let x₀ : X := Classical.choice inferInstance
  have pFirst (z x : X) : e (firstEndpoint p z x) = ((e x).1, (e z).2) :=
    congrArg Prod.fst (hp z x)
  have qFirst (z x : X) : e (firstEndpoint q z x) = ((e z).1, (e x).2) :=
    congrArg Prod.fst (hq z x)
  have keyA : Function.Surjective (fun x => (e x).1) := by
    intro a
    exact ⟨e.symm (a, (e x₀).2), by simp⟩
  have keyB : Function.Surjective (fun x => (e x).2) := by
    intro b
    exact ⟨e.symm ((e x₀).1, b), by simp⟩
  have onto (f : X → X → X) : Function.Surjective (column f) := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    exact ⟨x, rfl⟩
  have eqA (x y : X) :
      column (firstEndpoint p) x = column (firstEndpoint p) y ↔ (e x).1 = (e y).1 := by
    constructor
    · intro h
      have heq := congrArg (fun c : Column (firstEndpoint p) => e (c.val x₀)) h
      change e (firstEndpoint p x₀ x) = e (firstEndpoint p x₀ y) at heq
      rw [pFirst, pFirst] at heq
      have hf := congrArg Prod.fst heq
      exact hf
    · intro h
      apply Subtype.ext
      funext z
      apply e.injective
      change e (firstEndpoint p z x) = e (firstEndpoint p z y)
      rw [pFirst, pFirst, h]
  have eqB (x y : X) :
      column (firstEndpoint q) x = column (firstEndpoint q) y ↔ (e x).2 = (e y).2 := by
    constructor
    · intro h
      have heq := congrArg (fun c : Column (firstEndpoint q) => e (c.val x₀)) h
      change e (firstEndpoint q x₀ x) = e (firstEndpoint q x₀ y) at heq
      rw [qFirst, qFirst] at heq
      have hs := congrArg Prod.snd heq
      exact hs
    · intro h
      apply Subtype.ext
      funext z
      apply e.injective
      change e (firstEndpoint q z x) = e (firstEndpoint q z y)
      rw [qFirst, qFirst, h]
  obtain ⟨a, ha⟩ := equivalent_factor (fun x => (e x).1)
    (column (firstEndpoint p)) keyA (onto _) eqA
  obtain ⟨b, hb⟩ := equivalent_factor (fun x => (e x).2)
    (column (firstEndpoint q)) keyB (onto _) eqB
  exact ⟨a, b, fun x => ⟨ha x, hb x⟩⟩

end MarkovScattering.ParticleInternalAlgebra
