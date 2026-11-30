import MarkovScattering.ParticleFamilyE8Readout
import MarkovScattering.ParticleBosonD5

/-! The two adjacent D5 branches in each E8 matter sector carry the
Cartesian vector and singlet. These are electroweak weight and reflection
assignments. A dynamical Higgs or spin identification requires further data. -/

namespace MarkovScattering.ParticleFamily.E8

open ParticleD5.Boson
open scoped BigOperators

abbrev VectorBranch (hand : Bool) := {x : Fin 27 // branch hand x = 1}

abbrev SingletBranch (hand : Bool) := {x : Fin 27 // branch hand x = 0}

private def vectorEntries (hand : Bool) (x : Fin 27) : Cartesian := fun i =>
  let w := d5Cartesian hand x i
  if w = 2 then .plus else if w = -2 then .minus else .zero

private theorem vector_entries_support : ∀ (hand : Bool) (x : VectorBranch hand),
    supportSize (vectorEntries hand x) = 1 := by decide

def vectorWeight (hand : Bool) (x : VectorBranch hand) : VectorWeight :=
  ⟨vectorEntries hand x, vector_entries_support hand x⟩

private theorem vectorWeight_bijective (hand : Bool) : Function.Bijective (vectorWeight hand) := by
  constructor
  · change ∀ x y : VectorBranch hand, vectorWeight hand x = vectorWeight hand y → x = y
    cases hand <;> decide
  · change ∀ y : VectorWeight, ∃ x : VectorBranch hand, vectorWeight hand x = y
    cases hand <;> decide

/-- The E8 10 is exactly the imported D5 weight carrier, in the same Cartesian
orientation. Unlike the half-spin chart this requires no sign convention change. -/
noncomputable def vectorEquiv (hand : Bool) : VectorBranch hand ≃ VectorWeight :=
  Equiv.ofBijective _ (vectorWeight_bijective hand)

theorem vector_coordinates : ∀ (hand : Bool) (x : VectorBranch hand) (j : Fin 5),
    d5Cartesian hand x j = 2 * ((vectorEquiv hand x).1 j).val := by
  change ∀ (hand : Bool) (x : VectorBranch hand) (j : Fin 5), d5Cartesian hand x j = 2 * ((vectorWeight hand x).1 j).val
  decide

private def negateEntry : Entry → Entry
  | .zero => .zero
  | .plus => .minus
  | .minus => .plus

/-- Port pairs in Bourbaki simple-root order e₃+e₄, e₃−e₄,
e₂−e₃, e₁−e₂, e₀−e₁. -/
def vectorSimplePorts (i : Fin 5) : Fin 5 × Fin 5 :=
  ![(3,4),(3,4),(2,3),(1,2),(0,1)] i

def vectorSimpleRoot (i : Fin 5) (j : Fin 5) : ℤ :=
  if j = (vectorSimplePorts i).1 then 1
  else if j = (vectorSimplePorts i).2 then (if i=0 then 1 else -1)
  else 0

/-- Signed permutation implementing the standard Cartesian reflection. -/
def vectorSimpleEntries (i : Fin 5) (x : Cartesian) : Cartesian := fun j =>
  let p := vectorSimplePorts i
  if j=p.1 then (if i=0 then negateEntry (x p.2) else x p.2)
  else if j=p.2 then (if i=0 then negateEntry (x p.1) else x p.1)
  else x j

theorem vector_simple_reflection_formula :
    ∀ (i : Fin 5) (x : VectorWeight) (k : Fin 5),
      (vectorSimpleEntries i x.1 k).val = (x.1 k).val -
        ((x.1 (vectorSimplePorts i).1).val +
          (if i=0 then 1 else -1) * (x.1 (vectorSimplePorts i).2).val) * vectorSimpleRoot i k := by
  decide

private theorem d5_preserves_branch (hand : Bool) (i : Fin 5) (x : Fin 27) :
    branch hand (d5Action hand i x) = branch hand x := by
  have h (b : Bool) : ∀ (j : Fin 5) (u : Fin 27),
      branch b (d5Action b j u) = branch b u := by
    cases b <;> decide
  exact h hand i x

def branchVectorAction (hand : Bool) (i : Fin 5) (x : VectorBranch hand) : VectorBranch hand :=
  ⟨d5Action hand i x, (d5_preserves_branch hand i x).trans x.2⟩

/-- All five observed D5 simple-root actions, including the signed pair,
agree with the original E8 generators on the vector branch. -/
theorem vector_d5_intertwines :
    ∀ (hand : Bool) (i : Fin 5) (x : VectorBranch hand),
      (vectorEquiv hand (branchVectorAction hand i x)).1 =
        vectorSimpleEntries i (vectorEquiv hand x).1 := by
  change ∀ hand i x, (vectorWeight hand (branchVectorAction hand i x)).1 =
    vectorSimpleEntries i (vectorWeight hand x).1
  decide

/-- The singlet is fixed by the original D5 simple reflections. -/
theorem singlet_fixed : ∀ (hand : Bool) (i : Fin 5) (x : SingletBranch hand),
    d5Action hand i x = x := by decide

theorem singlet_zero (hand : Bool) (x : SingletBranch hand) : d5Cartesian hand x = 0 :=
  (branch_shapes hand x).1 x.2

theorem singlet_unique : ∀ hand, Fintype.card (SingletBranch hand) = 1 := by decide

private theorem levi_preserves_vector (hand : Bool) (i : Fin 4) (x : VectorBranch hand) :
    branch hand (leviAction hand i x) = 1 := by
  have h (b : Bool) : ∀ (j : Fin 4) (u : VectorBranch b),
      branch b (leviAction b j u) = 1 := by cases b <;> decide
  exact h hand i x

def vectorLeviReflect (hand : Bool) (i : Fin 4) (x : VectorBranch hand) : VectorBranch hand :=
  ⟨leviAction hand i x, levi_preserves_vector hand i x⟩

/-- Root words implementing colour and weak reflections intertwine the
actual E8 vector and the established D5 vector walk. -/
theorem vector_levi_intertwines (hand : Bool) (i : Fin 4) (x : VectorBranch hand) :
    vectorEquiv hand (vectorLeviReflect hand i x) = ParticleD5.Boson.reflect i (vectorEquiv hand x) := by
  change vectorWeight hand (vectorLeviReflect hand i x) = ParticleD5.Boson.reflect i (vectorWeight hand x)
  have h (b : Bool) : ∀ (j : Fin 4) (u : VectorBranch b),
      vectorWeight b (vectorLeviReflect b j u) = ParticleD5.Boson.reflect j (vectorWeight b u) := by cases b <;> decide
  exact h hand i x

private theorem vector_levi_involutive (hand : Bool) (i : Fin 4) :
    Function.Involutive (vectorLeviReflect hand i) := by
  intro x
  apply (vectorEquiv hand).injective
  rw [vector_levi_intertwines, vector_levi_intertwines]
  exact (ParticleD5.Boson.walk 1 (fun _ => 1) (fun _ => zero_lt_one)).involutive i _

def vectorLeviWalk (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i) :
    ParticleWalk.Walk (VectorBranch hand) (Fin 4) where
  reflection i := ⟨vectorLeviReflect hand i, vectorLeviReflect hand i,
    vector_levi_involutive hand i, vector_levi_involutive hand i⟩
  involutive := vector_levi_involutive hand
  rate := rate
  nonneg i := (pos i).le
  total_pos := Finset.sum_pos (fun i _ => pos i) Finset.univ_nonempty

theorem vector_levi_kernel (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : VectorBranch hand) :
    (vectorLeviWalk hand rate pos).kernel x y =
      (ParticleD5.Boson.walk 1 rate pos).kernel (vectorEquiv hand x) (vectorEquiv hand y) := by
  classical
  unfold ParticleWalk.Walk.kernel
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have he : (vectorLeviWalk hand rate pos).reflection i x = y ↔
      (ParticleD5.Boson.walk 1 rate pos).reflection i (vectorEquiv hand x) = vectorEquiv hand y := by
    change vectorLeviReflect hand i x = y ↔ ParticleD5.Boson.reflect i (vectorEquiv hand x) = vectorEquiv hand y
    rw [← vector_levi_intertwines]
    exact ⟨congrArg (vectorEquiv hand), fun h => (vectorEquiv hand).injective h⟩
  by_cases h : (vectorLeviWalk hand rate pos).reflection i x = y
  · rw [if_pos h, if_pos (he.mp h)]
    rfl
  · rw [if_neg h, if_neg (fun hh => h (he.mpr hh))]

noncomputable def e8VectorSector (hand : Bool) (x : VectorBranch hand) : VectorSector :=
  vectorSector (vectorEquiv hand x)

theorem vector_levi_classes (hand : Bool) (rate : Fin 4 → ℝ) (pos : ∀ i, 0 < rate i)
    (x y : VectorBranch hand) :
    (vectorLeviWalk hand rate pos).Communicates x y ↔
      e8VectorSector hand x = e8VectorSector hand y := by
  let W := vectorLeviWalk hand rate pos
  let V := ParticleD5.Boson.walk 1 rate pos
  have hword (word : List (Fin 4)) (z : VectorBranch hand) :
      vectorEquiv hand (word.foldl (fun u i => W.reflection i u) z) =
        word.foldl (fun u i => V.reflection i u) (vectorEquiv hand z) := by
    induction word generalizing z with
    | nil => rfl
    | cons i word ih =>
      simp only [List.foldl_cons]
      rw [ih (W.reflection i z)]
      change _ = word.foldl _ (ParticleD5.Boson.reflect i (vectorEquiv hand z))
      rw [show vectorEquiv hand (W.reflection i z) = _ from vector_levi_intertwines hand i z]
  have he : W.Reaches x y ↔ V.Reaches (vectorEquiv hand x) (vectorEquiv hand y) := by
    rw [reaches_iff_word, reaches_iff_word]
    constructor
    · rintro ⟨word, hw, h⟩
      exact ⟨word, hw, (hword word x).symm.trans (congrArg (vectorEquiv hand) h)⟩
    · rintro ⟨word, hw, h⟩
      exact ⟨word, hw, (vectorEquiv hand).injective ((hword word x).trans h)⟩
  rw [W.communicates_iff_reaches, he, ← V.communicates_iff_reaches]
  exact vector_communicates_iff_sector rate pos _ _

theorem vector_sector_sizes (hand : Bool) (s : VectorSector) :
    (Finset.univ.filter fun x : VectorBranch hand => e8VectorSector hand x = s).card = s.size := by
  classical
  rw [← vector_sector_size]
  apply Finset.card_bij (fun x _ => vectorEquiv hand x)
  · intro x hx
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
  · intro x _ y _
    exact fun h => (vectorEquiv hand).injective h
  · intro y hy
    refine ⟨(vectorEquiv hand).symm y, ?_, (vectorEquiv hand).apply_symm_apply y⟩
    simpa [e8VectorSector] using hy


/-- The D5-normalized hypercharge and baryon-minus-lepton content on the 10. -/
theorem vector_charge_table (hand : Bool) (x : VectorBranch hand) :
    (sixY (vectorEquiv hand x).1, threeBL (vectorEquiv hand x).1) =
      (e8VectorSector hand x).charges :=
  vector_sector_charges (vectorEquiv hand x)

def expectedVectorElectric (s : VectorSector) : Finset ℤ :=
  match s with
  | .weakDoublet => {0,-3}
  | .conjugateWeakDoublet => {0,3}
  | .colourPartner => {1}
  | .conjugateColourPartner => {-1}

private theorem d5_vector_electric (s : VectorSector) :
    ((Finset.univ.filter fun x : VectorWeight => vectorSector x = s).image
      fun x => threeQ x.1) = expectedVectorElectric s := by
  cases s <;> decide

/-- The weak doublets have charges (0,−1) and (0,+1); colour partners
have charge ±1/3. The set is stated in units of one third. -/
theorem vector_electric_table (hand : Bool) (s : VectorSector) :
    ((Finset.univ.filter fun x : VectorBranch hand => e8VectorSector hand x = s).image
      fun x => threeQ (vectorEquiv hand x).1) = expectedVectorElectric s := by
  classical
  rw [← d5_vector_electric]
  ext q
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x,hx,hq⟩
    exact ⟨vectorEquiv hand x,hx,hq⟩
  · rintro ⟨x,hx,hq⟩
    exact ⟨(vectorEquiv hand).symm x, by simpa [e8VectorSector] using hx, by simpa using hq⟩

def vectorNeutralMultiplicity (s : VectorSector) : ℕ :=
  match s with
  | .weakDoublet | .conjugateWeakDoublet => 1
  | .colourPartner | .conjugateColourPartner => 0

private theorem d5_vector_neutral_count (s : VectorSector) :
    (Finset.univ.filter fun x : VectorWeight => vectorSector x = s ∧ threeQ x.1 = 0).card =
      vectorNeutralMultiplicity s := by
  cases s <;> decide

/-- Exactly one neutral weight per weak doublet and none in the colour pair. -/
theorem vector_neutral_count (hand : Bool) (s : VectorSector) :
    (Finset.univ.filter fun x : VectorBranch hand =>
      e8VectorSector hand x = s ∧ threeQ (vectorEquiv hand x).1 = 0).card =
      vectorNeutralMultiplicity s := by
  classical
  rw [← d5_vector_neutral_count]
  apply Finset.card_bij (fun x _ => vectorEquiv hand x)
  · intro x hx
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hx
  · intro x _ y _
    exact fun h => (vectorEquiv hand).injective h
  · intro y hy
    refine ⟨(vectorEquiv hand).symm y, ?_, (vectorEquiv hand).apply_symm_apply y⟩
    simpa [e8VectorSector] using hy

/-- All three families carry the exact vector weight carrier. -/
noncomputable def physicalVectorEquiv (hand : Bool) :
    PhysicalBranch hand 1 ≃ VectorWeight × Fin 3 :=
  (physicalBranchProduct hand 1).trans ((vectorEquiv hand).prodCongr (Equiv.refl _))

theorem physical_vector_count (hand : Bool) : Fintype.card (PhysicalBranch hand 1) = 30 := by
  rw [Fintype.card_congr (physicalVectorEquiv hand), Fintype.card_prod,
    weight_carrier_sizes.1, Fintype.card_fin]

theorem physical_singlet_count (hand : Bool) : Fintype.card (PhysicalBranch hand 0) = 3 := by
  rw [Fintype.card_congr (physicalBranchProduct hand 0), Fintype.card_prod,
    singlet_unique, Fintype.card_fin]

theorem physical_adjacent_count (hand : Bool) :
    Fintype.card (PhysicalBranch hand 0 ⊕ PhysicalBranch hand 1) = 33 := by
  rw [Fintype.card_sum, physical_singlet_count, physical_vector_count]

def vectorFamilyWalk (hand : Bool) (rD : Fin 4 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) :=
  productWalk (vectorLeviWalk hand rD pD) (a2Walk hand rA pA)

/-- A2 moves relate copies of each vector multiplet; they leave the
multiplet labels determined by the D5 colour/weak root words fixed. -/
theorem vectorFamily_communicates (hand : Bool) (rD : Fin 4 → ℝ) (pD : ∀ i, 0 < rD i)
    (rA : Fin 3 → ℝ) (pA : ∀ i, 0 < rA i) (x y : VectorBranch hand × Fin 3) :
    (vectorFamilyWalk hand rD pD rA pA).Communicates x y ↔
      e8VectorSector hand x.1 = e8VectorSector hand y.1 := by
  rw [vectorFamilyWalk, product_communicates_iff, vector_levi_classes]
  exact ⟨And.left, fun h => ⟨h, family_communicates hand rA pA _ _⟩⟩

/-- E6 Cartan direction commuting with D5. Its pairing distinguishes the
E6 singlet branch from an uncharged state of the full E6 system. -/
def e6GradeDirection : Coord := ![4,3,5,6,4,2,0,0]

theorem e6_grade_orthogonal : ∀ i : Fin 5,
    pairing e6GradeDirection (simple (d5Generator i)) = 0 := by decide

def e6Grade (hand : Bool) (u : Fin 27) : ℤ :=
  let p := matterPairingVector hand u
  4*p 0 + 3*p 1 + 5*p 2 + 6*p 3 + 4*p 4 + 2*p 5

/-- The 27 grades as 1₄ + 10₋₂ + 16₁, with all signs reversed in its
opposite sector. This is an E6 Cartan grade, distinct from D5 Y and B−L. -/
theorem e6_grade_table : ∀ (hand : Bool) (u : Fin 27),
    e6Grade hand u = -spinGrad hand * (![4,-2,1] : Fin 3 → ℤ) (branch hand u) := by
  decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
theorem e6_grade_pairing (hand : Bool) (x : MatterSector hand) :
    e6Grade hand (matterProduct hand x).1 = pairing (root x) e6GradeDirection := by
  have h (b : Bool) : (List.finRange 240).all (fun u => decide (component u = matterClass b →
      e6Grade b (matterIndex b u) = pairing (root u) e6GradeDirection)) = true := by
    cases b <;> decide
  exact (of_decide_eq_true ((List.all_eq_true.mp (h hand)) x.1 (by simp))) x.2


/-- Integer charge readings on actual twice-Cartesian E8 coordinates, in
units of (1/12,1/3,1/6) for (Y,B−L,Q). -/
def twiceCartesianCharges (w : Fin 5 → ℤ) : ℤ × ℤ × ℤ :=
  let C := w 0+w 1+w 2
  let W := w 3+w 4
  (2*C-3*W, C, C-3*w 4)

theorem vector_charges_from_raw (hand : Bool) (x : VectorBranch hand) :
    twiceCartesianCharges (d5Cartesian hand x) =
      (2*sixY (vectorEquiv hand x).1, threeBL (vectorEquiv hand x).1,
        2*threeQ (vectorEquiv hand x).1) := by
  unfold twiceCartesianCharges sixY threeBL threeQ colourSum weakSum
  rw [vector_coordinates hand x 0, vector_coordinates hand x 1, vector_coordinates hand x 2,
    vector_coordinates hand x 3, vector_coordinates hand x 4]
  simp only [Prod.mk.injEq]
  exact ⟨by omega, by omega, by omega⟩

theorem singlet_charge_zero (hand : Bool) (x : SingletBranch hand) :
    twiceCartesianCharges (d5Cartesian hand x) = (0,0,0) := by
  rw [singlet_zero]
  rfl

/-- None of the 10 reproduces the central charge pair of the D5
gluon-like or W-like root states. This reads charges, not spin. -/
theorem vector_not_gauge_root_charge (hand : Bool) (x : VectorBranch hand)
    (y : RootWeight) (hy : (rootSector y).hasGaugeCounterpart = true) :
    (sixY (vectorEquiv hand x).1, threeBL (vectorEquiv hand x).1) ≠
      (sixY y.1, threeBL y.1) := by
  obtain ⟨hy₁,hy₂⟩ := (gauge_root_iff_neutral_central_charges y).1 hy
  rw [hy₁,hy₂,vector_charge_table]
  cases e8VectorSector hand x <;> decide

theorem e6_grade_orthogonal_family : ∀ i : Fin 2, pairing e6GradeDirection (E8Data.familySimpleRows i) = 0 := by
  decide

end MarkovScattering.ParticleFamily.E8
