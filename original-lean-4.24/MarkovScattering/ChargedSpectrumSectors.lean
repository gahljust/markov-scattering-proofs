import MarkovScattering.ChargedSpectrumSites

/-! Exact selection rule when preparations are localized on disjoint closed
pieces of the same chain. The conclusion concerns the shared-site cubic
meeting protocol, at any number of external legs. -/
namespace MarkovScattering.ChargedSpectrum.Sites
noncomputable section
open Matrix WordPlanarTrees
variable {A C : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

def Blocks (label : A → C) (P : Matrix A A ℂ) := ∀ x y, label x ≠ label y → P x y = 0
def Supported (label : A → C) (c : C) (f : A → ℂ) := ∀ x, label x ≠ c → f x = 0

private def projector (label : A → C) [DecidableEq C] (c : C) : Matrix A A ℂ :=
  diagonal fun x => if label x = c then 1 else 0

theorem blocks_iff_projectors (label : A → C) [DecidableEq C] (P : Matrix A A ℂ) :
    Blocks label P ↔ ∀ c, projector label c * P = P * projector label c := by
  constructor
  · intro h c
    ext x y
    simp only [projector,diagonal_mul,mul_diagonal]
    by_cases same : label x=label y
    · rw [same,mul_comm]
    · simp [h x y same]
  · intro h x y hxy
    have he := congrArg (fun M : Matrix A A ℂ => M x y) (h (label x))
    simpa [projector,diagonal_mul,mul_diagonal,Ne.symm hxy] using he

theorem Blocks.inverse {label : A → C} {P : Matrix A A ℂ} (h : Blocks label P) : Blocks label P⁻¹ := by
  classical
  apply (blocks_iff_projectors label _).mpr
  intro c
  by_cases hu : IsUnit P.det
  · let D := projector label c
    have comm : D*P=P*D := (blocks_iff_projectors label _).mp h c
    calc
      D*P⁻¹ = (P⁻¹*P)*(D*P⁻¹) := by rw [nonsing_inv_mul _ hu,one_mul]
      _ = P⁻¹*(P*D)*P⁻¹ := by simp only [mul_assoc]
      _ = P⁻¹*(D*P)*P⁻¹ := by rw [comm]
      _ = (P⁻¹*D)*(P*P⁻¹) := by simp only [mul_assoc]
      _ = P⁻¹*D := by rw [mul_nonsing_inv _ hu,mul_one]
  · simp [nonsing_inv_apply_not_isUnit _ hu]

omit [Fintype A] in
theorem Blocks.kinetic {label : A → C} {P : Matrix A A ℂ} (h : Blocks label P) (offset scale s : ℝ) :
    Blocks label (kinetic P offset scale s) := by
  intro x y hxy
  have hne : x ≠ y := fun he => hxy (congrArg label he)
  change (((s-offset-scale:ℝ):ℂ) • (1 : Matrix A A ℂ) + (scale:ℂ) • P) x y = 0
  simp only [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,h x y hxy,smul_zero,add_zero]

omit [DecidableEq A] in
private theorem multiply_supported {label : A → C} {P : Matrix A A ℂ} (h : Blocks label P)
    {c : C} {f : A → ℂ} (hf : Supported label c f) : Supported label c (P *ᵥ f) := by
  intro x hx
  apply Finset.sum_eq_zero
  intro y _
  change P x y * f y = 0
  by_cases hy : label y = c
  · rw [h x y (fun he => hx (he.trans hy)),zero_mul]
  · rw [hf y hy,mul_zero]

omit [DecidableEq A] in
private theorem local_support {label : A → C} {R : Finset (Fin m) → Matrix A A ℂ}
    (blocks : ∀ S, Blocks label (R S)) (ext : ℕ → A → ℂ) (T : Tree m) {i k : ℕ} {c : C}
    (lo : i ≤ k) (hi : k < i+T.tips) (hk : Supported label c (ext k)) :
    Supported label c (siteDiagram R ext T i) ∧ Supported label c (siteBranch R ext T i) := by
  induction T generalizing i with
  | tip =>
    have he : i = k := by simp only [Tree.tips] at hi; omega
    subst k
    exact ⟨hk,hk⟩
  | node j L B hl hr =>
    have hd : Supported label c (siteDiagram R ext (.node j L B) i) := by
      intro x hx
      change siteBranch R ext L i x * siteBranch R ext B (i+L.tips) x = 0
      by_cases left : k < i+L.tips
      · rw [(hl lo left).2 x hx,zero_mul]
      · simp only [Tree.tips] at hi
        rw [(hr (by omega) (by omega)).2 x hx,mul_zero]
    exact ⟨hd,multiply_supported (blocks _) hd⟩

/-- Two external waves confined to distinct conserved closed sectors
cannot meet through this rule. Extra external waves and the choice of
outgoing mode are unrestricted. -/
theorem mixed_sector_observe_zero {P : Matrix A A ℂ} (F : Frame P) (label : A → C) (hb : Blocks label P)
    (offset scale : ℝ) (X : Finset (Fin m) → ℝ) (ext : ℕ → A → ℂ)
    (away : ∀ S, S.Nonempty → S ≠ Finset.univ → WordGeometry.Interval S →
      ∀ a, F.denominator offset scale (X S) a ≠ 0)
    {u v : ℕ} (hu : u < m+1) (hv : v < m+1) {c d : C} (hne : c ≠ d)
    (hc : Supported label c (ext u)) (hd : Supported label d (ext v)) (a : A) :
    SpeciesTree.observe (F.speciesData offset scale X ext) Finset.univ 0 a = 0 := by
  rw [observe_eq_site_resolvent F offset scale X ext away]
  apply Finset.sum_eq_zero
  intro T hT
  let R := fun S => (kinetic P offset scale (X S))⁻¹
  have blocks (S) : Blocks label (R S) := (hb.kinetic offset scale (X S)).inverse
  have ht : T.tips = m+1 := by
    rw [Tree.tips_eq,((mem_trees _ _).mp hT).junctions,Finset.card_univ,Fintype.card_fin]
  have huc := (local_support blocks ext T (i := 0) (Nat.zero_le u) (by simpa [ht] using hu) hc).1
  have hvd := (local_support blocks ext T (i := 0) (Nat.zero_le v) (by simpa [ht] using hv) hd).1
  have hz : siteDiagram R ext T 0 = 0 := by
    funext x
    by_cases h : label x = c
    · exact hvd x (fun hh => hne (h.symm.trans hh))
    · exact huc x h
  change (F.analyze *ᵥ siteDiagram R ext T 0) a = 0
  rw [hz,mulVec_zero]
  rfl

end
end MarkovScattering.ChargedSpectrum.Sites
