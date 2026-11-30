import MarkovScattering.ParticleDiracLineResponse

namespace MarkovScattering.ParticleDiracLine

open scoped BigOperators Matrix

noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem responseWord_scaled (G : Finset J → SpinMatrix) (V : J → SpinMatrix)
    (u : Spinor) (z : J → ℂ) (l : List J) (hl : l.Nodup) :
    responseWord G (fun j => z j • V j) u l =
      (∏ j ∈ l.toFinset, z j) • responseWord G V u l := by
  induction l with
  | nil => simp [responseWord]
  | cons j t ih =>
    have hnot : j ∉ t.toFinset := fun h => (List.nodup_cons.mp hl).1 (List.mem_toFinset.mp h)
    rw [responseWord, ih (List.nodup_cons.mp hl).2, List.toFinset_cons, Finset.prod_insert hnot,
      responseWord]
    simp only [List.toFinset_cons, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul]
    rw [mul_comm (∏ j ∈ t.toFinset, z j) (z j)]

omit [Fintype J] in
theorem responseOrders_scaled (G : Finset J → SpinMatrix) (V : J → SpinMatrix)
    (u : Spinor) (z : J → ℂ) (T : Finset J) :
    responseOrders G (fun j => z j • V j) u T =
      (∏ j ∈ T, z j) • responseOrders G V u T := by
  rw [responseOrders, responseOrders, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l hl
  obtain ⟨hn,he⟩ := (mem_orders T l).mp hl
  rw [responseWord_scaled _ _ _ _ _ hn, he]

/-- In the independently sourced inverse, the response at subset `T` is exactly
multilinear, with one copy of each distinct external source coordinate in `T`. -/
theorem affineSourcedInverse_scaled (D G : Finset J → SpinMatrix) (V : J → SpinMatrix)
    (u : Spinor) (z : J → ℂ) (hDG : ∀ S, D S * G S = 1) (h₀ : D ∅ = 1) (T : Finset J) :
    (fun i => ((sourcedKinetic D (affineSource (fun j => z j • V j)))⁻¹ *ᵥ
      sourceBoundary u) (i,T)) =
    (∏ j ∈ T, z j) • (fun i =>
      ((sourcedKinetic D (affineSource V))⁻¹ *ᵥ sourceBoundary u) (i,T)) := by
  rw [affineSourcedInverse_eq_orders D G _ u hDG h₀,
    affineSourcedInverse_eq_orders D G _ u hDG h₀]
  exact responseOrders_scaled G V u z T

end
end MarkovScattering.ParticleDiracLine
