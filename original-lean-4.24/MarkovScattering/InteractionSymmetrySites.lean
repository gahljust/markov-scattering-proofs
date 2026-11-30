import MarkovScattering.InteractionSymmetryObservation
import Mathlib.Algebra.BigOperators.Fin

/-! Realize the triangle symmetry as permutations of three sites. Its
pointwise product fixes the interaction and its relative channel coefficients. -/

namespace MarkovScattering.InteractionSymmetry
open scoped BigOperators
noncomputable section

def siteRotation : Fin 3 → Fin 3 := ![1,2,0]
def siteReflection : Fin 3 → Fin 3 := ![0,2,1]

def siteCoordinates (x : Doublet) : Fin 3 → ℝ :=
  ![x.1+x.2, x.1-2*x.2, x.2-2*x.1]

def doubletFromSites (f : Fin 3 → ℝ) : Doublet :=
  ((f 0-f 2)/3,(f 0-f 1)/3)

theorem siteCoordinates_sum (x : Doublet) : ∑ i, siteCoordinates x i = 0 := by
  rw [Fin.sum_univ_three]
  simp [siteCoordinates]
  ring

theorem doubletFromSites_siteCoordinates (x : Doublet) :
    doubletFromSites (siteCoordinates x) = x := by
  apply Prod.ext <;> simp [siteCoordinates, doubletFromSites] <;> ring

theorem siteCoordinates_doubletFromSites (f : Fin 3 → ℝ) (h : ∑ i, f i = 0) :
    siteCoordinates (doubletFromSites f) = f := by
  rw [Fin.sum_univ_three] at h
  funext i
  fin_cases i <;> simp [siteCoordinates, doubletFromSites] <;> linarith

theorem siteCoordinates_rotation (x : Doublet) (i : Fin 3) :
    siteCoordinates (rotation x) i = siteCoordinates x (siteRotation i) := by
  fin_cases i <;> simp [siteCoordinates, rotation, siteRotation] <;> ring

theorem siteCoordinates_reflection (x : Doublet) (i : Fin 3) :
    siteCoordinates (reflection x) i = siteCoordinates x (siteReflection i) := by
  fin_cases i <;> simp [siteCoordinates, reflection, siteReflection]; ring

/-- In the site-local algebra, doublet inputs multiply to the singlet and
doublet prescribed by symmetry. This concrete interaction fixes their
relative coefficients; the sign channel vanishes by commutativity. -/
theorem site_product (x y : Doublet) (i : Fin 3) :
    siteCoordinates x i * siteCoordinates y i =
      2 * trivialTensor x y - siteCoordinates (doubletTensor x y) i := by
  fin_cases i <;> simp [siteCoordinates, trivialTensor, doubletTensor] <;> ring

theorem site_product_singlet (x y : Doublet) :
    (∑ i, siteCoordinates x i * siteCoordinates y i) / 3 = 2 * trivialTensor x y := by
  simp_rw [site_product]
  rw [Finset.sum_sub_distrib, siteCoordinates_sum]
  simp

end
end MarkovScattering.InteractionSymmetry
