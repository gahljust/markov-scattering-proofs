import MarkovScattering.SpeciesTreeCut
import Mathlib.Tactic.NoncommRing
import Mathlib.Data.Matrix.Block

/-! Scalar minimal coupling on the finite space of labelled unmarked
photon subsets. A single marked photon connects the two momentum sectors.
The contact term is the off-diagonal part of the quadratic kinetic operator. -/

namespace MarkovScattering.SpeciesTree.Ward

open Matrix

noncomputable section

variable {I P : Type*} [Fintype I]

/-- Contraction of ordered components against a supplied Lorentz metric. -/
def contract [Fintype P] (g : I → I → ℂ) (X Y : I → Matrix P P ℂ) : Matrix P P ℂ :=
  ∑ μ, ∑ ν, g μ ν • (X μ * Y ν)

variable [Fintype P] [DecidableEq P]

/-- A momentum or polarization vector acts by scalar matrices. -/
def scalarComponents (p : I → ℂ) : I → Matrix P P ℂ :=
  fun μ => p μ • 1

/-- The minimally coupled charged scalar inverse propagator. The sign of
the metric and the mixed components are kept arbitrary. -/
def kinetic (g : I → I → ℂ) (m : ℂ) (X : I → Matrix P P ℂ) : Matrix P P ℂ :=
  contract g X X - m^2 • 1

/-- The part of the quadratic operator that changes from the incoming to
the outgoing marked sector. In block form, an insertion E changes the
off-diagonal block of XμXν by Xinμ Eν + Eμ Xoutν. -/
def marked (g : I → I → ℂ) (Xin Xout : I → Matrix P P ℂ)
    (e : I → ℂ) : Matrix P P ℂ :=
  contract g Xin (scalarComponents e) + contract g (scalarComponents e) Xout

/-- The full covariant component acts on two sectors, before and after
the marked photon has been inserted. The insertion is upper triangular. -/
def joinedComponents (Xin Xout : I → Matrix P P ℂ) (e : I → ℂ) :
    I → Matrix (P ⊕ P) (P ⊕ P) ℂ :=
  fun μ => Matrix.fromBlocks (Xin μ) (scalarComponents e μ) 0 (Xout μ)

/-- The marked transfer is literally the off-diagonal block of the
quadratic minimally coupled inverse propagator. -/
theorem joinedKinetic_marked (g : I → I → ℂ) (m : ℂ)
    (Xin Xout : I → Matrix P P ℂ) (e : I → ℂ) (s t : P) :
    kinetic g m (joinedComponents Xin Xout e) (.inl s) (.inr t) =
      marked g Xin Xout e s t := by
  simp [kinetic,joinedComponents,marked,contract,Matrix.fromBlocks_multiply,
    Matrix.one_apply_ne,Finset.sum_add_distrib,Matrix.sum_apply,mul_add]

/-- A longitudinal marked photon is the difference of the two scalar
inverse propagators, including the quadratic contact contribution. -/
theorem marked_longitudinal (g : I → I → ℂ) (m : ℂ) (Xin : I → Matrix P P ℂ) (k : I → ℂ) :
    marked g Xin (Xin + scalarComponents k) k =
      kinetic g m (Xin + scalarComponents k) - kinetic g m Xin := by
  simp only [marked,kinetic,sub_sub_sub_cancel_right,contract]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro μ _
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ν _
  rw [← smul_add,← smul_sub]
  congr 1
  simp only [Pi.add_apply]
  noncomm_ring

/-- The seagull term is forced when the marked photon is inserted into
the same quadratic kinetic operator as the unmarked potential. -/
theorem marked_eq_cubic_add_seagull (g : I → I → ℂ)
    (Din Dout A : I → Matrix P P ℂ) (e : I → ℂ) :
    marked g (Din+A) (Dout+A) e =
      marked g Din Dout e + contract g A (scalarComponents e) + contract g (scalarComponents e) A := by
  simp only [marked,contract,Pi.add_apply,add_mul,mul_add,smul_add,Finset.sum_add_distrib]
  abel

/-- Exact Ward cancellation for the on-shell endpoint currents of the
two adjacent momentum sectors. The boundary conditions are one left and
one right homogeneous kinetic equation. -/
theorem onShell_marked_ward (g : I → I → ℂ) (m : ℂ)
    (Xin : I → Matrix P P ℂ) (k : I → ℂ) (l r : P → ℂ)
    (hl : l ᵥ* kinetic g m Xin = 0)
    (hr : kinetic g m (Xin + scalarComponents k) *ᵥ r = 0) :
    l ⬝ᵥ (marked g Xin (Xin + scalarComponents k) k *ᵥ r) = 0 := by
  rw [marked_longitudinal,sub_mulVec,hr,zero_sub,dotProduct_neg,
    dotProduct_mulVec,hl,zero_dotProduct,neg_zero]

section PhotonSubsets

variable {J : Type*} [Fintype J] [DecidableEq J]

abbrev PhotonState (J : Type*) := Finset J

/-- Applying an unmarked photon increases exactly the corresponding
subset flag. Photons are independently labelled, even at equal momenta. -/
def insertPhoton (j : J) : Matrix (PhotonState J) (PhotonState J) ℂ :=
  fun S T => if j ∉ S ∧ insert j S = T then 1 else 0

def momentum (p : I → ℂ) (q : J → I → ℂ) (S : PhotonState J) : I → ℂ :=
  fun μ => p μ + ∑ j ∈ S, q j μ

def kineticDiagonal (p : I → ℂ) (q : J → I → ℂ) : I → Matrix (PhotonState J) (PhotonState J) ℂ :=
  fun μ => Matrix.diagonal (fun S => momentum p q S μ)

/-- The finite Fourier-mode potential contains one local insertion and
one photon polarization per available label. -/
def potential (e : J → I → ℂ) : I → Matrix (PhotonState J) (PhotonState J) ℂ :=
  fun μ => ∑ j, e j μ • insertPhoton j

def coupled (p : I → ℂ) (q e : J → I → ℂ) :
    I → Matrix (PhotonState J) (PhotonState J) ℂ :=
  kineticDiagonal p q + potential e

omit [Fintype I] in
theorem coupled_shift (p k : I → ℂ) (q e : J → I → ℂ) :
    coupled (p+k) q e = coupled p q e + scalarComponents k := by
  funext μ
  ext S T
  by_cases h : S = T
  · subst T
    simp [coupled,kineticDiagonal,momentum,scalarComponents]
    abel
  · simp [coupled,kineticDiagonal,scalarComponents,Matrix.diagonal_apply_ne _ h,Matrix.one_apply_ne h]

/-- For every finite set of unmarked photons, the longitudinal insertion
vanishes between the incoming and outgoing on-shell currents. -/
theorem photonSubset_ward (g : I → I → ℂ) (m : ℂ) (p k : I → ℂ)
    (q e : J → I → ℂ) (l r : PhotonState J → ℂ)
    (hl : l ᵥ* kinetic g m (coupled p q e) = 0)
    (hr : kinetic g m (coupled (p+k) q e) *ᵥ r = 0) :
    l ⬝ᵥ (marked g (coupled p q e) (coupled (p+k) q e) k *ᵥ r) = 0 := by
  rw [coupled_shift] at hr ⊢
  exact onShell_marked_ward g m (coupled p q e) k l r hl hr

end PhotonSubsets
end
end MarkovScattering.SpeciesTree.Ward
