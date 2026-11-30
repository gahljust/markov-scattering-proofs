import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import MarkovScattering.SevenPortClifford

/-! The Dirac matrices as composite moves.

Part A (abstract). In a ring `A` over a commutative ring `R`, let `G4` satisfy `G4 * G4 = -1`
and anticommute with a family `G μ` obeying `G μ * G ν + G ν * G μ = (2 * eta μ ν) • 1`. Then
`gamma μ = G4 * G μ` obeys the same relations, `-(G4 * (slashG + m • G4)) = m • 1 - slashGamma`
for the contractions with coefficients `P`, and `slashGamma * slashGamma` is the scalar
`Σ P μ P ν eta μ ν` when `2` is invertible. Consequently `(slashG + m • G4) ψ = 0` if and only
if `(slashGamma - m • 1) ψ = 0` on any module over `A`.

Part B (the seven-port instance). In the port algebra of `SevenPortClifford`, for a port `M`
the element `G4 = raise M - lower M` is `D` of the amplitude supported on `M` with weights
`(1, -1)`. It squares to `-1` and anticommutes with `D v` for every amplitude `v` that
vanishes on `M`. The composite moves `G4 * D v` then anticommute to the bilinear form of
`D v`, and each of them preserves the parity of the number of minus signs. -/

namespace MarkovScattering.SevenPortGamma

open Finset

/-! ### Part A: the abstract algebra -/

section Abstract

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Composite move: if `G4` squares to `-1` and anticommutes with `X` and `Y`, then
`(G4 * X)` and `(G4 * Y)` anticommute to the same element as `X` and `Y`. -/
theorem composite_anticomm {G4 X Y : A} (h4 : G4 * G4 = -1)
    (hX : G4 * X + X * G4 = 0) (hY : G4 * Y + Y * G4 = 0) :
    (G4 * X) * (G4 * Y) + (G4 * Y) * (G4 * X) = X * Y + Y * X := by
  have e1 : X * G4 = -(G4 * X) := eq_neg_of_add_eq_zero_right hX
  have e2 : Y * G4 = -(G4 * Y) := eq_neg_of_add_eq_zero_right hY
  have a : (G4 * X) * (G4 * Y) = X * Y := by
    calc (G4 * X) * (G4 * Y) = G4 * (X * G4) * Y := by noncomm_ring
      _ = G4 * (-(G4 * X)) * Y := by rw [e1]
      _ = -(G4 * G4) * X * Y := by noncomm_ring
      _ = X * Y := by rw [h4]; noncomm_ring
  have b : (G4 * Y) * (G4 * X) = Y * X := by
    calc (G4 * Y) * (G4 * X) = G4 * (Y * G4) * X := by noncomm_ring
      _ = G4 * (-(G4 * Y)) * X := by rw [e2]
      _ = -(G4 * G4) * Y * X := by noncomm_ring
      _ = Y * X := by rw [h4]; noncomm_ring
  rw [a, b]

variable {G : ι → A} {G4 : A} {eta : ι → ι → R}

/-- S13, item 1: `gamma μ * gamma ν + gamma ν * gamma μ = (2 * eta μ ν) • 1`, the same table as
for `G`. -/
theorem gamma_anticomm (h4 : G4 * G4 = -1)
    (hG : ∀ μ ν, G μ * G ν + G ν * G μ = (2 * eta μ ν) • (1 : A))
    (hG4 : ∀ μ, G4 * G μ + G μ * G4 = 0) (μ ν : ι) :
    (G4 * G μ) * (G4 * G ν) + (G4 * G ν) * (G4 * G μ) = (2 * eta μ ν) • (1 : A) := by
  rw [composite_anticomm h4 (hG4 μ) (hG4 ν), hG]

variable [Fintype ι]

/-- S13, item 2, first identity: `-(G4 * (slashG + m • G4)) = m • 1 - slashGamma`. -/
theorem neg_G4_mul (h4 : G4 * G4 = -1) (P : ι → R) (m : R) :
    -(G4 * ((∑ μ, P μ • G μ) + m • G4)) = m • (1 : A) - ∑ μ, P μ • (G4 * G μ) := by
  rw [mul_add, mul_smul_comm, h4, Finset.mul_sum]
  simp only [mul_smul_comm]
  rw [smul_neg, neg_add, neg_neg]
  abel

/-- S13, item 2, second identity: with `2` invertible in `R`,
`slashGamma * slashGamma = (Σ P μ * P ν * eta μ ν) • 1`. -/
theorem slashGamma_sq [Invertible (2 : R)] (h4 : G4 * G4 = -1)
    (hG : ∀ μ ν, G μ * G ν + G ν * G μ = (2 * eta μ ν) • (1 : A))
    (hG4 : ∀ μ, G4 * G μ + G μ * G4 = 0) (P : ι → R) :
    (∑ μ, P μ • (G4 * G μ)) * (∑ μ, P μ • (G4 * G μ))
      = (∑ μ, ∑ ν, P μ * P ν * eta μ ν) • (1 : A) := by
  have hgg : ∀ μ ν, (G4 * G μ) * (G4 * G ν) = G μ * G ν := by
    intro μ ν
    have e1 : G μ * G4 = -(G4 * G μ) := eq_neg_of_add_eq_zero_right (hG4 μ)
    calc (G4 * G μ) * (G4 * G ν) = G4 * (G μ * G4) * G ν := by noncomm_ring
      _ = -(G4 * G4) * G μ * G ν := by rw [e1]; noncomm_ring
      _ = G μ * G ν := by rw [h4]; noncomm_ring
  have hL : (∑ μ, P μ • (G4 * G μ)) * (∑ μ, P μ • (G4 * G μ))
      = ∑ μ, ∑ ν, (P μ * P ν) • (G μ * G ν) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [smul_mul_smul_comm, hgg]
  rw [hL]
  set S : A := ∑ μ, ∑ ν, (P μ * P ν) • (G μ * G ν) with hS
  have hS' : S = ∑ μ, ∑ ν, (P μ * P ν) • (G ν * G μ) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [mul_comm (P ν) (P μ)]
  have h2 : (2 : R) • S = (2 : R) • ((∑ μ, ∑ ν, P μ * P ν * eta μ ν) • (1 : A)) := by
    have : S + S = (2 : R) • S := by rw [two_smul R S]
    rw [← this]
    nth_rewrite 2 [hS']
    rw [hS, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← smul_add, hG]
    simp only [Finset.smul_sum, Finset.sum_smul, smul_smul]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    congr 1
    ring
  have := congrArg (fun x => (⅟2 : R) • x) h2
  simpa [smul_smul] using this

variable {M : Type*} [AddCommGroup M] [Module A M]

/-- S13, item 3: `(slashG + m • G4) ψ = 0` if and only if `(slashGamma - m • 1) ψ = 0`. -/
theorem massive_iff (h4 : G4 * G4 = -1) (P : ι → R) (m : R) (ψ : M) :
    ((∑ μ, P μ • G μ) + m • G4) • ψ = 0 ↔
      ((∑ μ, P μ • (G4 * G μ)) - m • (1 : A)) • ψ = 0 := by
  have key : G4 * ((∑ μ, P μ • G μ) + m • G4)
      = (∑ μ, P μ • (G4 * G μ)) - m • (1 : A) := by
    have := neg_G4_mul (G := G) h4 P m
    rw [← neg_neg (G4 * _), this]; abel
  rw [← key, mul_smul]
  constructor
  · intro h; rw [h, smul_zero]
  · intro h
    have e : ((∑ μ, P μ • G μ) + m • G4) • ψ
        = (-(G4 * G4)) • (((∑ μ, P μ • G μ) + m • G4) • ψ) := by
      rw [h4, neg_neg, one_smul]
    rw [e, neg_smul, mul_smul, h]
    simp

end Abstract

/-! ### Part B: the seven-port instance -/

section Ports

open MarkovScattering.SevenPortClifford

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The mass flip of port `M`: `raise M - lower M`. -/
def G4 (M : Fin n) : Module.End R ((Fin n → Bool) → R) := raise M - lower M

/-- `G4 M` is `D` of the amplitude supported on port `M` with weights `(1, -1)`. -/
lemma G4_eq_D (M : Fin n) :
    G4 M = D (Pi.single M (1 : R)) (Pi.single M (-1 : R)) := by
  unfold G4 D
  rw [Finset.sum_eq_single M]
  · simp [term, sub_eq_add_neg]
    exact (neg_one_smul R _).symm
  · intro A _ hA
    simp [term, Pi.single_eq_of_ne hA]
  · simp

/-- S13: `G4 * G4 = -1`. -/
theorem G4_sq (M : Fin n) : G4 M * G4 M = -(1 : Module.End R ((Fin n → Bool) → R)) := by
  rw [G4_eq_D, D_sq, Q]
  simp [Pi.single_apply]
  exact neg_one_smul R (1 : Module.End R ((Fin n → Bool) → R))

/-- S13: `G4` anticommutes with `D vp vm` whenever the amplitude vanishes on port `M`. -/
theorem G4_anticomm (M : Fin n) {vp vm : Fin n → R} (hp : vp M = 0) (hm : vm M = 0) :
    G4 M * D vp vm + D vp vm * G4 M = 0 := by
  rw [G4_eq_D, D_anticomm]
  have : ∑ A, ((Pi.single M (1 : R) : Fin n → R) A * vm A + vp A * (Pi.single M (-1 : R) : Fin n → R) A) = 0 := by
    rw [Finset.sum_eq_single M]
    · simp [hp, hm]
    · intro A _ hA; simp [Pi.single_eq_of_ne hA]
    · simp
  rw [this, zero_smul]

/-- S1 and S13: for amplitudes vanishing on the mass port `M`, the composite moves `G4 * D v`
satisfy `γ(v) γ(w) + γ(w) γ(v) = B(v, w) • 1`, with `B` the bilinear form of S1. -/
theorem gamma_ports_anticomm (M : Fin n) {vp vm wp wm : Fin n → R}
    (hvp : vp M = 0) (hvm : vm M = 0) (hwp : wp M = 0) (hwm : wm M = 0) :
    (G4 M * D vp vm) * (G4 M * D wp wm) + (G4 M * D wp wm) * (G4 M * D vp vm)
      = (∑ A, (vp A * wm A + wp A * vm A)) • (1 : Module.End R ((Fin n → Bool) → R)) := by
  rw [composite_anticomm (G4_sq M) (G4_anticomm M hvp hvm) (G4_anticomm M hwp hwm),
    D_anticomm]

/-- S13: the composite move `G4 * D v` maps functions supported on an even number of minus
signs to functions supported on an even number of minus signs. -/
theorem gamma_even_even (M : Fin n) (vp vm : Fin n → R) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Even (signCount false x)) :
    SuppOn ((G4 M * D vp vm : Module.End R ((Fin n → Bool) → R)) f) fun x => Even (signCount false x) := by
  have h1 := D_even_odd vp vm hf
  intro x hx
  have a := raise_odd_even M h1 x hx
  have b := lower_odd_even M h1 x hx
  simp only [G4, Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, a, b, sub_zero]

/-- S13: the composite move `G4 * D v` maps functions supported on an odd number of minus signs
to functions supported on an odd number of minus signs. -/
theorem gamma_odd_odd (M : Fin n) (vp vm : Fin n → R) {f : (Fin n → Bool) → R}
    (hf : SuppOn f fun x => Odd (signCount false x)) :
    SuppOn ((G4 M * D vp vm : Module.End R ((Fin n → Bool) → R)) f) fun x => Odd (signCount false x) := by
  have h1 := D_odd_even vp vm hf
  intro x hx
  have a := raise_even_odd M h1 x hx
  have b := lower_even_odd M h1 x hx
  simp only [G4, Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, a, b, sub_zero]

end Ports

end MarkovScattering.SevenPortGamma
