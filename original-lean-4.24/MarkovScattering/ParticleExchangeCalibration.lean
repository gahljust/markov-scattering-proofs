import MarkovScattering.ParticleExchangeClass
import MarkovScattering.ParticleExchangeBridge

/-! One measured decay rate fixes the spatial frequency and the virtual
transfer in calibrated clock units, throughout the certified observer class. -/

namespace MarkovScattering.ParticleExchange
open ParticlePhoton ParticleExchangeClass ParticleSewnLine
open Filter
open scoped Topology
noncomputable section

def observedFrequency (δ ρ : ℝ) : ℝ := (1-ρ)/(δ*Real.sqrt ρ)

theorem observedFrequency_pos {δ ρ : ℝ} (hδ : 0 < δ) (hp : 0 < ρ) (hl : ρ < 1) :
    0 < observedFrequency δ ρ :=
  div_pos (sub_pos.mpr hl) (mul_pos hδ (Real.sqrt_pos.mpr hp))

theorem observedFrequency_recurrence {δ ρ : ℝ} (hδ : 0 < δ) (hp : 0 < ρ) :
    ρ + ρ⁻¹ = 2 + δ^2 * observedFrequency δ ρ ^ 2 := by
  rw [observedFrequency, div_pow, mul_pow, Real.sq_sqrt hp.le]
  field_simp
  ring

/-- On the strictly decaying branch the temporal frequency calibration
and the measured one-step regression are inverse operations. -/
theorem recover_decay {δ ρ : ℝ} (hδ : 0 < δ) (hp : 0 < ρ) (hl : ρ < 1) :
    maxwellRho δ (observedFrequency δ ρ) = ρ := by
  let x := maxwellRho δ (observedFrequency δ ρ)
  have hx : 0 < x := maxwellRho_pos _ _
  have hxl : x < 1 := maxwellRho_lt_one hδ (observedFrequency_pos hδ hp hl)
  have he : x+x⁻¹ = ρ+ρ⁻¹ :=
    (maxwellRho_recurrence _ _).trans (observedFrequency_recurrence hδ hp).symm
  have hgap : 1-x*ρ ≠ 0 := sub_ne_zero.mpr (ne_of_gt
    (calc x*ρ < 1*ρ := mul_lt_mul_of_pos_right hxl hp
          _ < 1 := by simpa using hl))
  field_simp at he
  have h : (x-ρ)*(1-x*ρ) = 0 := by linear_combination -he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hgap)

theorem arbitrary_decay_transfer {δ ρ : ℝ} (hδ : 0 < δ) (hp : 0 < ρ) (hl : ρ < 1)
    (ω : ℝ) (hr : observedFrequency δ ρ ^ 2 - ω^2 ≠ 0) :
    transferReading δ ρ (2+δ^2*ω^2) = (observedFrequency δ ρ ^ 2-ω^2)⁻¹ := by
  simpa only [recover_decay hδ hp hl] using
    measured_transfer δ (observedFrequency δ ρ) ω hδ (observedFrequency_pos hδ hp hl) hr

/-- A normalized marked direction in an arbitrary reversible observer
model, its first two measured lags, and two frame conditions suffice.
The resulting density coefficient is the static reading of that model. -/
theorem class_exchange_from_two_lags {X : Type*} [Fintype X]
    (π : X → ℝ) (P : X → X → ℝ) (positive : ∀ x, 0 < π x) (balance : Balances π P)
    (f : X → ℝ) (hu : pairing π f f = 1) (δ ρ ω : ℝ) (hδ : 0 < δ) (hp : 0 < ρ)
    (hl : ρ < 1) (h₁ : correlation π P f f 1 = ρ)
    (h₂ : correlation π P f f 2 = ρ^2) (hr : observedFrequency δ ρ ^ 2-ω^2 ≠ 0)
    (form : CurrentForm) (hinv : frameInvariant (1-((ω : ℂ)/observedFrequency δ ρ)^2) form)
    (hT : form 1 1 = (transferReading δ ρ (2+δ^2*ω^2) : ℝ))
    (ξ : ℂ) (A B : Fin 4 → ℂ) (ha : longitudinal (aligned ω (observedFrequency δ ρ)) A = 0)
    (hb : longitudinal (aligned ω (observedFrequency δ ρ)) B = 0) :
    evaluateForm form (fromCovector A) (fromCovector B) =
      exchange ξ (aligned ω (observedFrequency δ ρ)) A B ∧
    form 0 0 = -(↑(impulseScale δ ρ*(2*(∑' n : ℕ, correlation π P f f n)-1)) : ℂ) := by
  let ν := observedFrequency δ ρ
  have hn : 0 < ν := observedFrequency_pos hδ hp hl
  have he : maxwellRho δ ν = ρ := recover_decay hδ hp hl
  have hh := exchange_from_chain δ ν ω hδ hn hr form hinv (by rwa [he]) ξ A B ha hb
  have hs := calibrated_static_of_two_lags π P positive balance f hu δ ν hδ hn
    (he.symm ▸ h₁) (he.symm ▸ h₂)
  rw [he] at hs
  exact ⟨hh.1, by rw [hs]; simpa only [static_measured δ ν hδ hn] using hh.2⟩

/-- For nonzero temporal frequency at vanishing spatial momentum the
strictly decaying chains have a regular limit, although their endpoint
itself no longer has a decaying Markov mode. -/
theorem rest_transfer_limit (δ ω : ℝ) (hδ : 0 < δ) (hω : ω ≠ 0) :
    Tendsto (fun ν => transferReading δ (maxwellRho δ ν) (2+δ^2*ω^2))
      (𝓝[>] 0) (𝓝 ((-ω^2)⁻¹)) := by
  have hn : (0 : ℝ)^2-ω^2 ≠ 0 := by simp [hω]
  have hc : ContinuousAt (fun ν : ℝ => ν^2-ω^2) 0 := by fun_prop
  have hl := (hc.inv₀ hn).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have hh : ∀ᶠ ν in 𝓝[>] (0 : ℝ), ν^2-ω^2 ≠ 0 :=
    (hc.eventually_ne hn).filter_mono nhdsWithin_le_nhds
  apply Filter.Tendsto.congr' _ (by simpa using hl)
  filter_upwards [self_mem_nhdsWithin,hh] with ν hν hreg
  exact (measured_transfer δ ν ω hδ hν hreg).symm

/-- Exponential sampling at laboratory energy E gives this lattice
energy coordinate, which approaches E as the time step shrinks. -/
def timeFrequency (δ E : ℝ) : ℝ := 2*Real.sinh (δ*E/2)/δ

theorem timeFrequency_tendsto (E : ℝ) :
    Tendsto (fun δ => timeFrequency δ E) (𝓝[≠] 0) (𝓝 E) := by
  have hd := (((hasDerivAt_id (0 : ℝ)).mul_const (E/2)).sinh).const_mul 2
  rw [hasDerivAt_iff_tendsto_slope,slope_fun_def_field] at hd
  simpa [timeFrequency,div_eq_mul_inv,mul_assoc,
    show (2 : ℝ)*(E*2⁻¹) = E by ring] using hd

theorem transfer_exponential_coordinate (δ E : ℝ) (hδ : δ ≠ 0) :
    2*Real.cosh (δ*E) = 2+δ^2*timeFrequency δ E ^2 := by
  conv_lhs => rw [show δ*E = 2*(δ*E/2) by ring,Real.cosh_two_mul,Real.cosh_sq]
  unfold timeFrequency
  field_simp
  ring

/-- Refine the spatial and temporal clocks together with physical
energy and spatial momentum held fixed, away from the null pole. -/
theorem continuum_exchange (k : Fin 3 → ℝ) (E : ℝ) (hk : 0 < ∑ j, k j^2)
    (hr : (∑ j, k j^2)-E^2 ≠ 0) :
    Tendsto (fun δ => transferReading δ (maxwellRho δ (maxwellSpatial δ k)) (2*Real.cosh (δ*E)))
      (𝓝[>] 0) (𝓝 (((∑ j, k j^2)-E^2)⁻¹)) := by
  have hn := (maxwellSpatial_tendsto k).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have ht := (timeFrequency_tendsto E).mono_left
    (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ {0}ᶜ from fun _ hx => ne_of_gt hx))
  have hd : Tendsto (fun δ => maxwellSpatial δ k ^2-timeFrequency δ E ^2) (𝓝[>] 0)
      (𝓝 ((∑ j, k j^2)-E^2)) := by
    simpa only [Real.sq_sqrt hk.le] using (hn.pow 2).sub (ht.pow 2)
  apply (hd.inv₀ hr).congr'
  filter_upwards [self_mem_nhdsWithin,hn.eventually (lt_mem_nhds (Real.sqrt_pos.mpr hk)),
    hd.eventually_ne hr] with δ hδ hν hreg
  rw [transfer_exponential_coordinate δ E (ne_of_gt hδ)]
  exact (measured_transfer δ _ _ hδ hν hreg).symm

end
end MarkovScattering.ParticleExchange
