import MarkovScattering.ParticleFamilyCertificate

/-! The communicating classes depend on the active generated reflection
action. Adding moves which are already reachable cannot join classes. -/

namespace MarkovScattering.ParticleFamily

open ParticleWalk

variable {X I J : Type*} [Fintype X] [Fintype I] [Fintype J]

/-- A walk is simulated for purposes of reachability whenever each of its
active moves can be made by a path in the second walk. -/
theorem reaches_mono_of_updates (W : Walk X I) (V : Walk X J)
    (h : ∀ i, 0 < W.rate i → ∀ x, V.Reaches x (W.reflection i x)) {x y : X}
    (hxy : W.Reaches x y) : V.Reaches x y := by
  obtain ⟨word, hw, rfl⟩ := (reaches_iff_word W x y).1 hxy
  clear hxy
  induction word generalizing x with
  | nil => exact V.reaches_self x
  | cons i word ih =>
    have hi := h i (hw i (List.mem_cons_self ..)) x
    exact V.reaches_trans hi (ih (x := W.reflection i x) (fun j hj => hw j (List.mem_cons_of_mem i hj)))

/-- Active generators may be replaced or expanded by words in one another
with exactly the same communication classes. -/
theorem communicates_iff_of_mutual_simulation (W : Walk X I) (V : Walk X J)
    (h : ∀ i, 0 < W.rate i → ∀ x, V.Reaches x (W.reflection i x))
    (g : ∀ j, 0 < V.rate j → ∀ x, W.Reaches x (V.reflection j x)) (x y : X) :
    W.Communicates x y ↔ V.Communicates x y := by
  rw [W.communicates_iff_reaches, V.communicates_iff_reaches]
  exact ⟨reaches_mono_of_updates W V h, reaches_mono_of_updates V W g⟩

end MarkovScattering.ParticleFamily
