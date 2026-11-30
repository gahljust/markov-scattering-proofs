import MarkovScattering.ParticleFamilyE8
import Mathlib.Order.Fin.Basic

/-! The indexed coordinates are exactly the distinct roots in the Bourbaki
simple-reflection orbit. This checks completeness independently of the class labels. -/

namespace MarkovScattering.ParticleFamily.E8

open E8Data

/-- Evaluate a word in the ambient simple reflections. -/
def rootWord (word : List Generator) (x : Coord) : Coord :=
  word.foldl (fun u i => reflect (simple i) u) x

private theorem commute_rootWord (word : List Generator) (x : Root) :
    root (word.foldl (fun u i => ambientAction i u) x) = rootWord word (root x) := by
  induction word generalizing x with
  | nil => rfl
  | cons i word ih =>
    simpa only [rootWord, List.foldl_cons, ambient_coordinates] using ih (ambientAction i x)

private theorem root_seed : root ambientSeed = simple 0 := by
  funext j
  exact of_decide_eq_true ((List.all_eq_true.mp
    (show (List.finRange 8).all (fun k => decide (root ambientSeed k = simple 0 k)) = true by decide))
      j (by simp))

/-- In Bourbaki integer coordinates, membership in the indexed root set is
equivalent to being obtained from the first simple root by a reflection word. -/
theorem root_range_eq_orbit (y : Coord) :
    y ∈ Set.range root ↔ ∃ word : List Generator, rootWord word (simple 0) = y := by
  constructor
  · rintro ⟨x, rfl⟩
    let pos (i : Generator) : 0 < (1 : ℝ) := zero_lt_one
    let W := ambientWalk (fun _ => 1) pos
    obtain ⟨word, _, hw⟩ := (reaches_iff_word W ambientSeed x).1
      (ambient_communicates _ pos ambientSeed x).1
    change word.foldl (fun u i => ambientAction i u) ambientSeed = x at hw
    exact ⟨word, by rw [← root_seed, ← commute_rootWord, hw]⟩
  · rintro ⟨word, rfl⟩
    exact ⟨_, (commute_rootWord word ambientSeed).trans (congrArg (rootWord word) root_seed)⟩

private def sortKey (x : Coord) : ℕ :=
  (List.finRange 8).foldl (fun z i => 16*z + (x i+8).toNat) 0

set_option maxRecDepth 18000 in
set_option maxHeartbeats 18000000 in
private theorem root_ordered : StrictMono (sortKey ∘ root) := by
  apply Fin.strictMono_iff_lt_succ.2
  intro i
  have h : (List.finRange 239).all
      (fun j => decide (sortKey (root j.castSucc) < sortKey (root j.succ))) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) i (by simp))

/-- The list encodes 240 distinct coordinates, with no duplicate root labels. -/
theorem root_injective : Function.Injective root :=
  fun _ _ h => root_ordered.injective (congrArg sortKey h)

end MarkovScattering.ParticleFamily.E8
