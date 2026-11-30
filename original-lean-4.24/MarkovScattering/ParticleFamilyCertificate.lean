import MarkovScattering.ParticleWalk

/-! Exact certificates for communicating classes of finite reflection walks.
The same certificate works for all positive assignments of the specified rates. -/

namespace MarkovScattering.ParticleFamily

open ParticleWalk

variable {X I L : Type*} [Fintype X] [Fintype I]

/-- A class invariant and a descending reflection path to one representative
per label. Certificates can use small integer ranks and one reflection index
per state. -/
structure ClassCertificate (reflect : I → X → X) (label : X → L) where
  representative : L → X
  depth : X → ℕ
  nextMove : X → I
  preserves : ∀ i x, label (reflect i x) = label x
  depth_zero : ∀ x, depth x = 0 → x = representative (label x)
  descends : ∀ x, 0 < depth x → depth (reflect (nextMove x) x) < depth x

/-- If every reflection has positive rate, the labels of a valid certificate
are exactly the communicating classes. -/
theorem ClassCertificate.communicates_iff (W : Walk X I) (pos : ∀ i, 0 < W.rate i)
    (label : X → L) (C : ClassCertificate (fun i x => W.reflection i x) label)
    (x y : X) : W.Communicates x y ↔ label x = label y := by
  have inv (u v : X) (h : W.Reaches u v) : label u = label v := by
    obtain ⟨n, hn⟩ := h
    induction n generalizing v with
    | zero =>
      classical
      by_cases h : u = v
      · exact congrArg label h
      · simp [Walk.stepProb, h] at hn
    | succ n ih =>
      obtain ⟨z, hz, hv⟩ := (W.stepProb_succ_pos_iff n u v).1 hn
      obtain ⟨i, _, rfl⟩ := (W.kernel_pos_iff z v).1 hv
      exact (ih z hz).trans (C.preserves i z).symm
  have descend (u : X) : W.Reaches u (C.representative (label u)) := by
    induction u using (measure C.depth).wf.induction with
    | h u ih =>
      by_cases h0 : C.depth u = 0
      · rw [← C.depth_zero u h0]
        exact W.reaches_self u
      · let i := C.nextMove u
        let v := W.reflection i u
        have huv : W.Reaches u v :=
          W.reaches_append (W.reaches_self u) ((W.kernel_pos_iff u v).2 ⟨i, pos i, rfl⟩)
        have hv : C.depth v < C.depth u := C.descends u (Nat.pos_of_ne_zero h0)
        have hvr := ih v hv
        rw [C.preserves i u] at hvr
        exact W.reaches_trans huv hvr
  constructor
  · exact fun h => inv x y h.1
  · intro h
    have hx := descend x
    have hy := descend y
    rw [h] at hx
    apply (W.communicates_iff_reaches x y).2
    exact W.reaches_trans hx ((W.communicates_iff_reaches _ _).2 hy).2


/-- Positive paths are exactly finite words in the active reflections. -/
theorem reaches_iff_word (W : Walk X I) (x y : X) :
    W.Reaches x y ↔ ∃ word : List I, (∀ i ∈ word, 0 < W.rate i) ∧
      word.foldl (fun u i => W.reflection i u) x = y := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing y with
    | zero =>
      classical
      by_cases h : x = y
      · exact ⟨[], by simp, h⟩
      · simp [Walk.stepProb, h] at hn
    | succ n ih =>
      obtain ⟨z, hz, he⟩ := (W.stepProb_succ_pos_iff n x y).1 hn
      obtain ⟨i, hp, hi⟩ := (W.kernel_pos_iff z y).1 he
      obtain ⟨word, hw, rfl⟩ := ih z hz
      refine ⟨word ++ [i], ?_, by simpa using hi⟩
      intro j hj
      rcases List.mem_append.mp hj with hj | hj
      · exact hw j hj
      · simpa using (List.mem_singleton.mp hj) ▸ hp
  · rintro ⟨word, hw, rfl⟩
    induction word generalizing x with
    | nil => exact W.reaches_self x
    | cons i word ih =>
      have hi : W.Reaches x (W.reflection i x) :=
        W.reaches_append (W.reaches_self x)
          ((W.kernel_pos_iff _ _).2 ⟨i, hw i (List.mem_cons_self ..), rfl⟩)
      exact W.reaches_trans hi (ih _ (fun j hj => hw j (List.mem_cons_of_mem i hj)))

end MarkovScattering.ParticleFamily
