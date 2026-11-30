import MarkovScattering.SpacetimeRingTrace
import Mathlib.Data.Finset.Sort

/-!
# Arbitrary finite windows in cyclic order

Every nonempty set of retained ring sites has increasing periodic integer
lifts. Sorting the representatives over one turn and repeating them
gives the window used by the ring trace theorem.
-/

namespace MarkovScattering.Spacetime.RingMarks

noncomputable section

/-- Every nonempty finite retained window is realized by increasing periodic lifts. -/
theorem exists_for_window {n : ℕ} [NeZero n] (B : Finset (ZMod n))
    (hB : B.Nonempty) :
    ∃ A : RingMarks n B.card, A.window = B := by
  classical
  let m := B.card
  have hm : (0 : ℤ) < m := by exact_mod_cast Finset.card_pos.mpr hB
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let K := B.image ZMod.val
  have hcard : K.card = m := Finset.card_image_of_injective _ (ZMod.val_injective n)
  let base := K.orderEmbOfFin hcard
  have hbase (r : Fin m) : base r ∈ K := K.orderEmbOfFin_mem hcard r
  have hbase_lt (r : Fin m) : (base r : ℤ) < n := by
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hbase r)
    rw [← he]
    exact_mod_cast ZMod.val_lt x
  let rem (i : ℤ) : Fin m := ⟨(i % (m : ℤ)).toNat, by
    have h0 := Int.emod_nonneg i hm.ne'
    exact (Int.toNat_lt h0).mpr (Int.emod_lt_of_pos i hm)⟩
  let mark (i : ℤ) : ℤ := (base (rem i) : ℤ) + (i / (m : ℤ)) * (n : ℤ)
  have hincr : StrictMono mark := by
    intro i j hij
    have hq : i / (m : ℤ) ≤ j / (m : ℤ) := Int.ediv_le_ediv hm hij.le
    rcases hq.eq_or_lt with hq | hq
    · have hi := Int.emod_add_mul_ediv i (m : ℤ)
      have hj := Int.emod_add_mul_ediv j (m : ℤ)
      rw [hq] at hi
      have hr : i % (m : ℤ) < j % (m : ℤ) := by linarith only [hi, hj, hij]
      have hr' : rem i < rem j := by
        change (i % (m : ℤ)).toNat < (j % (m : ℤ)).toNat
        have hi0 := Int.emod_nonneg i hm.ne'
        have hj0 := Int.emod_nonneg j hm.ne'
        omega
      have hb := base.strictMono hr'
      have hb' : (base (rem i) : ℤ) < (base (rem j) : ℤ) := by exact_mod_cast hb
      unfold mark
      rw [hq]
      exact add_lt_add_right hb' _
    · have hquot := mul_le_mul_of_nonneg_right
        (show i / (m : ℤ) + 1 ≤ j / (m : ℤ) by omega) hn.le
      have hbi := hbase_lt (rem i)
      have hbj : (0 : ℤ) ≤ base (rem j) := by positivity
      unfold mark
      rw [add_mul, one_mul] at hquot
      linarith only [hquot, hbi, hbj]
  have hperiod (i j : ℤ) :
      mark (i + j * (m : ℤ)) = mark i + j * (n : ℤ) := by
    have hr : rem (i + j * (m : ℤ)) = rem i := by
      apply Fin.ext
      change ((i + j * (m : ℤ)) % (m : ℤ)).toNat = (i % (m : ℤ)).toNat
      rw [mul_comm j, Int.add_mul_emod_self_left]
    have hq : (i + j * (m : ℤ)) / (m : ℤ) = i / (m : ℤ) + j := by
      rw [mul_comm j, Int.add_mul_ediv_left _ _ hm.ne']
    unfold mark
    rw [hr, hq]
    ring
  have hcast (i : ℤ) : (mark i : ZMod n) = (base (rem i) : ZMod n) := by
    unfold mark
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_mul, ZMod.natCast_self, mul_zero, add_zero]
  let A : RingMarks n m := ⟨mark, hincr, hperiod⟩
  refine ⟨A, ?_⟩
  ext x
  change x ∈ Finset.univ.filter (fun y : ZMod n => ∃ i : ℤ, y = (mark i : ZMod n)) ↔ x ∈ B
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    obtain ⟨y, hy, hval⟩ := Finset.mem_image.mp (hbase (rem i))
    rwa [hcast, ← hval, ZMod.natCast_zmod_val]
  · intro hx
    have hv : x.val ∈ K := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    obtain ⟨r, hr⟩ := (show x.val ∈ Set.range base by
      rw [Finset.range_orderEmbOfFin]
      exact hv)
    have hrem : rem (r.val : ℤ) = r := by
      apply Fin.ext
      change (((r.val : ℤ) % (m : ℤ)).toNat) = r.val
      have hr' : (r.val : ℤ) < m := by exact_mod_cast r.isLt
      rw [Int.emod_eq_of_lt (by positivity) hr', Int.toNat_natCast]
    refine ⟨(r.val : ℤ), ?_⟩
    rw [hcast, hrem, hr, ZMod.natCast_zmod_val]

end

end MarkovScattering.Spacetime.RingMarks
