-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryColumn
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnaryCount
import Mathlib.Tactic

/-! # Sum the inherited unary envelope in complete relative coordinates -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The original complete one-child placement at its source pin. Its
color is still checked on the original ordered labels. -/
abbrev Item5PositiveUnaryColumnIndex (m : ℕ)
    (A : Item5RemainderSlot → Item5AddressFamily) :=
  Σ d : JetKernelOneStepCanonicalSelfIndex,
    Σ p : Item5SourcePlacement (d.1 + 2) m 0, Σ l : Fin (d.1 + 2) → JetLeg,
      (A (Item5RelativeSourceSlot.atAnchor (⟨d.1, p, l⟩ : Item5RelativeSourceSlot m) 0)).Ix

/-- The unary counting estimate on normalized predecessor occurrences.
The position and occurrence sums commute with the original color
partition. The full source degree pays its outgoing scale factor. -/
theorem item5_positiveUnaryColumn_tsum_le {m : ℕ}
    {A : Item5RemainderSlot → Item5AddressFamily}
    (B : (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) → ENNReal)
    (ζ : ℂ) {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    (∑' o : Item5PositiveUnaryColumnIndex m A,
      if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
        item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b cΓ *
          B ⟨⟨o.1.1, o.2.1, o.2.2.1⟩, o.2.2.2⟩
      else 0) ≤
    ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) *
      ∑' i, B i := by
  classical
  let L (f : ℕ) (l : Fin (f + 2) → JetLeg) :=
    ∑' p : Item5SourcePlacement (f + 2) m 0, ∑' i, B ⟨⟨f, p, l⟩, i⟩
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let lam := Real.sqrt cΓ / b
  let g := (2 : ℝ)⁻¹ ^ (m + 1)
  have hG : 0 ≤ g := by dsimp [g]; positivity
  have hW (d : JetKernelOneStepCanonicalSelfIndex) :
      item5PositiveUnaryColumnWeight d (m + 1) ζ b cΓ =
        ENNReal.ofReal g * ENNReal.ofReal
          (4 * a ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) := by
    unfold item5PositiveUnaryColumnWeight
    rw [← ENNReal.ofReal_mul hG]
    congr 1
    dsimp only [a, lam, g]
    ring
  have hC : 4 * jetKernelOneStepSelfConstant * lam ^ 2 =
      4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2 := by
    dsimp only [lam]
    rw [div_pow, Real.sq_sqrt hΓ]
    ring
  have hInput : (∑' f, ∑' l, L f l) = ∑' i, B i := by
    rw [ENNReal.tsum_sigma']
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro f
    rw [ENNReal.tsum_prod (f := fun p l => ∑' i, B ⟨⟨f, p, l⟩, i⟩)]
    exact ENNReal.tsum_comm
  have hRep :
      (∑' o : Item5PositiveUnaryColumnIndex m A,
        if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
          item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b cΓ *
            B ⟨⟨o.1.1, o.2.1, o.2.2.1⟩, o.2.2.2⟩
        else 0) =
      ENNReal.ofReal g * ∑' d : JetKernelOneStepCanonicalSelfIndex,
        ENNReal.ofReal (4 * a ^ (d.1 - d.2.1.val) * lam ^ (d.2.1.val + 2)) *
          ∑' l : Fin (d.1 + 2) → JetLeg,
            if d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0)) then L d.1 l else 0 := by
    simp only [Item5PositiveUnaryColumnIndex, ENNReal.tsum_sigma', hW, ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro d
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro l
    by_cases hl : d.datum.mask 0 (l ∘ Fin.cast (d.datum.length 0))
    · simp only [hl, ite_true, L, ENNReal.tsum_mul_left, mul_assoc]
    · simp only [hl, ite_false, mul_zero, tsum_zero]
  rw [hRep, ENNReal.ofReal_mul hG, mul_assoc, ← hC, ← hInput]
  apply mul_le_mul_right
  simpa only [mul_one, one_mul, Function.comp_def] using item5_sourceUnary_colorSlice_le L (fun _ => 1) a lam
    (by dsimp [a]; positivity) (by dsimp [lam]; positivity) hreserve

/-- Apply the complete color count to a translation-uniform predecessor.
The occurrence comparison is pointwise in the anchor and uses the same
relative child occurrence at every translated request. -/
theorem item5_positiveUnaryColumn_env_of_le {m : ℕ}
    {A : Item5RemainderSlot → Item5AddressFamily}
    {row : Pt → (Σ r : Item5RelativeSourceSlot m, (A (r.atAnchor 0)).Ix) → ENNReal}
    {out : Pt → Item5PositiveUnaryColumnIndex m A → ENNReal}
    {cap : ENNReal} (h : Env row cap)
    (ζ : ℂ) {b cΓ : ℝ} (hb : 0 < b) (hΓ : 0 ≤ cΓ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + Real.sqrt cΓ / b ≤ 4 / 5)
    (hout : ∀ u o, out u o ≤
      if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
        item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b cΓ *
          row u ⟨⟨o.1.1, o.2.1, o.2.2.1⟩, o.2.2.2⟩
      else 0) :
    Env out (ENNReal.ofReal
      ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2)) * cap) := by
  classical
  obtain ⟨B, hB, hsum⟩ := h
  refine ⟨fun o =>
    if o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0)) then
      item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b cΓ *
        B ⟨⟨o.1.1, o.2.1, o.2.2.1⟩, o.2.2.2⟩ else 0, fun u o => (hout u o).trans ?_, ?_⟩
  · dsimp only
    by_cases hm : o.1.datum.mask 0 (o.2.2.1 ∘ Fin.cast (o.1.datum.length 0))
    · simpa only [ite_eq_left hm] using mul_le_mul_right (hB u ⟨⟨o.1.1, o.2.1, o.2.2.1⟩, o.2.2.2⟩)
        (item5PositiveUnaryColumnWeight o.1 (m + 1) ζ b cΓ)
    · simp only [ite_eq_right hm, le_refl]
  · exact (item5_positiveUnaryColumn_tsum_le B ζ hb hΓ hreserve).trans (mul_le_mul_right hsum _)

end TiltedIsing.Impl.RG.Packet3
