-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioMixedReceiving
import all TiltedIsing.Impl.Reference.GMT17NativeChartSecondHighDegree
import TiltedIsing.Impl.RG.JetKernelReadoutBound

/-! # Outgoing readouts of the mixed terms with one marked child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem mixedMark_unary_quartic_eq_high {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (d : JetKernelOneStepCanonicalSelfIndex)
    (K : JetKernel p) (ζ : ℂ) (s : ℝ) :
    (((JetKernel.oneStepCanonicalSelf g d K).normalize ζ).localReadout s).quartic =
      (((JetKernel.oneStepCanonicalSelf g d (chartHigherDegree K)).normalize ζ).localReadout s).quartic := by
  have hHigh (n : ℕ) (hn : 4 < n) : K.value n = (chartHigherDegree K).value n := by
    funext a x
    simp only [chartHigherDegree, ite_eq_left hn]
  have h := chartCanonicalSelf_value_eq_of_high_agree g d K (chartHigherDegree K) hHigh 4 le_rfl
  change ((JetKernel.oneStepCanonicalSelf g d K).normalize ζ).symbol 3 id 0 =
    ((JetKernel.oneStepCanonicalSelf g d (chartHigherDegree K)).normalize ζ).symbol 3 id 0
  simp only [JetKernel.symbol_at_zero, JetKernel.normalize, h]

private theorem mixedMark_fast_magnitudeSum_le {p : Fin 2 → ℝ × ℝ} {I : Type}
    (K : I → JetKernel p) {κ b s C f : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hC : 0 ≤ C)
    (hRead : ∀ J : JetKernel p, J.FiniteAt κ b (s / 2) →
      ENNReal.ofReal ((J.localReadout (s / 2)).magnitude : ℝ) ≤
        ENNReal.ofReal (C * b⁻¹ ^ 2) * J.normAt κ b (s / 2))
    (hMass : (∑' i, (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal f) :
    (∑' i, ENNReal.ofReal (((K i).localReadout (s / 2)).magnitude : ℝ)) ≤
      ENNReal.ofReal (C * b⁻¹ ^ 2 * f) := by
  rw [ENNReal.ofReal_mul (mul_nonneg hC (sq_nonneg _))]
  have hpoint (i : I) : (K i).normAt κ b (s / 2) ≤
      (wickJoinedReweight (K i) κ s).pretrimNorm κ b s :=
    (wickNormAt_le_joinedNormAt _ _ _ _ hκ (half_pos hs).le).trans
      (wickJoinedNormAt_half_le_reweight_pretrim _ _ _ _ hκ hs)
  have hFin (i : I) : (K i).FiniteAt κ b (s / 2) :=
    (hpoint i).trans_lt ((ENNReal.le_tsum i).trans_lt (hMass.trans_lt ENNReal.ofReal_lt_top))
  calc
    _ ≤ ∑' i, ENNReal.ofReal (C * b⁻¹ ^ 2) * (wickJoinedReweight (K i) κ s).pretrimNorm κ b s :=
      ENNReal.tsum_le_tsum (fun i => (hRead (K i) (hFin i)).trans (mul_le_mul_right (hpoint i) _))
    _ ≤ ENNReal.ofReal (C * b⁻¹ ^ 2) * ENNReal.ofReal f := by
      rw [ENNReal.tsum_mul_left]
      exact mul_le_mul_right hMass _

private theorem mixedMark_quartic_le_magnitude {p : Fin 2 → ℝ × ℝ} (V : JetKernel p) (s : ℝ) :
    ENNReal.ofReal ‖(V.localReadout s).quartic‖ ≤
      ENNReal.ofReal ((V.localReadout s).magnitude : ℝ) :=
  ENNReal.ofReal_le_ofReal (show (‖(V.localReadout s).quartic‖₊ : ℝ) ≤
    ((V.localReadout s).magnitude : ℝ) from NNReal.coe_le_coe.mpr (le_max_right _ _))

/-- The fast local readout sees the full marked mass in the two-leg
sector. The raw quartic uses only the marked mass above four legs at a
unary vertex. At a branch, both estimates retain the extra ordinary
activity with earlier and later siblings from the same ordered mixed
contraction. An irrelevant all-slow carry has zero local readout. -/
theorem printedPreparedMixedMark_fastReadouts_le (κ : ℝ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {b s c₁ cΓ x m y : ℝ},
        JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
        1 ≤ b → ∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
        ∀ {I J : Type} (canonical printed : I → JetKernel p) (mark : J → JetKernel p),
          0 ≤ x → 0 ≤ m → 0 ≤ y → (c₁ / cΓ) * x ≤ 1 →
          (∑' i, wickJoinedNormAt (canonical i) κ b s) +
            (∑' i, wickJoinedNormAt (printed i) κ b s) ≤ ENNReal.ofReal x →
          (∑' i, wickJoinedNormAt (mark i) κ b s) ≤ ENNReal.ofReal m →
          (∑' i, wickJoinedNormAt (chartHigherDegree (mark i)) κ b s) ≤ ENNReal.ofReal y →
          let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
          let U (a : JetKernelOneStepCanonicalSelfIndex × J) :=
            (JetKernel.oneStepCanonicalSelf g a.1 (mark a.2)).normalize ζ
          let T := preparedParentMixedBranchTerm g canonical printed mark ζ
          ((∑' a, ENNReal.ofReal (((U a).localReadout (s / 2)).magnitude : ℝ)) +
            (∑' a, ENNReal.ofReal (((T a).localReadout (s / 2)).magnitude : ℝ))) ≤
              ENNReal.ofReal (C * b⁻¹ ^ 2 * (L * m + 2 * (c₁ / cΓ) * x * m)) ∧
          ((∑' a, ENNReal.ofReal ‖((U a).localReadout (s / 2)).quartic‖) +
            (∑' a, ENNReal.ofReal ‖((T a).localReadout (s / 2)).quartic‖)) ≤
              ENNReal.ofReal (C * b⁻¹ ^ 2 * (L * y + 2 * (c₁ / cΓ) * x * m)) := by
  obtain ⟨C, hC, Hread⟩ := jetLocalReadout_norm_bound κ hκ
  refine ⟨C, hC, ?_⟩
  intro p g b s c₁ cΓ x m y S hb ζ hz hreserve I J canonical printed mark hx hm hy hsmall hSides hMark
    hHigh L U T
  have hζ : ζ ≠ 0 := by
    intro he
    simp [he] at hz
    norm_num at hz
  have hB := zero_lt_one.trans_le hb
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg S.line_pos.le S.gram_pos.le
  have hL : 0 ≤ L := by
    have H := jetKernelOneStep_le_self_constant 0
    norm_num at H
    dsimp only [L]
    positivity
  let W (a : JetKernelOneStepCanonicalSelfIndex × J) :=
    (JetKernel.oneStepCanonicalSelf g a.1 (chartHigherDegree (mark a.2))).normalize ζ
  have hU := mixedMark_self_joinedPretrim_le S hκ.le hB ζ hz hreserve mark hMark
  have hW := mixedMark_self_joinedPretrim_le S hκ.le hB ζ hz hreserve _ hHigh
  have hT := preparedParentMixedBranch_joinedPretrim_le S hκ.le hB ζ hζ hreserve
    canonical printed mark hx hm hsmall hSides hMark
  have hM {K : Type} (F : K → JetKernel p) {f : ℝ}
      (hF : (∑' a, (wickJoinedReweight (F a) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal f) :=
    mixedMark_fast_magnitudeSum_le F hκ.le S.scale_pos hC.le
      (fun J => Hread p J b (s / 2) hb (half_pos S.scale_pos)) hF
  have hU' := hM U hU
  have hW' := hM W hW
  have hT' := hM T hT
  have hUq : (∑' a, ENNReal.ofReal ‖((U a).localReadout (s / 2)).quartic‖) ≤
      (∑' a, ENNReal.ofReal (((W a).localReadout (s / 2)).magnitude : ℝ)) := by
    apply ENNReal.tsum_le_tsum
    intro a
    rw [show ((U a).localReadout (s / 2)).quartic = ((W a).localReadout (s / 2)).quartic from
      mixedMark_unary_quartic_eq_high g a.1 (mark a.2) ζ (s / 2)]
    exact mixedMark_quartic_le_magnitude _ _
  have hTq := ENNReal.tsum_le_tsum (fun a => mixedMark_quartic_le_magnitude (T a) (s / 2))
  have hsum (u : ℝ) (hu : 0 ≤ u) :
      ENNReal.ofReal (C * b⁻¹ ^ 2 * (L * u)) + ENNReal.ofReal (C * b⁻¹ ^ 2 * (2 * lam * x * m)) =
        ENNReal.ofReal (C * b⁻¹ ^ 2 * (L * u + 2 * lam * x * m)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  exact ⟨(add_le_add hU' hT').trans_eq (hsum m hm),
    (add_le_add (hUq.trans hW') (hTq.trans hT')).trans_eq (hsum y hy)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
