-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingRestart
public import TiltedIsing.Impl.RG.JetKernelTreeSeriesAlgebra
import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import Mathlib.Tactic

/-! # Summing the signed pre-trim comparison on the next scale -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The one-shell estimates give absolute summability of both
signed datum families in the half-scale norm. This is the
pre-trim step, so the field factor is one (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). The same branching radius serves every shell
with the stated common shell constants. -/
theorem referenceCanonicalIntegration_pretrim_summable_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (j : ℕ)
    {κ ρ s c₁ cΓ x : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (g j) κ s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) :
    V.FiniteAt κ ρ (s / 2) ∧
    (∑' i, (JetKernel.oneStepCanonicalSelf (g j) i V).normAt κ ρ (s / 2)) < ⊤ ∧
    (∑' (r : ℕ) (i : JetKernelOneStepColorDatum (r + 2)),
      ((JetKernel.oneStepColorContraction (g j) (r + 2) i (fun _ => V)).smul
        ((Nat.factorial (r + 2) : ℂ)⁻¹)).normAt κ ρ (s / 2)) < ⊤ := by
  let G := jetKernelCanonicalIntegration g
  have hEstimate : G.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hUnit (W : JetKernel p) : W.normalize 1 = W := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  have hhalf (W : JetKernel p) : W.normAt κ ρ (s / 2) ≤ W.pretrimNorm κ ρ s :=
    W.normAt_half_le_pretrimNorm κ ρ s hκ S.scale_pos.le
  have hVf : V.FiniteAt κ ρ s := hV.trans_lt ENNReal.ofReal_lt_top
  refine ⟨((hhalf V).trans (V.pretrimNorm_le_twice_normAt κ ρ s hρ S.scale_pos)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hVf), ?_, ?_⟩
  · have h := (hEstimate (by simp) hreserve).2 V
    simp only [hUnit] at h
    exact ((ENNReal.tsum_le_tsum (fun i => hhalf (G.self j i V))).trans h).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVf)
  · have h := G.branchingDatumSeries_bound_of_oneStepNormEstimate j κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hEstimate (by simp) hreserve V x hx hV
      (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
    simp only [hUnit] at h
    exact (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun i =>
      hhalf ((G.branching j (r + 2) i (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹))).trans_lt
      (h.trans_lt ENNReal.ofReal_lt_top)

/-- Sum the transported carry, signed self contractions and signed
branching data under the one-shell activity bounds. The argument
uses the actual branching factorials and the original signed
datum coefficients (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem jetCanonicalIntegration_symbol_transport_of_shellControl_and_data
    {p p₀ : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (g₀ : ℕ → JetKernelOneStepPairingData p₀)
    (j : ℕ) (V : JetKernel p) (V₀ : JetKernel p₀)
    {κ ρ s c₁ cΓ x κ₀ ρ₀ s₀ c₁₀ cΓ₀ x₀ : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hκ₀ : 0 ≤ κ₀) (hρ₀ : 0 < ρ₀)
    (S : JetKernelTreeShellControl (g j) κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (g₀ j) κ₀ s₀ c₁₀ cΓ₀)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hreserve₀ : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ₀ / ρ₀) ≤ 1)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1) (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hx₀ : 0 ≤ x₀) (hsmall₀ : c₁₀ / cΓ₀ * x₀ ≤ 1) (hV₀ : V₀.normAt κ₀ ρ₀ s₀ ≤ ENNReal.ofReal x₀)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q q₀ : Fin (n + 2) → ℝ × ℝ)
    (c : ℂ) (hCarry : V.symbol (n + 1) α q = c * V₀.symbol (n + 1) α q₀)
    (hSelf : ∀ i : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf (g j) i V).symbol (n + 1) α q =
        c * (JetKernel.oneStepCanonicalSelf (g₀ j) i V₀).symbol (n + 1) α q₀)
    (hBranch : ∀ r (i : JetKernelOneStepColorDatum (r + 2)),
      (JetKernel.oneStepColorContraction (g j) (r + 2) i (fun _ => V)).symbol (n + 1) α q =
        c * (JetKernel.oneStepColorContraction (g₀ j) (r + 2) i (fun _ => V₀)).symbol (n + 1) α q₀) :
    ((jetKernelCanonicalIntegration g).integration j V).symbol (n + 1) α q =
      c * ((jetKernelCanonicalIntegration g₀).integration j V₀).symbol (n + 1) α q₀ := by
  obtain ⟨hF, hS, hB⟩ :=
    referenceCanonicalIntegration_pretrim_summable_of_shellControl g j hκ hρ S hreserve V hx hsmall hV
  obtain ⟨hF₀, hS₀, hB₀⟩ :=
    referenceCanonicalIntegration_pretrim_summable_of_shellControl g₀ j hκ₀ hρ₀ S₀ hreserve₀ V₀ hx₀ hsmall₀ hV₀
  exact jetCanonicalIntegration_symbol_transport_of_data g g₀ j V V₀ n α q q₀ c hCarry hSelf hBranch
    hκ hκ₀ hρ hρ₀ (half_pos S.scale_pos) (half_pos S₀.scale_pos) hF hF₀ hS hS₀ hB hB₀

end TiltedIsing.Impl.RG
