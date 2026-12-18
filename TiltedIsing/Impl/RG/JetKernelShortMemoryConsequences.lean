-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import Mathlib.Tactic

/-!
# Short-memory consequences of the exact Fréchet proposition

Theorem 5.17 [`thm:conditional-renormalized-trees`]. These are flow estimates,
not assertions about the absolute mass of a tree family. The
signed tree/flow expansion and positive tree majorant are separately
needed for the source short-memory-summation node.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- The source's short-memory rate with vartheta exactly 3/4. -/
@[expose] noncomputable def jetFlowMemory : ℝ := (2 : ℝ) ^ (-(3 / 4 : ℝ))

/-- The stronger reserved exponent supplies the source's memory exponent,
uniformly in the length of a marked path. -/
theorem jetFlowDecay_pow_le_memory (n : ℕ) : jetFlowDecay ^ n ≤ jetFlowMemory ^ n := by
  apply pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le
  exact (Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (by norm_num : -(7 / 8 : ℝ) < -(3 / 4 : ℝ))).le

/-- Extract the actual beta map and the initial-leaf and two-mark memory
bounds from the literal upstream statement. The neighborhood identity
with the canonical beta is retained in the conclusion.

`CMark≥0,δ≥0` are the positive majorant regime;
`hprop` is the exact proof ingredient. `F,B` have the full
finite history and the entire irrelevant initial carrier as variables.
No tree-mass claim is inferred from a bound on a signed flow. -/
theorem jetFlowShortMemory_of_proposition2
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants) (CMark : ℝ)
    (g : ℕ → JetKernelOneStepPairingData p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (j : ℕ) (δ : ℝ)
    (E : ℕ → Type*) [∀ h, NormedAddCommGroup (E h)] [∀ h, NormedSpace ℂ (E h)]
    (chart : ∀ h, JetFlowNormedChart (E h) p C.κ C.ρ (infraredScale D h))
    (hC : 0 ≤ CMark) (hδ : 0 ≤ δ)
    (hprop : JetFlowProposition2Statement C CMark g D H V₀ j δ E chart) :
    ∃ x₀ : E 0, (chart 0).kernel x₀ = V₀.trim D 0 ∧
    ∃ (F : JetFlowVariables (E 0) j → E (j + 1))
      (B : JetFlowVariables (E 0) j → JetFlowLocalVector),
      (∃ r : ℝ, 0 < r ∧ ∀ x, ‖x‖ < r →
        (chart (j + 1)).kernel (F x) = jetFlowFrom (jetKernelCanonicalIntegration g) D
          (jetFlowHistoryAdd H j x.2) ((chart 0).kernel (x₀ + x.1)) (j + 1) ∧
        B x = jetFlowLocalEncode (jetFlowBetaFrom (jetKernelCanonicalIntegration g) D
          (jetFlowHistoryAdd H j x.2) ((chart 0).kernel (x₀ + x.1)) j)) ∧
      (∀ v : E 0, ‖fderiv ℂ B 0 (v, 0)‖ ≤ CMark * jetFlowMemory ^ j * ‖v‖) ∧
      ‖F 0 - F (-x₀, 0)‖ ≤ jetFlowMemory ^ j * (3 * C.cS * δ) ∧
      (chart (j + 1)).kernel (F (-x₀, 0)) =
        jetFlowFrom (jetKernelCanonicalIntegration g) D H (JetKernel.zero p) (j + 1) ∧
      ‖B 0 - B (-x₀, 0)‖ ≤ CMark * δ * jetFlowMemory ^ j ∧
      B (-x₀, 0) = jetFlowLocalEncode
        (jetFlowBetaFrom (jetKernelCanonicalIntegration g) D H (JetKernel.zero p) j) ∧
      (∀ (k k' : Fin (j + 1)) (v w : JetFlowLocalVector × ℂ),
        ‖fderiv ℂ (fderiv ℂ F) 0 (jetFlowScaleDirection k v)
          (jetFlowScaleDirection k' w)‖ ≤
            CMark * jetFlowMemory ^ (j - min k.val k'.val) * ‖v‖ * ‖w‖) := by
  obtain ⟨x₀, hx₀, F, B, hr, _, _, _, _, hDB, hI, hF0, hB, hB0, _, _, h2⟩ := hprop
  refine ⟨x₀, hx₀, F, B, hr, ?_, ?_, hF0, ?_, hB0, ?_⟩
  · intro v
    exact (hDB v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (jetFlowDecay_pow_le_memory j) hC) (norm_nonneg v))
  · apply hI.trans
    have hq0 : 0 ≤ jetFlowDecay := (Real.rpow_pos_of_pos (by norm_num) _).le
    have hq1 : jetFlowDecay ≤ 1 :=
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
    have hp' : jetFlowDecay ^ (j + 1) ≤ jetFlowDecay ^ j := by
      simpa [pow_succ] using mul_le_of_le_one_right (pow_nonneg hq0 j) hq1
    have hp := hp'.trans (jetFlowDecay_pow_le_memory j)
    exact mul_le_mul_of_nonneg_right hp (by have hh := C.cS_pos; positivity)
  · exact hB.trans (mul_le_mul_of_nonneg_left (jetFlowDecay_pow_le_memory j) (by positivity))
  · intro k k' v w
    exact (h2 k k' v w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (jetFlowDecay_pow_le_memory _) hC) (norm_nonneg v))
      (norm_nonneg w))

end TiltedIsing.Impl.RG
