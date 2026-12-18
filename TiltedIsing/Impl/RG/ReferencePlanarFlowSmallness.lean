-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarFlowNormalization
import Mathlib.Tactic

/-! # Uniform preabsorption smallness for planar marked trees -/

public section
namespace TiltedIsing.Impl.RG

/-- A sufficiently small history radius, depending only on the fixed flow
constants, supplies the preabsorption condition at every scale. -/
theorem referencePlanar_preabsorption_smallness (C : JetFlowConstants) :
    ∃ r : ℝ, 0 < r ∧ r ≤ C.ε₀ ∧
      ∀ ε δ : ℝ, 0 ≤ δ → δ ≤ ε → ε ≤ r → ∀ h : ℕ,
        (C.c₁ / C.cΓ) *
          (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1 := by
  have hloc : 0 ≤ C.CLoc := by dsimp [JetFlowConstants.CLoc]; positivity
  have hq : 0 ≤ jetFlowDecay := Real.rpow_nonneg (by norm_num) _
  have hq1 : jetFlowDecay ≤ 1 :=
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
  have hC₁ : 0 ≤ C.C₁ := by
    dsimp [JetFlowConstants.C₁]
    apply div_nonneg
    · dsimp [JetFlowConstants.cR]; positivity [C.cS_pos, C.mom₁_pos, C.c₁_pos, C.cΓ_pos]
    · linarith
  let B := C.CLoc + 3 * C.cS + C.C₁ * C.CLoc ^ 2
  let K := (C.c₁ / C.cΓ) * B
  have hB : 0 ≤ B := by dsimp [B]; positivity [C.cS_pos]
  have hK : 0 ≤ K := by dsimp [K]; positivity [C.c₁_pos, C.cΓ_pos]
  let r := min C.ε₀ (min 1 (1 / (K + 1)))
  have hr : 0 < r := by dsimp [r]; positivity [C.epsilon_pos]
  refine ⟨r, hr, min_le_left _ _, ?_⟩
  intro ε δ hδ hδε hε h
  have he : 0 ≤ ε := hδ.trans hδε
  have he0 : ε ≤ C.ε₀ := hε.trans (min_le_left _ _)
  have he1 : ε ≤ 1 := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have her : ε ≤ 1 / (K + 1) := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu := (jetKernelTreeUnabsorbedMajorant_le_majorant C ε δ hδ h).trans
    (jetKernelTreeScalarMajorant_bound C ε δ hδ hδε he0 h)
  change jetKernelTreePreabsorptionMajorant C ε δ h ≤ _ at hu
  have hp : jetFlowDecay ^ h * (3 * C.cS * δ) ≤ 3 * C.cS * δ :=
    mul_le_of_le_one_left (by positivity [C.cS_pos]) (pow_le_one₀ hq hq1)
  have hs : ε ^ 2 ≤ ε := by nlinarith
  have hd := mul_le_mul_of_nonneg_left hδε (show 0 ≤ 3 * C.cS by positivity [C.cS_pos])
  have hf := mul_le_mul_of_nonneg_left hs (mul_nonneg hC₁ (sq_nonneg C.CLoc))
  have hmass : C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h ≤ B * ε := by
    dsimp [B]; nlinarith
  have hm := mul_le_mul_of_nonneg_left hmass (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
  have hdiv : K * ε ≤ 1 := by
    have hh := (le_div_iff₀ (show 0 < K + 1 by linarith)).mp her
    nlinarith
  calc
    _ ≤ K * ε := by dsimp [K]; nlinarith
    _ ≤ 1 := hdiv

/-- For a sufficiently small history, the marked-tree flow record needs
only the one-step, trim, normalization and local-history estimates. -/
theorem referencePlanar_markedTreeFlow_of_small_history {p : Fin 2 → ℝ × ℝ}
    (C : JetFlowConstants) :
    ∃ r : ℝ, 0 < r ∧ r ≤ C.ε₀ ∧
    ∀ (G : JetKernelIntegration p) (D : InfraredShellData)
      (H : JetKernelPrescribedHistory) (j : ℕ) (ε δ : ℝ),
    0 ≤ δ → δ ≤ ε → ε ≤ r →
    (∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h)) →
    (∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε) →
    (∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h)) →
    (∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε) →
    ReferencePlanarMarkedTreeFlow C G D H j ε δ := by
  obtain ⟨r, hr, hr₀, hs⟩ := referencePlanar_preabsorption_smallness C
  refine ⟨r, hr, hr₀, ?_⟩
  intro G D H j ε δ hδ hδε hε hstep hnorm htrim hlocal
  exact referencePlanar_markedTreeFlow_of_bounds C G D H j ε δ hδε (hε.trans hr₀)
    hstep hnorm htrim hlocal (fun h _ => hs ε δ hδ hδε hε h)

end TiltedIsing.Impl.RG
