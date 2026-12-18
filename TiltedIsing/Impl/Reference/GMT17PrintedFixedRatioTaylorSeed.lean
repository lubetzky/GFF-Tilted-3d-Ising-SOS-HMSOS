-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.JetKernelTreeNormalStep
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorCanonicalFirstOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCanonicalEndpoint
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelSamplingTrimSeries
import TiltedIsing.Impl.RG.JetKernelTreeRootSeriesIdentities
import Mathlib.Tactic

/-! # The physical matching-shell seed for the fixed-ratio comparison -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG
open scoped ENNReal

/-- The surviving matching-shell addresses have at least two onsite
quartic inputs. At each address normalize at the prescribed next ratio
before applying the actual trim at shell one. -/
@[expose] noncomputable def printedFixedRatioTaylorSeedTerm
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) :=
  let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
  let Q : Unit → JetKernel D.shell.p := fun _ => jetLocalQuartic D.shell.p (u 0 : ℂ)
  letI : JetSamplingKernel := jetF54SamplingKernel D
  fun i : JetKernelTreeBranchingIndex G 0 Unit =>
    (jetKernelTreeBranchingTerm G 0 Q (1 + (z 1 : ℂ)) i).trim D.shell 1

private theorem matchingShell_localize_quartic (p : Fin 2 → ℝ × ℝ) (s : ℝ) (c : ℂ) :
    JetKernel.localize p s ⟨0, 0, c⟩ = jetLocalQuartic p c := by
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]

private theorem matchingShell_unrescaled_eq
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) (hz : z 0 = 0) :
    let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
    let Q := jetLocalQuartic D.shell.p (u 0 : ℂ)
    criticalCanonicalReferenceUnrescaled D u z 0 = Q.add (G.branchingPart 0 Q) := by
  intro G Q
  letI : JetSamplingKernel := jetF54SamplingKernel D
  have hQ : G.flowInput D.shell (criticalCanonicalReadoutHistory u z 0) (JetKernel.zero D.shell.p) 0 = Q := by
    rw [JetKernelIntegration.flowInput, JetKernelIntegration.irrelevantFlow, trim_zero_reference]
    change (JetKernel.localize D.shell.p (infraredScale D.shell 0) ⟨0, 0, (u 0 : ℂ)⟩).add _ = Q
    rw [matchingShell_localize_quartic]
    exact add_zero _
  have hself : G.selfPart 0 Q = JetKernel.zero D.shell.p := by
    apply JetKernel.ext_value
    funext n a x
    change (∑' i : JetKernelOneStepCanonicalSelfIndex,
      (JetKernel.oneStepCanonicalSelf (criticalCanonicalReferencePairing D z 0) i Q).value n a x) = 0
    simp only [Q, reference_self_quartic_eq_zero D z hz, JetKernel.zero, tsum_zero]
  change G.integration 0 (G.flowInput D.shell _ _ 0) = _
  rw [hQ, JetKernelIntegration.integration, hself]
  apply JetKernel.ext_value
  funext n a x
  change Q.value n a x + 0 + (G.branchingPart 0 Q).value n a x = _
  simp only [add_zero, JetKernel.add]

/-- Under the matching-shell budget, the actual first
prepared Taylor interaction is a signed sum of only branching terms.
Its positive norm mass is quadratic in the bare quartic, uniformly
for all charts with the supplied common shell and trim constants. -/
theorem printedFixedRatioTaylorSeed_hasSum_of_shellControl
    (C : JetFlowConstants) (H : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) (hz : z 0 = 0)
    (hz₁ : |z 1| ≤ 1 / 96)
    (S : JetKernelTreeShellControl (criticalCanonicalReferencePairing D z 0)
      C.κ (infraredScale D.shell 0) C.c₁ C.cΓ)
    (hu : (C.c₁ / C.cΓ) * (C.ρ ^ 4 * |u 0|) ≤ 1) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let F := printedFixedRatioTaylorSeedTerm D u z
    let K := ((criticalCanonicalReferenceUnrescaled D u z 0).normalize (1 + (z 1 : ℂ))).trim D.shell 1
    (∀ i, (F i).IsIrrelevant) ∧
      (∑' i, (F i).normAt C.κ C.ρ (infraredScale D.shell 1)) ≤
        ENNReal.ofReal (C.cR * (2 * (C.c₁ / C.cΓ) * (C.ρ ^ 4 * |u 0|) ^ 2)) ∧
      JetKernel.tsum F = K ∧
      ∀ (R : ℝ) (n : ℕ) (φ : JetLowFamily R (n + 2)), φ.SummableFirst →
        Summable (fun i => ‖(F i).lowForm n φ‖) ∧
          HasSum (fun i => (F i).lowForm n φ) (K.lowForm n φ) := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro F K
  let g := criticalCanonicalReferencePairing D z
  let G := jetKernelCanonicalIntegration g
  let Q : Unit → JetKernel D.shell.p := fun _ => jetLocalQuartic D.shell.p (u 0 : ℂ)
  let s := infraredScale D.shell 0
  let ζ : ℂ := 1 + (z 1 : ℂ)
  let x := C.ρ ^ 4 * |u 0|
  let B := jetKernelTreeBranchingTerm G 0 Q ζ
  have hs := S.scale_pos
  have hb := zero_lt_one.trans_le C.rho_ge_one
  have ht : infraredScale D.shell 1 = s / 2 := infraredScale_succ D.shell 0
  have hζ : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hz₁
  have hres : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    linarith only [jetSharp_normalization_reserve ζ hζ, C.gram_reserve]
  have hA := S.oneStepEstimate C.ρ (1 / 96) ζ hb le_rfl
  have hQ : (∑' i, (Q i).normAt C.κ C.ρ s) ≤ ENNReal.ofReal x := by
    rw [tsum_fintype, Fintype.sum_unique]
    simpa only [Q, x, Complex.norm_real, Real.norm_eq_abs] using
      jetLocalQuartic_normAt_le D.shell.p (u 0 : ℂ) C.κ C.ρ s hs
  have htrim (L : JetKernel D.shell.p) :
      (L.trim D.shell 1).normAt C.κ C.ρ (s / 2) ≤
        ENNReal.ofReal C.cR * L.pretrimNorm C.κ C.ρ s := by
    rw [← ht, ← coefficientRgReferenceSampler_trim D L 1]
    exact @JetFlowCalculusBounds.trim_bound coefficientRgReferenceSampler C H
      D.shell 0 (coefficientRgReferenceSampler_valid D 1) _ L
  have hlam := div_nonneg C.c₁_pos.le C.cΓ_pos.le
  have hpre := jetKernelTreeBranchingTerm_sum_pretrimNorm_le G 0 C.κ C.ρ s C.c₁ C.cΓ
    jetKernelOneStepSelfConstant (1 / 96) ζ hA hζ hres Q x (by positivity) hQ hlam hu
  have hB : (∑' i, (B i).normAt C.κ C.ρ (s / 2)) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun i => (B i).normAt_half_le_pretrimNorm _ _ _ C.κ_pos.le hs.le)).trans_lt
      (hpre.trans_lt ENNReal.ofReal_lt_top)
  have hF : (∑' i, (F i).normAt C.κ C.ρ (s / 2)) ≤ ENNReal.ofReal (C.cR * (2 * (C.c₁ / C.cΓ) * x ^ 2)) := by
    rw [ENNReal.ofReal_mul (zero_le_one.trans
      (@JetFlowCalculusBounds.cR_ge_one coefficientRgReferenceSampler C H))]
    exact (ENNReal.tsum_le_tsum (fun i => htrim (B i))).trans
      (ENNReal.tsum_mul_left.trans_le (mul_le_mul_right hpre _))
  have hQsum : JetKernel.tsum Q = Q () := by
    apply JetKernel.ext_value
    funext n a y
    change (∑' i, (Q i).value n a y) = (Q ()).value n a y
    rw [tsum_fintype, Fintype.sum_unique]
  have hBsum : JetKernel.tsum B = (G.branchingPart 0 (Q ())).normalize ζ := by
    rw [← hQsum]
    exact jetKernelTree_branchingPart_tsum_of_joint_summable g 0 C.κ C.ρ s C.c₁ C.cΓ S hb Q ζ
      (hQ.trans_lt ENNReal.ofReal_lt_top)
      (jetKernelTree_coefficient_summable_all B C.κ C.ρ (s / 2) hb (half_pos hs) hB)
  have hvalid := jetF54SamplingKernel_valid D 1
  have he : JetKernel.tsum F = K := by
    have hD := JetKernel.trim_tsum_of_sum_normAt_lt_top B C.κ C.ρ (s / 2)
      C.κ_pos hb (half_pos hs) hB D.shell 1 hvalid
    change JetKernel.tsum (fun i => (B i).trim D.shell 1) =
      ((criticalCanonicalReferenceUnrescaled D u z 0).normalize ζ).trim D.shell 1
    rw [← hD, hBsum, matchingShell_unrescaled_eq D u z hz, JetKernel.normalize_add]
    have hloc := matchingShell_localize_quartic D.shell.p s (u 0 : ℂ)
    let L := JetKernel.localize D.shell.p s ⟨0, 0, (u 0 : ℂ)⟩
    let N := (G.branchingPart 0 (Q ())).normalize ζ
    have hL := JetKernel.normalize_localize_finiteAt D.shell.p s ⟨0, 0, (u 0 : ℂ)⟩ ζ C.κ C.ρ (s / 2)
    have hNL : ((G.branchingPart 0 (Q ())).normalize ζ).FiniteAt C.κ C.ρ (s / 2) := by
      rw [← hBsum]
      exact (JetKernel.tsum_normAt_le B C.κ C.ρ (s / 2)).trans_lt hB
    change N.trim D.shell 1 = (((Q ()).normalize ζ).add N).trim D.shell 1
    have hLQ : L = Q () := hloc
    rw [show ((Q ()).normalize ζ).add N = (L.normalize ζ).add N from
      congrArg (fun W => (W.normalize ζ).add N) hLQ.symm]
    rw [JetKernel.trim_add_of_finiteAt hL hNL C.κ_pos hb (half_pos hs) D.shell 1 hvalid]
    rw [JetKernel.trim_normalize_localize]
    apply JetKernel.ext_value
    funext n a y
    exact (zero_add _).symm
  refine ⟨fun i => (B i).trim_isIrrelevant D.shell 1, ht ▸ hF, he, ?_⟩
  intro R n φ hφ
  have hfin := hF.trans_lt ENNReal.ofReal_lt_top
  apply testedRoot_hasSum_of_mass_and_coefficients F K C.κ_pos.le hb (half_pos hs) hfin _ n φ hφ
  intro m a y
  rw [← he]
  exact (jetKernelTree_coefficient_summable_all F C.κ C.ρ (s / 2) hb (half_pos hs) hfin m a y).hasSum

end TiltedIsing.Impl.Reference.GMT17Printed
