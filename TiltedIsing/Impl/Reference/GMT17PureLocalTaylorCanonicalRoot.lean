-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeSymbols
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorLocalLeafTransport
public import TiltedIsing.Impl.RG.JetKernelTreeSampledPositive
public import TiltedIsing.Impl.RG.JetKernelTreeRootIdentification
public import TiltedIsing.Impl.RG.JetKernelReadoutChart
import TiltedIsing.Impl.RG.JetKernelOneStepWickCanonicalIntegration
import TiltedIsing.Impl.RG.JetKernelTreeJointMoments
import TiltedIsing.Impl.RG.JetKernelInputEvaluation
import Mathlib.Tactic

/-! # Signed roots of the actual pure reference output

At a terminal shell the project readout uses the unrescaled kernel.
Its no-contraction term is the complete shell input, and its contracted
terms use ordered tuples of local leaves and trimmed child trees.
This is the lattice-side expansion for manuscript Lemma 5.23 [`lem:reference-localization-comparison`].
-/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem symbol_tsum_of_normal_mass {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ) :
    Summable (fun i => (K i).symbol (n+1) α q) ∧
    (JetKernel.tsum K).symbol (n+1) α q = ∑' i, (K i).symbol (n+1) α q := by
  let phase (x : RGAnchoredPositionTuple (n+1)) :=
    Complex.exp (Complex.I * ((∑ j, jetLabelSign (α j) *
      momentumPairing (q j) (rgIntegerDisplacement (x.val j))) : ℂ))
  let f (m : Fin (n+2) → JetMultiIndex) (i : I) (x : RGAnchoredPositionTuple (n+1)) :=
    (K i).value (n+2) (fun j => (α j,m j)) x.val * phase x
  have h (m : Fin (n+2) → JetMultiIndex) : Summable (Function.uncurry (f m)) := by
    apply Summable.of_norm
    apply (jetKernelTree_joint_weighted_summable K κ ρ s hρ hs hK n
      (fun j => (α j,m j))).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro ix
    have hp : ‖phase ix.2‖ = 1 := by
      simp [phase, Complex.norm_exp, Complex.mul_re, Complex.im_sum, Complex.mul_im]
    change ‖(K ix.1).value (n+2) (fun j => (α j,m j)) ix.2.val * phase ix.2‖ ≤ _
    rw [norm_mul, hp, mul_one]
    apply le_mul_of_one_le_right (norm_nonneg _)
    apply Real.one_le_exp
    exact mul_nonneg hκ (Real.sqrt_nonneg _)
  have hterm (m : Fin (n+2) → JetMultiIndex) :
      Summable (fun i => (∑' x, f m i x) * jetWordMultiplier α m q) :=
    (h m).prod.mul_right _
  change Summable (fun i => ∑ m, (∑' x, f m i x) * jetWordMultiplier α m q) ∧ _
  refine ⟨summable_sum (fun m _ => hterm m), ?_⟩
  change (∑ m, (∑' x, (∑' i, (K i).value (n+2) (fun j => (α j,m j)) x.val) *
    phase x) * jetWordMultiplier α m q) =
    ∑' i, ∑ m, (∑' x, f m i x) * jetWordMultiplier α m q
  rw [Summable.tsum_finsetSum (fun m _ => hterm m)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [tsum_mul_right]
  apply congrArg (· * jetWordMultiplier α m q)
  refine Eq.trans (tsum_congr fun x => ?_) (h m).tsum_comm
  exact tsum_mul_right.symm

private theorem readout_tsum_of_normal_mass {I : Type*} {p : Fin 2 → ℝ × ℝ}
    (K : I → JetKernel p) (Q : JetKernelTreeNormParameters)
    (hκ : 0 < Q.κ) (hρ : 1 ≤ Q.ρ)
    (hK : (∑' i, (K i).normAt Q.κ Q.ρ Q.s) < ⊤) :
    HasSum (fun i => jetFlowLocalEncode ((K i).localReadout Q.s))
      (jetFlowLocalEncode ((JetKernel.tsum K).localReadout Q.s)) := by
  let u (i : I) : JetKernelFiniteInputSpace p Q :=
    ⟨K i, (ENNReal.le_tsum (f := fun i => (K i).normAt Q.κ Q.ρ Q.s) i).trans_lt hK⟩
  have hu : Summable (fun i => ‖u i‖) := by
    change Summable (fun i => ((K i).normAt Q.κ Q.ρ Q.s).toReal)
    exact ENNReal.summable_toReal hK.ne
  have hsum : (∑' i, u i).val = JetKernel.tsum K := jetKernelInputChart_tsum_kernel Q u hu
  obtain ⟨C,hC,hbound⟩ := jetLocalReadout_norm_bound Q.κ hκ
  let F := jetKernelReadoutContinuous p Q hκ C hC.le
    (fun K hK => hbound p K Q.ρ Q.s hρ Q.scale_pos hK)
  have hf : HasSum (fun i => F (u i)) (F (∑' i, u i)) := F.hasSum hu.of_norm.hasSum
  change HasSum (fun i => jetFlowLocalEncode ((K i).localReadout Q.s))
    (jetFlowLocalEncode ((∑' i, u i).val.localReadout Q.s)) at hf
  rw [hsum] at hf
  exact hf

/-- The reduced signed family with the sampler of the actual canonical flow.
Every descendant is trimmed in the same chart as the terminal readout. -/
@[expose] noncomputable def canonicalReferenceIrrelevantFamily [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p)
    (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (j : ℕ) :=
  jetKernelTreeSampledPositiveFamily (jetKernelCanonicalIntegration g) D H
    (fun _ : Unit => V₀.trim D 0) j

/-- With the normal expansion of the incoming irrelevant flow, the
actual canonical reference output is the signed tree sum with its
input carry included. The bound supplies convergence of the contracted
root terms at the terminal shell. -/
theorem criticalCanonicalReferenceUnrescaled_eq_rootSeries_of_childMass
    (D : AdaptedInfraredCutoffData) (t : ℝ) (z : ℕ → ℝ) (j : ℕ)
    {κ ρ c₁ cΓ ε y : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (ht : |t| ≤ ε) (hε : ε ≤ 1/96) (hy : 0 ≤ y) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let g := criticalCanonicalReferencePairing D z
    let G := jetKernelCanonicalIntegration g
    let H := criticalCanonicalReadoutHistory (fun _ => t) z j
    let s := infraredScale D.shell j
    let K := canonicalReferenceIrrelevantFamily g D.shell H (JetKernel.zero D.shell.p) j
    let V := jetKernelTreeInputFamily s (H.localCoefficients j) K
    let x := (6*ρ^2+ρ^4)*ε + y
    JetKernelTreeShellControl (g j) κ s c₁ cΓ →
    (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
    JetKernel.tsum K = G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) j →
    (∑' i, (K i).normAt κ ρ s) ≤ ENNReal.ofReal y →
    (c₁ / cΓ) * x ≤ 1 →
    let R := jetKernelTreeContractedRootTerm G j V 1
    let T := Sum.elim V R
    criticalCanonicalReferenceUnrescaled D (fun _ => t) z j = JetKernel.tsum T ∧
      (∑' i, (T i).normAt κ ρ (s/2)) < ⊤ ∧
      (∀ (n : ℕ) (α : Fin (n+2) → Fin 4) (q : Fin (n+2) → ℝ × ℝ),
        Summable (fun i => (T i).symbol (n+1) α q) ∧
        (criticalCanonicalReferenceUnrescaled D (fun _ => t) z j).symbol (n+1) α q =
          ∑' i, (T i).symbol (n+1) α q) ∧
      (0 < κ → 1 ≤ ρ →
        HasSum (fun i => jetFlowLocalEncode ((T i).localReadout (s/2)))
          (jetFlowLocalEncode
            ((criticalCanonicalReferenceUnrescaled D (fun _ => t) z j).localReadout (s/2)))) := by
  intro g G H s K V x S hreserve htree hK hsmall R T
  let : JetSamplingKernel := jetF54SamplingKernel D
  have hε₀ : 0 ≤ ε := (abs_nonneg t).trans ht
  have hloc : H.localCoefficients j = ⟨0, 0, (t : ℂ)⟩ := rfl
  have hV : (∑' i, (V i).normAt κ ρ s) ≤ ENNReal.ofReal x := by
    apply (jetKernelTreeInputFamily_sum_normAt_le s (H.localCoefficients j) K κ ρ ε
      S.scale_pos hε₀ ?_ ?_ ?_).trans
    · rw [ENNReal.ofReal_add (by positivity) hy]
      exact add_le_add le_rfl hK
    all_goals simp [hloc, hε₀, ht]
  have hcoeff := jetKernelTree_coefficient_summable_all K κ ρ s hρ S.scale_pos
    (hK.trans_lt ENNReal.ofReal_lt_top)
  have hinput : JetKernel.tsum V = G.flowInput D.shell H (JetKernel.zero D.shell.p) j := by
    rw [jetKernelTreeInputFamily_tsum s (H.localCoefficients j) K hcoeff, htree]
    rfl
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hratio : 0 ≤ c₁/cΓ := div_nonneg S.line_pos.le S.gram_pos.le
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hζ : ‖(1 : ℂ)-1‖ ≤ ε := by simpa using hε₀
  have hroot := jetKernelTreeContractedRootTerm_tsum_eq g j κ ρ s c₁ cΓ ε 1 S
    hκ hρ hε hζ hreserve V x hx hV hsmall
  have hpreR := jetKernelTreeContractedRootTerm_sum_pretrimNorm_le G j κ ρ s c₁ cΓ
    jetKernelOneStepSelfConstant ε 1 (S.oneStepEstimate ρ ε 1 hρ hε)
    hζ hreserve V x hx hCs hV hratio hsmall
  have hpreV : (∑' i, (V i).pretrimNorm κ ρ s) < ⊤ := by
    apply lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i =>
      (V i).pretrimNorm_le_twice_normAt κ ρ s hρ S.scale_pos)
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num) (hV.trans_lt ENNReal.ofReal_lt_top)
  have hRV := jetKernelTree_sum_normAt_half_lt_top_of_pretrim R κ ρ s hκ
    S.scale_pos.le (hpreR.trans_lt ENNReal.ofReal_lt_top)
  have hVV := jetKernelTree_sum_normAt_half_lt_top_of_pretrim V κ ρ s hκ S.scale_pos.le hpreV
  have hmass : (∑' i, (T i).normAt κ ρ (s/2)) < ⊤ := by
    rw [ENNReal.summable.tsum_sum ENNReal.summable]
    exact ENNReal.add_lt_top.mpr ⟨hVV,hRV⟩
  have hU : criticalCanonicalReferenceUnrescaled D (fun _ => t) z j = JetKernel.tsum T := by
    rw [show JetKernel.tsum T = (JetKernel.tsum V).add (JetKernel.tsum R) from
      jetKernelTree_tsum_sum V R
        (jetKernelTree_coefficient_summable_all V κ ρ (s/2) hρ (half_pos S.scale_pos) hVV)
        (jetKernelTree_coefficient_summable_all R κ ρ (s/2) hρ (half_pos S.scale_pos) hRV),
      show JetKernel.tsum R = G.betaKernel j 1 (JetKernel.tsum V) from hroot]
    change G.integration j (G.flowInput D.shell H (JetKernel.zero D.shell.p) j) = _
    rw [hinput]
    apply JetKernel.ext_value
    funext n a p
    simp [JetKernelIntegration.integration, JetKernelIntegration.betaKernel, JetKernel.normalize,
      JetKernel.add, add_assoc]
  refine ⟨hU, hmass, ?_, ?_⟩
  · intro n α q
    rw [hU]
    exact symbol_tsum_of_normal_mass T κ ρ (s/2) hκ hρ (half_pos S.scale_pos) hmass n α q
  · intro hκ' hρ'
    rw [hU]
    exact readout_tsum_of_normal_mass T ⟨κ,ρ,s/2,hρ,half_pos S.scale_pos⟩ hκ' hρ' hmass

end TiltedIsing.Impl.Reference
