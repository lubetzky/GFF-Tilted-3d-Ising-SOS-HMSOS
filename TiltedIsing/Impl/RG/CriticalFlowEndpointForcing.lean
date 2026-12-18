-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Shell
public import TiltedIsing.Impl.RG.CriticalFlowComplexMarkedComparison
public import TiltedIsing.Impl.RG.JetKernelMemoryConstant
import TiltedIsing.Impl.RG.CoefficientRgComplexInitialEndpoint
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.CoefficientRgHmsosEqualWeightQuadraticBeta
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2NonreferenceAnalytic
import Mathlib.Tactic

/-! # The two endpoint contributions to forcing on the native sampled chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51
open scoped ENNReal

/-- On one selected physical native chart, the original initial trim has
short memory and the quadratic endpoints cost an extra activity after
subtraction of the propagated quadratic. Both comparisons use the
same prescribed ratios. Constants precede the selection and shell depth
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; the proof of Theorem 5.25 [`thm:critical-flow-fixed-dispersion`]). -/
theorem physicalPacketFour_endpointForcing_on_member
    (support : ℝ) (hsupport : 0 < support) (κmax : {x : ℝ // 0 < x}) :
    ∃ (S e₀ Cq : ℝ) (K : JetFlowConstants), 0 < S ∧ 0 < e₀ ∧ 0 ≤ Cq ∧ K.κ ≤ κmax.val ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (V : JetKernel D.shell.p) (H : SourceCriticalComplexHistory) (z : ℕ → ℂ)
            (e δ : ℝ), 0 ≤ e → e ≤ e₀ → 0 ≤ δ → δ ≤ K.ε₀ →
            H.InDomain e → (∀ k, ‖z k‖ ≤ e) →
            (@JetKernel.trim (jetF54SamplingKernel D) _ V D.shell 0).normAt
              K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) →
            ∀ j : ℕ,
              let ζ := 1 + z (j+1)
              let Z := JetKernel.zero D.shell.p
              let carry : JetFlowLocalVector := (ζ⁻¹ • (H.q j).1, ζ⁻¹ • (H.q j).2, 0)
              ‖criticalComplexOutputReadout D H V z false j -
                criticalComplexOutputReadout D H Z z false j‖ ≤
                K.calculusMemoryConstant * δ * jetFlowDecay ^ j ∧
              ‖criticalComplexOutputReadout D H Z z false j -
                criticalComplexOutputReadout D (criticalComplexPureHistory H.lambda) Z z false j -
                  carry‖ ≤
                Cq * e * (∑ k ∈ Finset.range (j+1),
                  ((2 : ℝ)^(-(3 / 4 : ℝ)))^(j-k) * ‖H.q k‖) := by
  obtain ⟨_,S,η,κ,c₁,cΓ,_,hS,hη,_,hκ,hc₁,hcΓ,hChart⟩ :=
    physicalT2Shell_of_member support hsupport
  let sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨u,hu,hChoose⟩ := jetFlow_choose_calculus_constants
  let κ' : {x : ℝ // 0 < x} := ⟨min u (min κ κmax.val),lt_min hu (lt_min hκ κmax.property)⟩
  obtain ⟨K,hKκ,hK₁,hKΓ,hK⟩ := hChoose κ' (min_le_left _ _) c₁ cΓ hc₁ hcΓ
  let Cq := K.CL * K.ρ⁻¹ ^ 2 * 4 * (K.c₁ / K.cΓ) *
    (K.CLoc + K.C₁ * K.CLoc ^ 2 * K.ε₀) * K.CLoc
  have hCq : 0 ≤ Cq := by
    dsimp only [Cq]
    have hGap : 0 < 1 - jetFlowDecay := by
      apply sub_pos.mpr
      exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    unfold JetFlowConstants.CLoc JetFlowConstants.C₁ JetFlowConstants.cR
    positivity [K.CL_pos, K.epsilon_pos, K.c₁_pos, K.cΓ_pos, K.cS_pos,
      K.mom₁_pos, K.mom₂_pos]
  refine ⟨S,min η K.ε₀,Cq,K,hS,lt_min hη K.epsilon_pos,hCq,?_,?_⟩
  · rw [hKκ]
    exact (min_le_right _ _).trans (min_le_right _ _)
  intro W s b P hs i y D V H z e δ he he₀ hδ hδK hH hz hV j ζ Z carry
  let A := movingNativeChart (P.O i y)
  have heK : e ≤ K.ε₀ := he₀.trans (min_le_right _ _)
  have hS (k : ℕ) : JetKernelTreeShellControl
      (sourceRGShellPairing D (criticalComplexShells D z false k)) K.κ
        (infraredScale D.shell k) K.c₁ K.cΓ := by
    let Hk : Hist k := fun a => (0, z a.val)
    have hHz (k' : ℕ) (h' : k' ≤ k) : physicalShellRatio Hk k' = z k' := by
      simp only [physicalShellRatio,dite_eq_left h',Hk]
    have hNorm := criticalComplexCumulativeNormalization_congr_prefix (j := k - 1)
      (fun j hj => hHz j (hj.trans (Nat.sub_le _ _)))
    have hMult : (physicalKernelChart A false).mult k Hk = criticalComplexShells D z false k := by
      change criticalComplexShells D (physicalShellRatio Hk) false k = criticalComplexShells D z false k
      funext w p
      simp only [criticalComplexShells,hHz k le_rfl,hNorm]
    have hBound := (hChart W s b P hs i y k Hk
      (fun a => (hz a.val).trans (he₀.trans (min_le_left _ _)))).2.2.2.2.1
    change SourceRGShellBounds D k κ c₁ cΓ ((physicalKernelChart A false).mult k Hk) at hBound
    rw [hMult] at hBound
    rw [hK₁,hKΓ]
    exact (coefficientRgReferenceTreeControl_of_smallerWeight hBound.1.2.some K.κ_pos.le
      (hKκ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))).some
  have hV' : (@JetKernel.trim coefficientRgReferenceSampler _ V D.shell 0).normAt
      K.κ K.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * K.cS * δ) := by
    rw [coefficientRgReferenceSampler_trim]
    exact hV
  have hq k : ‖H.q k‖ ≤ e := by
    have hw : 1 ≤ criticalFlowHistoryWeight k := one_le_pow₀
      (Real.one_le_rpow (by norm_num) (by norm_num [criticalHistoryExponent]))
    exact (le_mul_of_one_le_left (norm_nonneg _) hw).trans (hH.1 k)
  exact ⟨coefficientRgComplexInitialEndpoint_le_of_sampledBounds K hK D V H z j
    hδ hδK hV' (fun k _ => (physicalHistoryLocal_magnitude_le H hH k).trans heK)
    (fun k _ => (hz k).trans heK) (fun k _ => hS k),
    coefficientRgComplexQuadraticEndpoint_le_of_sampledBounds K hK D H z j e he heK
      (fun k _ => hq k) (fun k _ => hH.2 k) (fun k _ => hz k) (fun k _ => hS k)⟩

end TiltedIsing.Impl.RG.Packet3
