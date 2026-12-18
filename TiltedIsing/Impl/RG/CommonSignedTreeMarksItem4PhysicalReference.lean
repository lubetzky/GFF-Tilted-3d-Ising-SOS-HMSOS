-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
public import Mathlib.Analysis.Analytic.Basic
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CriticalFlowReferenceCausalMarks
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedQuarticBounds
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedRatioBounds
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import TiltedIsing.Impl.RG.CommonSignedTreePhysicalBounds
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import Mathlib.Tactic

/-! # The actual causal scalar retains its two quartic endpoints -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Metric Set
open TiltedIsing.Impl.Reference.GMT17NativeShell (unitProfile)

/-- The packet scalar is the prescribed-prefix reference observable
on its actual native chart. The phase, normalization and slope component agree. -/
theorem physicalItem4_referenceScalar_eq_prefix (A : AdaptedInfraredCutoffData)
    (J : ℕ) (q z : Fin (J+1) → ℂ) :
    physicalT2ReferenceScalar A J q z = criticalComplexPrefixScalar (physicalNativeShellChart A) J (q,z) := by
  have hExt (u : Fin (J+1) → ℂ) : physicalT2ExtendPrefix u = criticalExtendComplexPrefix u := by
    funext i
    by_cases hi : i ≤ J
    · simp only [physicalT2ExtendPrefix, criticalExtendComplexPrefix, dite_eq_left hi,
        dite_eq_left (Nat.lt_succ_of_le hi)]
    · simp only [physicalT2ExtendPrefix, criticalExtendComplexPrefix, dite_eq_right hi,
        dite_eq_right (show ¬ i < J+1 by omega)]
  unfold physicalT2ReferenceScalar criticalComplexPrefixScalar criticalComplexPrescribedScalar
  rw [hExt q, hExt z]
  rfl

/-- The pre-substitution memory dominates the slower causal target. -/
theorem physicalItem4_referenceDecay_le (J k : ℕ) :
    jetFlowDecay ^ (J-k) ≤ memory (3/4) J k := by
  unfold jetFlowDecay memory
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [Nat.cast_nonneg (α := ℝ) (J-k)]

/-- Common shell and kinetic budgets for the packet's pure reference.
The shell cap, kinetic lower bound, and calculus constants precede
the member and its chart. -/
theorem physicalItem4_referenceShellBudget_before_member (support : ℝ) (hsupport : 0 < support) :
    ∃ (S m : ℝ) (C : JetFlowConstants), 0 < S ∧ 0 < m ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
          ∀ (z : ℂ), ‖z‖ ≤ 1 / 96 → ∀ J,
            Nonempty (JetKernelTreeShellControl
              (sourceRGShellPairing D (criticalComplexShells D (fun _ => z) true J))
              C.κ (infraredScale D.shell J) C.c₁ C.cΓ) := by
  obtain ⟨I,M,S,_,_,_,_,hI,hM,hS,_,_,_,_,hCharts⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let X := {x : (w : LiquidHoneycombWeights) ×
      (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
    x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
    firstStepFamilyMovingSupportConstant x.2.1.source ≤ support ∧ x.2.1.s₀.val ≤ S ∧
    S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let A (x : X) := movingNativeChart x.val.2.2.2
  let D (x : X) := physicalNativeShellChart (A x)
  have hChart (x : X) := hCharts x.val.1 x.val.2.1 x.property.1 x.property.2.1
    x.property.2.2.1 x.val.2.2.1 x.val.2.2.2 x.property.2.2.2
  have hScale (x : X) : (D x).shell.dStar.val ≤ S := by
    change x.val.2.2.2.shell.dStar.val/2 ≤ S
    rw [x.property.2.2.2.1]
    linarith only [x.property.2.2.1, x.val.2.1.s₀.property]
  obtain ⟨κ,c₁,cΓ,hκ,hc₁,hcΓ,hShell⟩ :=
    coefficientRgComplexReferencePairing_uniform_of_chart D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
      M I S hM hI hS (fun x => (hChart x).2.1) (fun x => (hChart x).1) hScale
  letI sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κ₀,hκ₀,hChoose⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C,hCκ,hC₁,hCΓ,hC⟩ :=
    hChoose ⟨min κ₀ κ,lt_min hκ₀ hκ⟩ (min_le_left _ _) c₁ cΓ hc₁ hcΓ
  have hSin (x : X) (z : ℂ) (hz : ‖z‖ ≤ 1/96) (J : ℕ) :
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (D x) (criticalComplexShells (D x) (fun _ => z) true J))
        C.κ (infraredScale (D x).shell J) C.c₁ C.cΓ) := by
    obtain ⟨T⟩ := hShell x z hz J
    rw [hC₁,hCΓ]
    exact coefficientRgReferenceTreeControl_of_smallerWeight T C.κ_pos.le
      (hCκ.trans_le (min_le_right _ _))
  have hLinear (x : X) : I⁻¹ ≤ ‖linearDispersion (D x).shell 0 (jetMomentumBasis 0)‖ := by
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by simp [q,jetMomentumBasis,Prod.norm_def]
    have h := (D x).A.symm.toContinuousLinearMap.le_opNorm ((D x).A q)
    change ‖(D x).A.symm ((D x).A q)‖ ≤ ‖(D x).A.symm.toContinuousLinearMap‖ * ‖(D x).A q‖ at h
    rw [(D x).A.symm_apply_apply,hq] at h
    rw [adaptedLinearDispersion_norm,← one_div,div_le_iff₀ hI,mul_comm _ I]
    exact h.trans (mul_le_mul (hChart x).1 (momentumProductNorm_le _) (norm_nonneg _) hI.le)
  have hm : 0 < I⁻¹ := inv_pos.mpr hI
  refine ⟨S, I⁻¹, C, hS, hm, hC, ?_⟩
  intro W s b P hcap i y
  let x : X := ⟨⟨i.val, P.fast i, y, P.O i y⟩, rfl, (P.support_eq i).le, hcap, P.chart i y⟩
  exact ⟨hLinear x, hSin x⟩

/-- Physical prescribed-prefix reference marks on the packet member.
A ratio derivative preserves both quartic endpoint activities, while
a quartic derivative removes one endpoint activity (Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem physicalItem4_referenceMarks_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ η K Cq Cz : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < η ∧ 0 < K ∧ 0 < Cq ∧ 0 < Cz ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ → ∀ J,
          let A := movingNativeChart (P.O i y)
          let f := fun v : (Fin (J+1) → ℂ) × (Fin (J+1) → ℂ) =>
            physicalT2ReferenceScalar A J v.1 v.2
          let U := ball 0 (4*e) ×ˢ ball 0 η
          AnalyticOnNhd ℂ f U ∧
          ∀ v ∈ U, ‖f v‖ ≤ K*e^2 ∧ 1 + f v ≠ 0 ∧
            ∀ k : Fin (J+1),
              ‖fderiv ℂ f v (Pi.single k 1,0)‖ ≤ Cq*e*jetFlowDecay ^ (J - k.val) ∧
              ‖fderiv ℂ f v (0,Pi.single k 1)‖ ≤ Cz*e^2*jetFlowDecay ^ (J - k.val)
    := by
  obtain ⟨S, m, C, hS, hm, hC, hBudget⟩ :=
    physicalItem4_referenceShellBudget_before_member support hsupport
  letI sampler : JetSamplingKernel := coefficientRgReferenceSampler
  have hη : C.ε₀ ≤ 1/96 := hC.radius_le.trans (by norm_num)
  obtain ⟨r,hr,hAna⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C hC hm C.epsilon_pos hη
  obtain ⟨p,Cq,hp,hCq,hQ⟩ := coefficientRgPrescribedReferenceQuarticMarks_le_of_shellControl C hC hm
  obtain ⟨q,Cz,hq,hCz,hZ⟩ := coefficientRgPrescribedReferenceRatioMarks_le_of_shellControl C hC hm
  obtain ⟨K,hK,hMag⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C hC
  let K' := 16*K/m
  have hK' : 0 < K' := by dsimp [K']; positivity
  let e₀ := min (min p q) (min (min r C.ε₀/4) (min 1 (1/(2*K'))))
  have he₀ : 0 < e₀ := lt_min (lt_min hp hq) (lt_min
    (div_pos (lt_min hr C.epsilon_pos) (by norm_num))
    (lt_min zero_lt_one (by positivity)))
  refine ⟨S,e₀,C.ε₀,K',Cq,Cz,hS,he₀,C.epsilon_pos,hK',hCq,hCz,?_⟩
  intro W s b P hcap i y e he he0 J A' f U
  let D := physicalNativeShellChart A'
  obtain ⟨hLinear, hShell⟩ := hBudget W s b P hcap i y
  have hEq : f = criticalComplexPrefixScalar D J := by
    funext v
    exact physicalItem4_referenceScalar_eq_prefix A' J v.1 v.2
  have hePQ : e ≤ min p q := he0.trans (min_le_left _ _)
  have heR : 4*e ≤ min r C.ε₀ := by
    have h : e ≤ min r C.ε₀ / 4 :=
      (he0.trans (min_le_right _ _)).trans (min_le_left _ _)
    linarith
  have heE : e ≤ min 1 (1/(2*K')) :=
    (he0.trans (min_le_right _ _)).trans (min_le_right _ _)
  rw [hEq]
  refine ⟨(hAna D (4*e) (by positivity) (heR.trans (min_le_left _ _))
    hLinear (fun z hz => hShell z (hz.trans hη)) J).1,?_⟩
  intro v hv
  let l := criticalExtendComplexPrefix v.1
  let z := criticalExtendComplexPrefix v.2
  have hv₁ : ‖v.1‖ < 4*e := mem_ball_zero_iff.mp hv.1
  have hv₂ : ‖v.2‖ < C.ε₀ := mem_ball_zero_iff.mp hv.2
  have hl (k : ℕ) (hk : k ≤ J) : ‖l k‖ ≤ 4*e := by
    simpa only [l,criticalExtendComplexPrefix,dite_eq_left (Nat.lt_succ_of_le hk)] using
      (norm_le_pi_norm v.1 ⟨k,Nat.lt_succ_of_le hk⟩).trans hv₁.le
  have hz (k : ℕ) (hk : k ≤ J) : ‖z k‖ ≤ 1/96 := by
    simpa only [z,criticalExtendComplexPrefix,dite_eq_left (Nat.lt_succ_of_le hk)] using
      ((norm_le_pi_norm v.2 ⟨k,Nat.lt_succ_of_le hk⟩).trans hv₂.le).trans hη
  have hS' (k : ℕ) (hk : k ≤ J) :
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D z true k))
        C.κ (infraredScale D.shell k) C.c₁ C.cΓ) := by
    have hEq : criticalComplexShells D z true k =
        criticalComplexShells D (fun _ => z k) true k := by
      funext w p
      rw [criticalComplexShells_reference_eq,criticalComplexShells_reference_eq]
    rw [hEq]
    exact hShell _ (hz k hk) k
  have hMag' : ‖criticalComplexPrefixScalar D J v‖ ≤ K'*e^2 := by
    calc
      _ ≤ K*(4*e)^2/‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ :=
        (hMag D l z J (4*e) (by positivity) (heR.trans (min_le_right _ _)) hl hz hS').1
      _ ≤ K*(4*e)^2/m :=
        div_le_div_of_nonneg_left (by positivity) hm hLinear
      _ = _ := by dsimp only [K']; ring
  have hSmall : ‖criticalComplexPrefixScalar D J v‖ ≤ 1/2 := by
    refine hMag'.trans ?_
    calc
      _ ≤ K' * e := mul_le_mul_of_nonneg_left
        (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr (heE.trans (min_le_left _ _)))]) hK'.le
      _ ≤ _ := by
        have ht := (le_div_iff₀ (by positivity : 0 < 2*K')).mp (heE.trans (min_le_right _ _))
        linarith only [ht,show e*(2*K') = 2*(K'*e) by ring]
  have hGuard : 1+criticalComplexPrefixScalar D J v ≠ 0 := by
    intro h
    have hn := norm_one_add_ge (x := criticalComplexPrefixScalar D J v)
    rw [h,norm_zero] at hn
    linarith
  refine ⟨hMag',hGuard,fun k => ?_⟩
  have hqk := (hQ D e he (hePQ.trans (min_le_left _ _))
    hLinear hShell J v hv k).1
  have hzk := (hZ D e he (hePQ.trans (min_le_right _ _))
    hLinear hShell J v hv k).1
  exact ⟨hqk, hzk⟩

end TiltedIsing.Impl.RG.Packet3
