-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSignedFromExpanded
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterWindowInputs
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumOuterWindowInputs
import TiltedIsing.Impl.RG.CoefficientRgMovingSourceWindowNorm
import TiltedIsing.Impl.RG.MovingFirstIntegrationEffectiveNorm
import Mathlib.Tactic

/-! # The selected absolute budgets dominate the signed raw windows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped ENNReal Topology

/-- The original signed window coefficients converge and are dominated by
the very same compensated absolute inputs used for the expanded mass. -/
theorem vacuumPlanar_rawWindowInputs_of_selectedActivities
    [LinearOrder FieldOccurrence] {s bStar : ℝ} {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    {C : FirstStepFamilyConstants} (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (K : FirstStepFamilyData (DressedSourceParameter s bStar) C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (z : DressedSourceParameter s bStar) (O : AdaptedInfraredCutoffData)
    (a b : {x : ℝ // 0 < x}) (κ ρ : ℝ) (ρm : NNReal) (B : ℝ≥0∞) (Rsrc dOrd δ : ℝ)
    (T : RGTorusShape) (e : CoefficientRgEdge)
    (hρm : 0 < ρm) (hB : B < ⊤) (hR : 0 < Rsrc)
    (h : VacuumPlanarSelectedActivitiesAt Q K L M sites z O a b κ ρ ρm B Rsrc dOrd δ T e) :
    ∃ (hp : ∀ i j, i ≠ j → 2 * (movingNativeScale O.shell.dStar).val <
      momentumTorusDistance (O.shell.p i) (O.shell.p j))
      (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q K L M 1 sites z) a b ≠ ⊤)
      (hE : anchoredKernelNorm (vacuumPlanarOuterOrdinaryEnvelope Q K L M sites z) a b ≠ ⊤),
    let V₀ := (movingFirstStepPhysicalInteraction Q L M K z sites a b (movingNativeScale O.shell.dStar)
      O.shell.p hp hK).toJetKernel
    let V₁ := (vacuumPlanarOuterOrdinaryInteraction Q K L M sites z a b
      (movingNativeScale O.shell.dStar) O.shell.p hp hE).toJetKernel
    let J := JetKernel.localize O.shell.p O.shell.dStar.val (coefficientRgCompensatingJet z.val)
    let V := coefficientRgCompensatedInitialInteraction V₀ O.shell.dStar.val z.val
    let A := vacuumPlanarCompensatedEnvelope V₁ J
    let U : SourceWord → Raw := fun w => match w with
      | [] => V.value
      | f :: fs => firstStepOrderedSourceEndpoint (movingFirstStepBulkKernel Q K L M sites z)
        O.shell.p (f,fs)
    let E : SourceWord → Raw := fun w => match w with
      | [] => A.value
      | f :: fs => firstStepOrderedSourceEndpoint (vacuumPlanarOuterMarkedEnvelope Q K L M sites z)
        O.shell.p (f,fs)
    let Uwin (W : Finset HexVertex) : SourceWord → Raw := fun w => match w with
      | [] => sourceRGRawAdd (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel
          (fun S => vacuumPlanarOuterOrdinaryWindow Q K L M sites z S W) O.shell.p)) J.value
      | f :: fs => firstStepOrderedSourceEndpoint
          (fun S m => movingFirstStepMarkedWindowCoefficient Q K L M sites z S m W) O.shell.p (f,fs)
    let gc := sourceRGShellPairing O (movingNativeCorrectionSymbol O)
    let N := movingNativeChart O
    let g := sourceRGShellPairing N (adaptedInfraredShellMultiplier (physicalNativeShellChart N) 0)
    (∀ w n a x, Tendsto (fun W => Uwin W w n a x) atTop (𝓝 (U w n a x))) ∧
    (∀ W w n a x, ‖Uwin W w n a x‖ ≤ ‖E w n a x‖) ∧
    (∀ w n a x, ‖U w n a x‖ ≤ ‖E w n a x‖) ∧
    VacuumPlanarExpandedActivityMass gc g E T e := by
  obtain ⟨hOrd,hAbs,hSum,hK,hp,hE,_,_,hMass⟩ := h
  let marked := vacuumPlanarOuterMarkedEnvelope Q K L M sites z
  obtain ⟨hmarked,hdom⟩ := vacuumPlanarOuterMarkedEnvelope_bounds_of_absoluteSeries
    Q K L M sites z a b ρm hρm hB.ne hAbs
  have hwin W : firstBulkSourceMarkedNorm
      (fun S m => movingFirstStepMarkedWindowCoefficient Q K L M sites z S m W) a b ρm ≤ B :=
    (vacuumPlanar_markedNorm_mono_of_norm_le _ marked a b ρm (fun S m => hdom S m W)).trans hmarked
  have hzero := movingFirstStepSignedKernel_anchoredNorm_le_of_marked Q L M K z sites a b
    (ENNReal.ofReal dOrd) ENNReal.ofReal_ne_top hOrd
  have hv := (movingFirstStepBulkKernel_markedNorm_le_of_windowBounds Q K L M sites z
    hR hSum a b ρm hzero (Eventually.of_forall hwin)).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top,hB⟩)
  refine ⟨hp,hK,hE,?_⟩
  intro V₀ V₁ J V A U E Uwin gc N g
  have hmarkedWin (f : PosWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :=
    vacuumPlanar_markedRawWindow_limits_of_outerBudgets Q K L M sites z hR hSum
      a b ρm hρm hB hAbs hv O.shell.p f n α x
  have hordWin (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :=
    vacuumPlanar_compensatedRawWindow_limits_of_outputBounds Q L M sites K z O a b hp hK
      (ENNReal.ofReal dOrd) ENNReal.ofReal_ne_top hOrd n α x
  have hlim (w : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      Tendsto (fun W => Uwin W w n α x) atTop (𝓝 (U w n α x)) := by
    cases w with
    | nil => exact (hordWin n α x).2
    | cons f fs => exact (hmarkedWin (f,fs) n α x).2
  have hdomWin (W : Finset HexVertex) (w : SourceWord) (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
      ‖Uwin W w n α x‖ ≤ ‖E w n α x‖ := by
    cases w with
    | nil =>
      refine ((hordWin n α x).1 W).trans_eq ?_
      rw [show E [] n α x = A.value n α x from rfl, vacuumPlanarCompensatedEnvelope_norm V₁ J]
      rw [vacuumPlanarOuterOrdinaryInteraction_value_norm Q K L M sites z
        a b (movingNativeScale O.shell.dStar) O.shell.p hp hE]
      rfl
    | cons f fs => exact (hmarkedWin (f,fs) n α x).1 W
  exact ⟨hlim,hdomWin,vacuumPlanarInput_norm_le_of_windowLimit Uwin U E hlim hdomWin,hMass⟩

end TiltedIsing.Impl.RG.Packet3

