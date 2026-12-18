-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCorrectionContinuity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
import TiltedIsing.Impl.RG.CoefficientRgSampledSignedSeedContinuity
import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import Mathlib.Tactic

/-! # Continuity of the compensated physical input on the moving chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Dimers Lozenge
open scoped ENNReal ComplexConjugate

local instance packetFourOuterCoefficientOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

private theorem packetFour_compensator_coefficient_continuous
    {Y : Type} [TopologicalSpace Y] (p : Y → Fin 2 → ℝ × ℝ)
    (y : Y → PhysicalChartParameter) (hy : Continuous y) (s : ℝ)
    (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun t => (JetKernel.localize (p t) s (coefficientRgCompensatingJet (y t))).value n l z := by
  have hOnsite (d : ℕ) (hd : 2 ≤ d) (he : Even d) (a : Fin d → JetLeg)
      (hb : InfraredBalancedLabels fun i => (a i).1) (hm : ∀ t, jetWordMomentum (p t) a = 0)
      (c : Y → ℂ) (hc : Continuous c) :
      Continuous fun t => (JetKernel.onsite (p t) d hd he a hb (hm t) (c t)).value n l z := by
    unfold JetKernel.onsite
    dsimp only
    split_ifs <;> first | exact hc.mul_const _ | exact continuous_const
  have hNu (w : Fin 2) : Continuous fun t => (coefficientRgCompensatingJet (y t)).nu w := by
    by_cases hw : w = 0
    · simpa only [coefficientRgCompensatingJet, hw, ite_true] using hy.fst
    · simpa only [coefficientRgCompensatingJet, hw, ite_false] using hy.fst.star
  have hV (w i : Fin 2) : Continuous fun t => (coefficientRgCompensatingJet (y t)).slope w i := by
    by_cases hi : i = 0 <;> by_cases hw : w = 0
    · simpa only [coefficientRgCompensatingJet, hi, hw, ite_true] using hy.snd.fst
    · simpa only [coefficientRgCompensatingJet, hi, hw, ite_true, ite_false, Function.comp_def] using
        (continuous_neg : Continuous (Neg.neg : ℂ → ℂ)).comp hy.snd.fst.star
    · simpa only [coefficientRgCompensatingJet, hi, hw, ite_true, ite_false] using hy.snd.snd
    · simpa only [coefficientRgCompensatingJet, hi, hw, ite_false, Function.comp_def] using
        (continuous_neg : Continuous (Neg.neg : ℂ → ℂ)).comp hy.snd.snd.star
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum]
  apply Continuous.add
  · apply Continuous.add
    · apply continuous_finsetSum
      intro w _
      exact hOnsite 2 (by decide) (by decide) (jetQuadraticWord w JetMultiIndex.zero)
        (jetQuadraticWord_balanced _ _) (fun t => jetQuadraticWord_momentum (p t) _ _) _ ((hNu w).const_mul s)
    · apply continuous_finsetSum
      intro wi _
      exact hOnsite 2 (by decide) (by decide) (jetQuadraticWord wi.1 (JetMultiIndex.unit wi.2))
        (jetQuadraticWord_balanced _ _) (fun t => jetQuadraticWord_momentum (p t) _ _) _ ((hV wi.1 wi.2).const_mul _)
  · exact hOnsite 4 (by decide) (by decide) jetQuarticWord jetQuarticWord_balanced
      (fun t => jetQuarticWord_momentum (p t)) _ continuous_const

/-- The actual first integration followed by exact quadratic compensation
is coefficientwise continuous. The native lift uses a fixed scale and
retains the moving Fermi phase for each coefficient (the proof of Lemma 5.27 [`lem:moving-first-integration`]). -/
theorem physicalPacketFour_outerInput_continuous_of_signedCoefficients
    {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ} (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (sites : ℕ ≃ HexCoord) (a c : {x : ℝ // 0 < x})
    (hMark : ∀ y, firstBulkSourceMarkedNorm
      (movingFirstStepBulkKernel Q (P.K i) P.packingSize (P.packing i) sites y) a c 0 < ⊤)
    (hSigned : ∀ I, Continuous fun y => movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i)
      1 sites y I) (n : ℕ) (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) :
    Continuous fun y => (physicalT2OuterInput Q P i y sites a c (hMark y)).value n l z := by
  let Y := DressedSourceParameter s.val b
  let p (y : Y) := (P.O i y).shell.p
  have hScale (y : Y) : (P.O i y).shell.dStar = s := (P.chart i y).1
  have hSep (y : Y) (w w' : Fin 2) (h : w ≠ w') :
      2 * (movingNativeScale s).val < momentumTorusDistance (p y w) (p y w') := by
    rw [← hScale y]
    exact physicalT2_nativeSeparated (P.O i y) w w' h
  have hAnchor (y : Y) : anchoredKernelNorm
      (movingFirstStepSignedKernel Q (P.K i) P.packingSize (P.packing i) 1 sites y) a c ≠ ⊤ := by
    have hk := (hMark y).ne
    rw [firstBulkSourceMarkedNorm_zero] at hk
    simpa only [movingFirstStepBulkKernel_zero_index] using hk
  have hU := coefficientRgMovingFirstStep_jetKernel_continuous_of_signedCoefficients Q P.packingSize
    (P.packing i) sites (fun _ : Y => P.K i) id a c (movingNativeScale s) p
    (physicalPacketFour_outerChart_continuous P i).1 hSep hAnchor hSigned n l z
  have hJ := packetFour_compensator_coefficient_continuous p (fun y : Y => y.val)
    continuous_subtype_val s.val n l z
  refine (hU.add hJ).congr ?_
  intro y
  let O := P.O i y
  let K r (h : ∀ w w' : Fin 2, w ≠ w' → 2 * r.val < momentumTorusDistance (p y w) (p y w')) :=
    (movingFirstStepPhysicalInteraction Q P.packingSize (P.packing i) (P.K i) y sites a c
      r (p y) h (hAnchor y)).toJetKernel
  have hRes (r r' : {x : ℝ // 0 < x}) (he : r = r') (h : _) (h' : _) : K r h = K r' h' := by
    cases he
    rfl
  have hUeq := hRes (movingNativeScale s) (movingNativeScale O.shell.dStar)
    (congrArg movingNativeScale (hScale y).symm) (hSep y) (physicalT2_nativeSeparated O)
  let J r := JetKernel.localize (p y) r (coefficientRgCompensatingJet y.val)
  have hJeq : J s.val = J O.shell.dStar.val :=
    congrArg J (congrArg Subtype.val (hScale y).symm)
  change (K (movingNativeScale s) (hSep y)).value n l z + (J s.val).value n l z =
    (K (movingNativeScale O.shell.dStar) (physicalT2_nativeSeparated O)).value n l z +
      (J O.shell.dStar.val).value n l z
  rw [hUeq, hJeq]

end TiltedIsing.Impl.RG.Packet3
