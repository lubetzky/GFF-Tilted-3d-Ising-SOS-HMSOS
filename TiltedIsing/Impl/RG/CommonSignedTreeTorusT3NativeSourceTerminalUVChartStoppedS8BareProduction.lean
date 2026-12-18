-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarActivity
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
import TiltedIsing.Impl.RG.FirstTreesPatternSeries
import Mathlib.Tactic.NormNum

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge MeasureTheory Transfer Weak51
open scoped ENNReal Topology

/-- On the selected frame, the absolute bare activity supplies a common
Gram realization, nonzero patch determinants and finite rooted series for
both absorbed cutoff rows. The chart cap is fixed before temperature. -/
theorem s8Stopped_bareProduction_of_absorbedChartCap
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (S : S8Selection F W) {pressure : ℝ} (hp : 0 < pressure)
    (hpressure : ∀ i : W.weights, pressure ≤ freeDimerPressure i.val)
    (hScale : S.s.val ≤ (vacuumPlanarAbsorbedChartMass_of_supportBound
      S.support.val pressure S.support.property hp).choose) :
    ∃ (u m a : ℝ) (L : ℕ+) (M : W.weights → Dimers.PlaneHoneycombMatching),
      0 ≤ m ∧ 0 < a ∧ ∀ᶠ β : ℝ in atTop, ∀ {Nseed : ℕ} (p : S8SelectorPoint S Nseed β),
      let O := S.P.O p.i p.y
      let K := S.P.K p.i
      ∃ (white : HexCoord → CorrectGramSpace) (black : CorrectGramBlackForm → CorrectGramSpace),
        FirstStepFamilyGramRepresentation K.covariance K.weights p.y (3 * S.P.C.ordinaryMass) u white black ∧
        (∀ P c, vacuumPlanarSplitCoefficient p.cert K.weights c P ≠ 0 →
          (selectedPatchMatrix (vacuumPlanarInputPatch L (M p.i) c P).2.2 K.weights).det ≠ 0) ∧
        (∀ j w, Integrable (physicalTorusUVLocalCorrection
          (sourceFastSetup p.frame.family p.frame.member) O j w) (volume.prod volume)) ∧
        (∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
          (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup p.frame.family p.frame.member) O j w q‖
            ∂(volume.prod volume)) ≤ m) ∧
        ∀ j x, firstTreePatternSeries TorusFirstTreesPlanarInput.support
          (fun P => 2 * ∑ c, vacuumPlanarSplitActivity p.cert K.weights L (M p.i) black u m a c P)
          (vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow p.frame.family p.frame.member O j)) x ≠ ⊤ := by
  let chart := vacuumPlanarAbsorbedChartMass_of_supportBound S.support.val pressure S.support.property hp
  obtain ⟨m, G₀, hm, hmSmall, hG, hChart⟩ := chart.choose_spec.2 S.P.C S.s hScale
  obtain ⟨u,a,d,hu,ha,_,_,hBranch,L,M,hActivity⟩ :=
    physicalFieldBarePlanar_rootedActivity_of_packetOneEnvelopes F.D hL hP (C₀ := S.P.C)
      (fun i : W.weights => i.val) hp hG hm hmSmall (t := 0) le_rfl (by positivity) hpressure
  refine ⟨u,m,a,L,M,hm,ha,hActivity.mono ?_⟩
  intro β hActivity Nseed p O K
  obtain ⟨white,black,hGram,_⟩ :=
    firstStepFamily_uniformGram K.covariance K.weights u hu p.y
  obtain ⟨hDet,hRoot⟩ := hActivity p.hβ p.ξ.val
    (coefficientRgSlopeMemSlice F.range p.ξ.property β) p.cert p.i K p.y
    (S.P.weight_eq p.i) white black hGram
  have hSource : (S.P.fast p.i).source.chart = kasteleynFamilyChart p.i.val := rfl
  let fz : Σ f : DressedDispersionSourceFastFamily, DressedSourceParameter f.s₀.val f.bStar :=
    ⟨p.frame.family,p.frame.member⟩
  let yz : Σ f : DressedDispersionSourceFastFamily, DressedSourceParameter f.s₀.val f.bStar :=
    ⟨S.P.fast p.i,p.y⟩
  have hFrame : fz = yz := by
    apply Sigma.ext p.hf
    have hRec := eqRec_heq
      (φ := fun f => DressedSourceParameter f.s₀.val f.bStar) p.hf p.frame.member
    change HEq (p.hf ▸ p.frame.member :
      DressedSourceParameter (S.P.fast p.i).s₀.val (S.P.fast p.i).bStar) p.frame.member at hRec
    exact hRec.symm.trans (heq_of_eq p.member_eq)
  let Rows (z : Σ f : DressedDispersionSourceFastFamily, DressedSourceParameter f.s₀.val f.bStar) :=
    (∀ j w, Integrable (physicalTorusUVLocalCorrection (sourceFastSetup z.1 z.2) O j w)
      (volume.prod volume)) ∧
    (∀ j w, ((2 * Real.pi) ^ 2)⁻¹ *
      (∫ q, ‖physicalTorusUVLocalCorrection (sourceFastSetup z.1 z.2) O j w q‖
        ∂(volume.prod volume)) ≤ m) ∧
    ∀ j x, (∑' y, vacuumPlanarAbsorbedLine (physicalVacuumNativeLatticeRow z.1 z.2 O j) x y) ≤
      ENNReal.ofReal G₀
  have hY : Rows yz := hChart p.i.val (S.P.fast p.i) p.y O K hSource
    (S.P.support_eq p.i).le rfl (S.P.chart p.i p.y) (S.P.covariance_eq p.i p.y)
  obtain ⟨hLocal,hMass,hLine⟩ : Rows fz := hFrame.symm ▸ hY
  refine ⟨white,black,hGram,hDet,hLocal,hMass,fun j x => ?_⟩
  let v := (pressure / 4) / 16
  have hv : 0 < v := by dsimp only [v]; positivity
  refine firstTreePatternSeries_ne_top _ _ _ v hv (ENNReal.ofReal G₀) (2 * ENNReal.ofReal d)
    (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) (hLine j) ?_ ?_ x
  · intro z
    have hRoot' := hRoot z
    simp only [zero_mul, Real.exp_zero, ENNReal.ofReal_one, one_mul] at hRoot'
    refine (le_of_eq ?_).trans (mul_le_mul_right hRoot' 2)
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro P
    split <;> simp only [v, mul_assoc, mul_zero]
  · calc
      _ = 2 * (4 * (ENNReal.ofReal G₀ * ENNReal.ofReal d / ENNReal.ofReal v)) := by
        simp only [div_eq_mul_inv]
        ac_rfl
      _ ≤ 2 * (1 / 4) := mul_le_mul_right hBranch 2
      _ < 1 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
            rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
            norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2 (by norm_num)

end TiltedIsing.Impl.RG.Packet3
