-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceDilationReadout
import Mathlib.Tactic

/-! # Flat-reference decay from the printed-trajectory comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter
open scoped Topology

/-- The consequence of the signed Taylor/printed comparison used in the
flat-reference limit. The profile `l` is the native-chart schedule
obtained from the genuine printed trajectory with its limit set to
`t`. The prefactor on the schedule is uniform in the chart. The
comparison is between the signed native increment and the increment
along this convergent schedule. Manuscript the proof of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
@[expose] def PhysicalPacketFourTrajectoryComparison (support : ℝ) : Prop :=
  ∃ S r A : ℝ, 0 < S ∧ 0 < r ∧ 0 < A ∧
    ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let D := physicalNativeShellChart (movingNativeChart (P.O i y))
        ∀ (t : ℝ), |t| ≤ r →
          ∃ (l : ℕ → ℝ) (B : ℝ),
            Tendsto l atTop (𝓝 t) ∧ (∀ k, |l k| ≤ A * |t|) ∧
            ∀ j, |(coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re -
                (l (j+1) - l j)| ≤ B * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j

/-- The signed upper-shell comparison and the printed-trajectory
comparison give the flat-reference estimate in the native chart.
The common scale and amplitude bounds precede the chart and depth.
Manuscript the proof of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem physicalPacketFour_flatReferenceCancellation_of_trajectoryComparison
    (support : ℝ) (hsupport : 0 < support)
    (hTrajectory : PhysicalPacketFourTrajectoryComparison support) :
    ∃ S e₀ C : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (t : ℝ), |t| ≤ e₀ → ∀ j : ℕ,
            |normalizedPureReferenceBeta D (fun _ => t) j| ≤
              C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * (j : ℝ)) := by
  obtain ⟨ST,rT,A,hST,hrT,hA,hTraj⟩ := hTrajectory
  obtain ⟨SS,rS,hSS,hrS,hSame⟩ :=
    physicalPacketFour_referencePrefixBeta_sameDepth_on_member support hsupport
  obtain ⟨SD,rD,K,hSD,hrD,hK,hShift⟩ :=
    physicalPacketFour_referenceBeta_dyadicShift_of_sameDepth support hsupport
  obtain ⟨SL,e,hSL,he,hFlat⟩ :=
    physicalReferenceFlat_abs_le_on_member_of_trajectoryComparison_and_dyadicShift support hsupport
  obtain ⟨SR,rR,hSR,hrR,hReal⟩ :=
    physicalPacketFour_referenceBeta_eq_re_prefix_on_member support hsupport
  let a := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have ha : a < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let r := min (min rT rS) (min rD (min rR (e / (A+1))))
  have hA1 : 0 < A+1 := add_pos hA one_pos
  have hr : 0 < r := lt_min (lt_min hrT hrS) (lt_min hrD (lt_min hrR (div_pos he hA1)))
  refine ⟨min (min ST SS) (min SD (min SL SR)),r,K/(1-a),
    lt_min (lt_min hST hSS) (lt_min hSD (lt_min hSL hSR)),hr,
    div_pos hK (sub_pos.mpr ha),?_⟩
  intro W s b P hs i y D t ht j
  have hsT : s.val ≤ ST := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsS : s.val ≤ SS := hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsD : s.val ≤ SD := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsL : s.val ≤ SL := hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hsR : s.val ≤ SR := hs.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have htT : |t| ≤ rT := ht.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htS : ‖(t : ℂ)‖ ≤ rS := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ht.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htD : ‖(t : ℂ)‖ ≤ rD := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact ht.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htR : |t| ≤ rR := ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htA : |t| * (A+1) ≤ e := (le_div_iff₀ hA1).mp
    (ht.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have htE : |t| ≤ 3*e := by nlinarith [abs_nonneg t]
  obtain ⟨l,B,hLim,hl,hCompare⟩ := hTraj W s b P hsT i y t htT
  have hlE (k : ℕ) : |l k| ≤ 3*e := (hl k).trans (by nlinarith [abs_nonneg t])
  have hSame' (k : ℕ) := hSame W s b P hsS i y k (fun _ => (t : ℂ))
    ((pi_norm_const_le (t : ℂ)).trans htS)
  have hComplexShift := hShift W s b P hsD i y (t : ℂ) htD hSame'
  let F (k : ℕ) := (coefficientRgComplexReferencePrefixBeta D k (fun _ => (t : ℂ))).re
  have hRealShift (k : ℕ) : |F (k+1) - F k| ≤ K * |t|^2 * a^k := by
    have hh := (Complex.abs_re_le_norm
      (coefficientRgComplexReferencePrefixBeta D (k+1) (fun _ => (t : ℂ)) -
       coefficientRgComplexReferencePrefixBeta D k (fun _ => (t : ℂ)))).trans (hComplexShift k)
    simpa only [F, a, Complex.sub_re, Complex.norm_real, Real.norm_eq_abs] using hh
  have h := hFlat W s b P hsL i y e he le_rfl l t hK.le htE hlE hLim hCompare hRealShift j
  rw [hReal W s b P hsR i y (fun _ => t) (fun _ => htR) j]
  rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  exact h

end TiltedIsing.Impl.RG.Packet3
