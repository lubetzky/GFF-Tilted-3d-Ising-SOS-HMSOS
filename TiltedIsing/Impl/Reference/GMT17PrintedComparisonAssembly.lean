-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGateRevised
public import TiltedIsing.Impl.Reference.GMT17PrintedCausalFromFixedRatio
public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedSuccessorReadouts
import TiltedIsing.Impl.Reference.GMT17PrintedComparisonRegressionsRevised
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedCausalPrefix
import TiltedIsing.Impl.Reference.GMT17PrintedFunctionalTrajectory
import TiltedIsing.Impl.Reference.GMT17PrintedJets
import Mathlib.Tactic

/-! # Assembly of the prescribed-history gate on eligible resizes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- At zero activity, both histories and both outgoing increments in the
comparison vanish at every depth, for any adapted chart (Lemma 5.23 [`lem:reference-localization-comparison`]). The input is the zero prefix required by the gate's
non-strict smallness hypothesis at `η = 0`. -/
theorem printedComparison_zeroPrefixV2 (D : AdaptedInfraredCutoffData)
    (J : ℕ) (u : Fin (J + 1) → ℝ) (hu : ∀ k, |u k| ≤ 0) :
    let u' := criticalExtendPrefix u
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let t : ℕ → ℝ := fun k => Δ * u' k
    let v := 4 * u 0
    let a := Real.log (1 - v / 32)
    let ρ := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
    0 < 1 - v / 32 ∧ ρ 0 = 0 ∧
      (∀ k ≤ J + 1, 1 + ρ k ≠ 0) ∧
      PrintedPrescribedPrefix a u' J (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0) ∧
      ∀ j ≤ J, ρ (j + 1) = 0 ∧
        (canonicalReferenceRawQuartic D t ρ j).re / Δ / (1 + ρ (j + 1)) ^ 2 - u' j = 0 ∧
        ((0 : ℝ) / (1 + 0) ^ 2 - 4 * u' j) / 4 = 0 := by
  intro u' Δ t v a ρ
  have hU (k : Fin (J + 1)) : u k = 0 := abs_nonpos_iff.mp (hu k)
  have he : u' = fun _ => 0 := by
    funext k
    simp [u', criticalExtendPrefix, hU]
  have ht : t = fun _ => 0 := by simp [t, he]
  have hv : v = 0 := by simp [v, hU]
  have ha : a = 0 := by simp [a, hv]
  have hn j : Functional.Step 0 j (fun _ => (0, 0)) (fun _ _ => 0) := by
    apply (Functional.step_iff_relational (fun _ => by norm_num)).mpr
    intro d q
    exact ⟨fun _ => 0, fun τ => TreeValue.zero j d τ q, hasSum_zero⟩
  have hprefix : PrintedPrescribedPrefix a u' J (fun _ _ _ => 0) (fun _ => 0) (fun _ => 0) := by
    rw [ha, he]
    refine ⟨bare_zero.symm, rfl, fun _ _ => by norm_num, fun j _ => ⟨?_, jets_zero (j + 1)⟩⟩
    simpa only [mul_zero] using hn j
  obtain ⟨r, A, hr, _, H⟩ := canonicalTaylorRatio_quadratic_prefixV2 D
  have hρ (k : ℕ) (hk : k ≤ J + 1) : ρ k = 0 := by
    have h := H J u' 0 le_rfl hr.le (fun j _ => by simp [he]) k hk
    change |ρ k| ≤ A * (0 : ℝ) ^ 2 at h
    simpa using h
  refine ⟨by simp [hv], (criticalCausalNormalization _).z_zero,
    fun k hk => by simp [hρ k hk], hprefix, ?_⟩
  intro j hj
  have hρ' := hρ (j + 1) (Nat.succ_le_succ hj)
  obtain ⟨r', _, hr', _, H'⟩ := canonicalTaylorRawQuartic_sub_le D
  have hq := H' j t 0 le_rfl hr'.le (fun k _ => by simp [ht])
  have hraw : canonicalReferenceRawQuartic D t ρ j = 0 := by
    simpa [ρ, ht] using hq
  simp [hρ', hraw, he]

/-- The zero and positive activity cases assemble into the gate on
all eligible resizes once the prescribed printed prefixes exist. The
remaining premise concerns only the printed flow, and is uniform in
depth. The chart family, radius and comparison constant have the
scope of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedReferenceLocalizationComparisonV2_of_prefixExistence
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) {rP : ℝ} (hrP : 0 < rP)
    (hPrefix : ∀ (J : ℕ) (u : ℕ → ℝ) (η a : ℝ), 0 < η → η ≤ rP →
      bareCoordinate a = 4 * u 0 → (∀ k ≤ J, |u k| ≤ η) →
      ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ), PrintedPrescribedPrefix a u J V ell z) :
    ∃ S > 0, ReferenceLocalizationComparisonV2
      {D | ∃ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
          (P : VacuumPacketOneMember W support s b) (i : W.weights)
          (y : DressedSourceParameter s.val b) (cut : {x : ℝ // 0 < x}),
        let B := physicalNativeShellChart (movingNativeChart (P.O i y))
        ∃ hcut : cut.val ≤ B.shell.dStar.val, s.val ≤ S ∧ D = criticalResizeCutoff B cut hcut} := by
  obtain ⟨S, r, _, C, hS, hr, _, hC, H⟩ := printedCausalPhysicalComparisonV2_of_printedPrefix E support hsupport
  let r' := min 4 (min r rP)
  refine ⟨S, hS, r', C, lt_min (by norm_num) (lt_min hr hrP),
    (min_le_left _ _).trans_lt (by norm_num), hC, ?_⟩
  intro D hD J u η hη hηr hu u' Δ t v a ρ
  obtain hzero | hpos := hη.eq_or_lt
  · have hU k : |u k| ≤ 0 := hzero.symm ▸ hu k
    obtain ⟨hv, hρ, hdiv, hP, hQ⟩ := printedComparison_zeroPrefixV2 D J u hU
    refine ⟨hv, hρ, hdiv, _, _, _, hP, ?_⟩
    intro j hj
    obtain ⟨hz, hTaylor, hNative⟩ := hQ j hj
    change |ρ (j + 1) - 0| ≤ C * η * (2 : ℝ) ^ (-(j : ℝ) / 2) ∧
      |((canonicalReferenceRawQuartic D t ρ j).re / Δ / (1 + ρ (j + 1)) ^ 2 - u' j) -
        ((0 : ℝ) / (1 + 0) ^ 2 - 4 * u' j) / 4| ≤ C * η ^ 2 * (2 : ℝ) ^ (-(j : ℝ) / 2)
    have hη₀ : η = 0 := hzero.symm
    change ρ (j + 1) = 0 at hz
    change (canonicalReferenceRawQuartic D t ρ j).re / Δ / (1 + ρ (j + 1)) ^ 2 - u' j = 0 at hTaylor
    change ((0 : ℝ) / (1 + 0) ^ 2 - 4 * u' j) / 4 = 0 at hNative
    rw [hTaylor, hNative, hz, hη₀]
    norm_num
  · have hη₄ : η ≤ 4 := hηr.trans (min_le_left _ _)
    have hv : 0 < 1 - v / 32 := by
      dsimp [v]
      linarith only [le_abs_self (u 0), hu 0, hη₄]
    have hU (k : ℕ) (hk : k ≤ J) : |u' k| ≤ η := by
      simpa only [u', criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)] using
        hu ⟨k, Nat.lt_succ_of_le hk⟩
    have hbare : bareCoordinate a = 4 * u' 0 := by
      rw [show a = Real.log (1 - v / 32) from rfl, bareCoordinate, Real.exp_log hv]
      have h0 : u' 0 = u 0 := by simp [u', criticalExtendPrefix]
      rw [h0]
      dsimp only [v]
      ring
    have her := hηr.trans (min_le_right _ _)
    obtain ⟨V, ell, z, hP⟩ := hPrefix J u' η a hpos (her.trans (min_le_right _ _)) hbare hU
    obtain ⟨W, s, b, P, i, y, cut, hcut, hs, rfl⟩ := hD
    obtain ⟨hguard, hComp⟩ := H W s b P hs i y cut hcut η hpos
      (her.trans (min_le_left _ _)) J u' a hbare hU V ell z hP
    refine ⟨hv, (criticalCausalNormalization _).z_zero, fun k hk => (hguard k hk).2,
      V, ell, z, hP, fun j hj => ?_⟩
    obtain ⟨hScalar, hQuartic⟩ := hComp j hj
    rw [canonicalReferenceRawQuartic_betaV2 _ u' j] at hQuartic
    exact ⟨hScalar, hQuartic⟩

/-- The comparison on every eligible resize follows from reality
of the two complex positive-shell readouts on guarded printed inputs.
The actual tested successors and causal ratios are constructed using
that reality criterion, with all radii chosen before the physical
chart and the depth. -/
theorem printedReferenceLocalizationComparisonV2_of_rawReality
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) {rR : ℝ} (hrR : 0 < rR)
    (hReal : ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
      0 ≤ η → η ≤ rR → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      let S := printedFixedRatioSchedule E a w z
      let K := JetKernel.tsum ((S.input (fun k => 1 + (z k : ℂ)) j).contract (S.pair (j + 1))).term
      let t := infraredScale E (j + 2)
      (K.localReadout t).quartic.im = 0 ∧
        ((K.localReadout t).slope 0 0 + (K.localReadout t).slope 0 1).re = 0) :
    ∃ S > 0, ReferenceLocalizationComparisonV2
      {D | ∃ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
          (P : VacuumPacketOneMember W support s b) (i : W.weights)
          (y : DressedSourceParameter s.val b) (cut : {x : ℝ // 0 < x}),
        let B := physicalNativeShellChart (movingNativeChart (P.O i y))
        ∃ hcut : cut.val ≤ B.shell.dStar.val, s.val ≤ S ∧ D = criticalResizeCutoff B cut hcut} := by
  obtain ⟨r, hr, Hraw⟩ := printedPositiveStep_exists_with_readouts_uniform E
  obtain ⟨S, r', hS, hr', H⟩ := printedPrescribedPrefixV2_of_guardedJets_on_resizes E support hsupport
    (lt_min hr hrR) (by
      intro a w z η j hη hηr ha hw₀ hz₀ hw hz
      obtain ⟨V, hV, hre⟩ := Hraw E a w z η j hη (hηr.trans (min_le_left _ _)) ha hw₀ hz₀ hw hz
      obtain ⟨ell, out, hj⟩ := hre.mpr (hReal a w z η j hη (hηr.trans (min_le_right _ _)) ha hw₀ hz₀ hw hz)
      exact ⟨V, ell, out, hV, hj⟩)
  classical
  by_cases hChart : ∃ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
      (P : VacuumPacketOneMember W support s b) (_ : W.weights) (_ : DressedSourceParameter s.val b),
      s.val ≤ S
  · obtain ⟨W, s, b, P, i, y, hs⟩ := hChart
    let B := physicalNativeShellChart (movingNativeChart (P.O i y))
    refine printedReferenceLocalizationComparisonV2_of_prefixExistence E support hsupport hr' ?_
    intro J u η a hη hηr ha hu
    exact H W s b P hs i y B.shell.dStar le_rfl η hη hηr J u a ha hu
  · refine ⟨S, hS, 1, 1, by norm_num, by norm_num, by norm_num, ?_⟩
    rintro D ⟨W, s, b, P, i, y, cut, hcut, hs, hD⟩
    exact (hChart ⟨W, s, b, P, i, y, hs⟩).elim

end TiltedIsing.Impl.Reference.GMT17Printed
