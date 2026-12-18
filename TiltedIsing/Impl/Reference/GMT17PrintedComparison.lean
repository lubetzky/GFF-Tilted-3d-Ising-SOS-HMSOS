-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonAssembly
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedGuardedTreeReflection
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedCausalPrefix
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedProbeReflection
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPositiveStep
import Mathlib.Tactic

/-! # The reference comparison for the prescribed printed history -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- Horizontal reflection on the two conserving jets gives reality of
the actual raw successor readouts uniformly in the depth. -/
theorem printedRawReadouts_real_uniform (E : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
      0 ≤ η → η ≤ r → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      let S := printedFixedRatioSchedule E a w z
      let K := JetKernel.tsum ((S.input (fun k => 1 + (z k : ℂ)) j).contract (S.pair (j + 1))).term
      let t := infraredScale E (j + 2)
      (K.localReadout t).quartic.im = 0 ∧
        ((K.localReadout t).slope 0 0 + (K.localReadout t).slope 0 1).re = 0 := by
  obtain ⟨rS, hrS, Hstep⟩ := printedPositiveStep_exists_of_guard_uniform E
  obtain ⟨rK, κ, b, hrK, hκ, hb, Hraw⟩ := printedFixedRatioSchedule_rawOutput_of_step_uniform E
  refine ⟨min rS rK, lt_min hrS hrK, ?_⟩
  intro a w z η j hη hηr ha hw₀ hz₀ hw hz S K t
  let s : ShellHistory (j + 1) := fun i => (w i, z i)
  obtain ⟨V, hV⟩ := Hstep a w z η j hη (hηr.trans (min_le_left _ _)) ha hw₀ hz₀
    (fun i _ => hw i) (fun i _ => hz i)
  obtain ⟨hK, hform⟩ := Hraw E a w z η j hη (hηr.trans (min_le_right _ _)) ha hw₀ hz₀ hw hz V hV
  have ht : 0 < t := div_pos E.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨F, hF, _⟩ := printedQuartic_germ_of_chargeForm E hV K hκ.le hb' ht hK (hform 1)
  obtain ⟨G, hG, hDeriv⟩ := printedQuadratic_germ_of_chargeForm E hV K hκ hb' ht hK (hform 0)
  have ⟨hQ, hS⟩ := printedGuardedTree_horizontal_on_jetProbes E a j s hz₀ (fun i => hz i)
  have hQ' (q : Probe (j + 2) 4) (hc : q.color = id) :
      V 1 (printedHorizontalProbe q) = star (V 1 q) :=
    (hV.2 1 (printedHorizontalProbe q)).unique ((hV.2 1 q).star.congr_fun (hQ q hc))
  have hS' (q : Probe (j + 2) 2) (hc : q.color = fun _ => 0) :
      V 0 (printedHorizontalProbe q) = star (V 0 q) :=
    (hV.2 0 (printedHorizontalProbe q)).unique ((hV.2 0 q).star.congr_fun (hS q hc))
  exact (printedJets_exists_iff_rawReadouts_real E hV K hκ hb' ht hK hform).mp
    ⟨_, _, printedJets_of_probeReflection hF hG hQ' hS' hDeriv⟩

/-- The prescribed printed prefix exists on one radius before all
eligible members, resizes and finite depths. -/
theorem printedPrescribedPrefixV2_on_resizes
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let B := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (_ : cut.val ≤ B.shell.dStar.val),
            ∀ (e : ℝ), 0 < e → e ≤ r → ∀ (J : ℕ) (u : ℕ → ℝ) (a : ℝ),
              bareCoordinate a = 4 * u 0 → (∀ k ≤ J, |u k| ≤ e) →
              ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ), PrintedPrescribedPrefix a u J V ell z := by
  obtain ⟨r, hr, Hreal⟩ := printedRawReadouts_real_uniform E
  obtain ⟨r', hr', H⟩ := printedPositiveStep_exists_with_readouts_uniform E
  refine printedPrescribedPrefixV2_of_guardedJets_on_resizes E support hsupport (lt_min hr hr') ?_
  intro a w z η j hη hηr ha hw₀ hz₀ hw hz
  obtain ⟨V, hV, hReal⟩ := H E a w z η j hη (hηr.trans (min_le_right _ _)) ha hw₀ hz₀ hw hz
  obtain ⟨ell, out, hJets⟩ := hReal.mpr
    (Hreal a w z η j hη (hηr.trans (min_le_left _ _)) ha hw₀ hz₀ hw hz)
  exact ⟨V, ell, out, hV, hJets⟩

/-- The signed localization comparison on all eligible resizes,
with the common radius and constant of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedReferenceLocalizationComparisonV2_on_resizes
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ReferenceLocalizationComparisonV2
      {D | ∃ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
          (P : VacuumPacketOneMember W support s b) (i : W.weights)
          (y : DressedSourceParameter s.val b) (cut : {x : ℝ // 0 < x}),
        let B := physicalNativeShellChart (movingNativeChart (P.O i y))
        ∃ hcut : cut.val ≤ B.shell.dStar.val, s.val ≤ S ∧ D = criticalResizeCutoff B cut hcut} := by
  obtain ⟨r, hr, Hreal⟩ := printedRawReadouts_real_uniform E
  exact printedReferenceLocalizationComparisonV2_of_rawReality E support hsupport hr Hreal

/-- The reference comparison on the native family. This is
the defining chart set of the printed adapter, obtained by
using the base cutoff as the resize. -/
theorem physicalPacketFour_referenceLocalizationComparisonV2
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S > 0, ReferenceLocalizationComparisonV2
      {D | ∃ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
          (P : VacuumPacketOneMember W support s b) (i : W.weights) (y : DressedSourceParameter s.val b),
        s.val ≤ S ∧ D = physicalNativeShellChart (movingNativeChart (P.O i y))} := by
  classical
  by_cases hShell : Nonempty InfraredShellData
  · obtain ⟨E⟩ := hShell
    obtain ⟨S, hS, h⟩ := printedReferenceLocalizationComparisonV2_on_resizes E support hsupport
    obtain ⟨r, C, hr, hrEight, hC, h⟩ := h
    refine ⟨S, hS, r, C, hr, hrEight, hC, fun D hD => h D ?_⟩
    obtain ⟨W, s, b, P, i, y, hs, rfl⟩ := hD
    let B := physicalNativeShellChart (movingNativeChart (P.O i y))
    exact ⟨W, s, b, P, i, y, B.shell.dStar, le_rfl, hs, rfl⟩
  · exact ⟨1, by norm_num, 1, 1, by norm_num, by norm_num, by norm_num,
      fun D _ => (hShell ⟨D.shell⟩).elim⟩

end TiltedIsing.Impl.Reference.GMT17Printed
