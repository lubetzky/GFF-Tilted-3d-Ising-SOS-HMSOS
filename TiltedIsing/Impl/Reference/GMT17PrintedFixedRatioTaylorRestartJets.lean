-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorRestartUniform
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorJoinedPrefix
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorResizeBudget
import Mathlib.Tactic

/-! # Scalar and quartic errors from the radial matching seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- The physical matching seed contributes a decaying quadratic error
to each raw readout. The kinetic unit and determinant are bounded
uniformly before the member and resize are selected (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioTaylorRestartJetsV2_on_resizes
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S r g A Q : ℝ, 0 < S ∧ 0 < r ∧ 0 < g ∧ 0 < A ∧ 0 < Q ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let E := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ E.shell.dStar.val),
            let D := criticalResizeCutoff E cut hcut
            ∀ (u z : ℕ → ℝ) (η : ℝ) (j : ℕ),
              0 ≤ η → η ≤ r → z 0 = 0 →
              (∀ k ≤ 1 + j, |u k| ≤ η) → (∀ k ≤ 1 + j, |z k| ≤ g) →
              let Δ := |D.A.toLinearEquiv.toLinearMap.det|
              let t : ℕ → ℝ := fun k => Δ * u k
              let s := infraredScale D.shell (1 + j + 1)
              let U := (criticalCanonicalReferenceUnrescaled D t z (1 + j)).localReadout s
              let T := (printedFixedRatioTaylorZeroSeedV2 D u z j).localReadout s
              let L := linearDispersion D.shell 0 (jetMomentumBasis 0)
              ‖U.slope 0 0 / L - T.slope 0 0 / L‖ ≤ A * η ^ 2 * memory (1 / 2) (1 + j) 0 ∧
                ‖U.quartic / (Δ : ℂ) - T.quartic / (Δ : ℂ)‖ ≤ Q * η ^ 2 * memory (1 / 2) (1 + j) 0 := by
  obtain ⟨S₁, r, g, K, hS₁, hr, hg, hK, H⟩ :=
    printedFixedRatioTaylorRestartReadoutV2_on_resizes support hsupport
  obtain ⟨S₂, m, _, hS₂, hm, _, Hshell⟩ := printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  obtain ⟨S₃, d, _, hS₃, hd, _, Hdet⟩ := printedPhysicalQuartic_detBounds_on_resizes support hsupport
  refine ⟨min S₁ (min S₂ S₃), r, g, 2 * K / m, 2 * K / d, lt_min hS₁ (lt_min hS₂ hS₃),
    hr, hg, by positivity, by positivity, ?_⟩
  intro W s b P hS i y E cut hcut D u z η j hη hηr hz₀ hu hz Δ t σ U T L
  have hL : m ≤ ‖L‖ := (Hshell W s b P
    (hS.trans ((min_le_right _ _).trans (min_le_left _ _))) i y cut hcut).1
  have hΔ : d ≤ Δ := (Hdet W s b P
    (hS.trans ((min_le_right _ _).trans (min_le_right _ _))) i y cut hcut).1
  let v := jetFlowLocalEncode U - jetFlowLocalEncode T
  have hmem : jetFlowDecay ^ j ≤ 2 * memory (1 / 2) (1 + j) 0 := by
    have h := taylor_joined_history_decay_le j
    rw [Nat.add_comm j 1] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    unfold memory
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (1 + j - 0)]
  have hv : ‖v‖ ≤ (2 * K) * η ^ 2 * memory (1 / 2) (1 + j) 0 :=
    (H W s b P (hS.trans (min_le_left _ _)) i y cut hcut u z η j hη hηr hz₀ hu hz).trans
      ((mul_le_mul_of_nonneg_left hmem (by positivity : 0 ≤ K * η ^ 2)).trans_eq (by ring))
  have hS : ‖U.slope 0 0 - T.slope 0 0‖ ≤ ‖v‖ :=
    (norm_le_pi_norm (v.2.1 0) 0).trans
      ((norm_le_pi_norm v.2.1 0).trans ((norm_fst_le v.2).trans (norm_snd_le v)))
  have hQ : ‖U.quartic - T.quartic‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  constructor
  · rw [← sub_div, norm_div]
    refine (div_le_div_of_nonneg_right (hS.trans hv) (hm.le.trans hL)).trans ?_
    exact (div_le_div_of_nonneg_left (by unfold memory; positivity) hm hL).trans_eq (by ring)
  · have hΔ' : d ≤ ‖(Δ : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hd.le.trans hΔ)]
      exact hΔ
    rw [← sub_div, norm_div]
    refine (div_le_div_of_nonneg_right (hQ.trans hv) (hd.le.trans hΔ')).trans ?_
    exact (div_le_div_of_nonneg_left (by unfold memory; positivity) hd hΔ').trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Printed
