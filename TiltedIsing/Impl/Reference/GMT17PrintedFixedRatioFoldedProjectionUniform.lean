-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionComparison
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpointComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineFreshComparison
import Mathlib.Tactic

/-! # Uniform projection replacement on the folded schedules -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Placing the projection cut at two selects sine preparation throughout
the input recursion. The seed already includes the top preparation. -/
theorem printedFixedRatioFoldedProjectionCut_two_rawReadout
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (carry : Bool) (fresh line d : ℕ) :
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    (printedFixedRatioFoldedProjectionCut D a w z carry fresh line 2).rawReadout D ζ d =
      (printedFixedRatioFoldedLineCut D a w z fresh line).rawReadout D ζ d := by
  intro ζ
  let S := printedFixedRatioFoldedProjectionCut D a w z carry fresh line 2
  let T := printedFixedRatioFoldedLineCut D a w z fresh line
  have h : S.inherit ζ d = T.inherit ζ d :=
    inherit_congr_positive S T ζ d rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun k hl hk => by
        funext K
        simp only [S, T, printedFixedRatioFoldedProjectionCut,
          ite_eq_right (Nat.not_lt_of_ge hl), printedFixedRatioFoldedLineCut,
          printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, printedFixedRatioSchedule])
  have hInput : S.input ζ d = T.input ζ d := by
    rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, h]
    rfl
  have hPair : S.pair (d + 1) = T.pair (d + 1) := rfl
  change S.rawReadout D ζ d = T.rawReadout D ζ d
  rw [PrintedFixedRatioSchedule.rawReadout, PrintedFixedRatioSchedule.rawReadout, hInput, hPair]

/-- Sum the positive-shell projection and inherited carry replacements
at fixed ratios on the same mixed trees, uniformly over the datum,
the fresh and line cuts, and the depth. -/
theorem printedFixedRatioFoldedProjection_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (carry : Bool) (fresh line d : ℕ),
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          let P := (printedFixedRatioFoldedLineCut D a w z fresh line).rawReadout D ζ d
          let T := (printedFixedRatioFoldedProjectionCut D a w z carry fresh line (d + 2)).rawReadout D ζ d
          (∀ ω i, ‖T.slope ω i - P.slope ω i‖ ≤ A * η * memory (3 / 4) (d + 1) 0) ∧
            ‖T.quartic - P.quartic‖ ≤ Q * η ^ 2 * memory (3 / 4) (d + 1) 0 := by
  obtain ⟨ε, A, Q, hε, hA, hQ, H⟩ := printedFixedRatioFoldedProjectionCut_rawReadout_sub_le E
  let c := (1 - (1 / 2 : ℝ) / ((2 : ℝ) ^ (-(3 / 4 : ℝ))))⁻¹
  have hc : 0 < c := by
    have h : (1 / 2 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
      have hx : (1 / 2 : ℝ) = (2 : ℝ)^(-(1 : ℝ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_one]
        norm_num
      rw [hx]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by positivity)).mpr h))
  refine ⟨ε, 2 * A * c, 2 * Q * c, hε, by positivity, by positivity, ?_⟩
  intro D η hη hηε a w z ha hw hz carry fresh line d ζ P T
  let R (k : ℕ) := (printedFixedRatioFoldedProjectionCut E a w z carry fresh line k).rawReadout E ζ d
  have hAt (j : ℕ) (hj : j < d) :
      (∀ ω i, ‖(R (j + 2)).slope ω i - (R (j + 3)).slope ω i‖ ≤
        2 * A * η * (radius (j + 2) * memory (3 / 4) (d + 1) (j + 2))) ∧
      ‖(R (j + 2)).quartic - (R (j + 3)).quartic‖ ≤
        2 * Q * η ^ 2 * (radius (j + 2) * memory (3 / 4) (d + 1) (j + 2)) := by
    obtain ⟨hS, hQ⟩ := H η hη hηε a w z ha hw hz carry fresh line j d hj
    have hM : foldedReceivingRadius carry (j + 2) * memory (3 / 4) (d + 1) (j + 2) ≤
        radius (j + 2) * memory (3 / 4) (d + 1) (j + 2) * 2 := by
      have h := mul_le_mul_of_nonneg_right (foldedReceivingRadius_le carry (show 1 ≤ j + 2 by omega))
        (by unfold memory; positivity : 0 ≤ memory (3 / 4) (d + 1) (j + 2))
      exact h.trans_eq (by ring)
    refine ⟨fun ω i => (norm_sub_rev _ _).le.trans ((hS ω i).trans ?_),
      (norm_sub_rev _ _).le.trans (hQ.trans ?_)⟩
    · exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ A * η)).trans_eq (by ring)
    · exact (mul_le_mul_of_nonneg_left hM (by positivity : 0 ≤ Q * η ^ 2)).trans_eq (by ring)
  have hP : (P.slope, P.quartic) = ((R 2).slope, (R 2).quartic) := by
    have h := printedFixedRatioFoldedProjectionCut_rawReadout_eq D E a w z carry fresh line 2 d
    dsimp only at h
    rw [printedFixedRatioFoldedProjectionCut_two_rawReadout] at h
    exact h
  have hT : (T.slope, T.quartic) = ((R (d + 2)).slope, (R (d + 2)).quartic) :=
    printedFixedRatioFoldedProjectionCut_rawReadout_eq D E a w z carry fresh line (d + 2) d
  constructor
  · intro ω i
    have hp : P.slope = (R 2).slope := congrArg Prod.fst hP
    have ht : T.slope = (R (d + 2)).slope := congrArg Prod.fst hT
    rw [hp, ht, norm_sub_rev]
    exact (carryCut_telescope_le d (fun k => (R k).slope ω i) (2 * A * η) (by positivity)
      (fun j hj => (hAt j hj).1 ω i)).trans_eq (by dsimp only [c]; ring)
  · have hp : P.quartic = (R 2).quartic := congrArg Prod.snd hP
    have ht : T.quartic = (R (d + 2)).quartic := congrArg Prod.snd hT
    rw [hp, ht, norm_sub_rev]
    exact (carryCut_telescope_le d (fun k => (R k).quartic) (2 * Q * η ^ 2) (by positivity)
      (fun j hj => (hAt j hj).2)).trans_eq (by dsimp only [c]; ring)

end TiltedIsing.Impl.Reference.GMT17Printed
