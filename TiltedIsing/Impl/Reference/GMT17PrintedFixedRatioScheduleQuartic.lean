-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioScheduleEndpoint
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioPrintedQuartic
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedComparison
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedUnary
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingScaleTransport
import Mathlib.Tactic

/-! # The printed endpoint of the folded quartic estimate -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The contracted printed output has finite receiving mass, including
the all-slow branch, and tests against the same printed successor on
each rotated probe. The auxiliary datum supplies the common smallness
radius and norm parameters. -/
theorem printedFixedRatioSchedule_rawOutput_of_step_uniform (E : InfraredShellData) :
    ∃ ε κ b : ℝ, 0 < ε ∧ 0 < κ ∧ 1 ≤ b ∧
      ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
        0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ V : Action (j + 2), Functional.Step a (j + 1) (fun i => (w i, z i)) V →
          let S := printedFixedRatioSchedule D a w z
          let K := JetKernel.tsum ((S.input (fun k => 1 + (z k : ℂ)) j).contract (S.pair (j + 1))).term
          K.FiniteAt κ b (infraredScale E (j + 2)) ∧
            ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
              K.lowForm (2 * d) (preparedParentCellProbe D q) =
                printedPreparedFibreFactor (2 * (d + 1)) *
                  ∑ γ : Fin (2 * (d + 1)) → Fin 4, V d (preparedParentChargeProbe q γ) := by
  obtain ⟨r, hr, Hendpoint⟩ := printedFixedRatioSchedule_output_hasSum_of_step_uniform E
  obtain ⟨κ, b, C, r', c₁, cΓ, hκ, hb, hC, hr', _, hc₁, hcΓ, hreserve, Hmass⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl E
  let ε := min r (min r' (1 / (1 + (c₁ / cΓ) * C)))
  have hLam : 0 ≤ c₁ / cΓ := div_nonneg hc₁.le hcΓ.le
  refine ⟨ε, κ, b, lt_min hr (lt_min hr' (by positivity)), hκ, hb, ?_⟩
  intro D a w z η j hη hηε ha hw₀ hz₀ hw hz V hstep S K'
  let R (X : InfraredShellData) := (printedPreparedReceivingRoots X a w z j).insert
    (preparedParentPrintedQuarticKernel X (j + 1) (w (j + 1)))
  let g (X : InfraredShellData) := (chartTwoStartUnitCandidate X).pair (preparedParentCellFiniteHistory
    (fun i : Fin (j + 2) => (w i, z i)))
  let O := (R E).contract (g E)
  let K := JetKernel.tsum O.term
  let t := infraredScale E (j + 2)
  have ht : 0 < t := div_pos E.dStar.property (by positivity)
  obtain ⟨hJoined, _, ⟨hShell⟩, _⟩ :=
    Hmass η hη (hηε.trans ((min_le_right _ _).trans (min_le_left _ _))) a w z ha hz₀ hw hz j
  have hsmall : (c₁ / cΓ) * (C * η) ≤ 1 := by
    have H := (le_div_iff₀ (by positivity : 0 < 1 + (c₁ / cΓ) * C)).mp
      (hηε.trans ((min_le_right _ _).trans (min_le_right _ _)))
    nlinarith only [H, hη]
  obtain ⟨_, hRaw⟩ := printedPrepared_rawReceivingMass_of_joinedMass E (j + 1)
    (R E) (g E) hShell hκ.le (zero_lt_one.trans_le hb) 1 one_ne_zero (by norm_num)
    (hreserve 1 (by norm_num)) (by positivity : 0 ≤ C * η) hsmall hJoined
  simp only [inheritedUnary_normalize_one] at hRaw
  have hK : K.FiniteAt κ b t := (JetKernel.tsum_normAt_le O.term _ _ _).trans_lt hRaw
  have hI (X : InfraredShellData) :
      (printedFixedRatioSchedule X a w z).input (fun k => 1 + (z k : ℂ)) j = R X :=
    printedFixedRatioSchedule_input_eq X a w z j
  have hR : R D = R E := by
    unfold R
    rw [show printedPreparedReceivingRoots D a w z j = printedPreparedReceivingRoots E a w z j
      from printedPreparedInheritedRoots_eq D E a w z j,
      preparedParentPrintedQuarticKernel_eq_of_positive D E (Nat.succ_pos j)]
  have hO :
      (((printedFixedRatioSchedule D a w z).input (fun k => 1 + (z k : ℂ)) j).contract
        ((printedFixedRatioSchedule D a w z).pair (j + 1))) = O :=
    (congrArg (fun U => U.contract (g D)) ((hI D).trans hR)).trans
      (congrArg ((R E).contract) (show g D = g E from rfl))
  refine ⟨?_, ?_⟩
  · change (JetKernel.tsum (((printedFixedRatioSchedule D a w z).input
      (fun k => 1 + (z k : ℂ)) j).contract
        ((printedFixedRatioSchedule D a w z).pair (j + 1))).term).FiniteAt κ b t
    rw [hO]
    exact hK
  · intro d q
    exact (Hendpoint D a w z η j hη (hηε.trans (min_le_left _ _)) ha hw₀ hz₀
      (fun k _ => hw k) (fun k _ => hz k) V hstep d q).2.2

/-- The fixed-ratio printed schedule's raw quartic per site is the printed
ordered quartic divided by four. -/
theorem printedFixedRatioSchedule_quartic_of_step_uniform (E : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
        0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (V : Action (j + 2)) (ell Z : ℝ),
          Functional.Step a (j + 1) (fun i => (w i, z i)) V →
          Jets (j + 2) V ell Z →
          ((printedFixedRatioSchedule D a w z).rawReadout D (fun k => 1 + (z k : ℂ)) j).quartic / 2 =
            (ell : ℂ) / 4 := by
  obtain ⟨ε, κ, b, hε, hκ, hb, H⟩ := printedFixedRatioSchedule_rawOutput_of_step_uniform E
  refine ⟨ε, hε, ?_⟩
  intro D a w z η j hη hηε ha hw₀ hz₀ hw hz V ell Z hstep hjets
  let S := printedFixedRatioSchedule D a w z
  let K := JetKernel.tsum ((S.input (fun k => 1 + (z k : ℂ)) j).contract (S.pair (j + 1))).term
  obtain ⟨hK, hq⟩ := H D a w z η j hη hηε ha hw₀ hz₀ hw hz V hstep
  exact printedQuartic_eq_cellReadout_of_chargeForm D hstep K hκ.le (zero_lt_one.trans_le hb)
    (div_pos E.dStar.property (by positivity)) hK (hq 1) hjets

/-- The folded positive-shell comparison with the printed successor's
actual outgoing quartic, before the outgoing square divisor. -/
theorem printedFixedRatioFolded_quartic_of_step_uniform (E : InfraredShellData) :
    ∃ ε Q : ℝ, 0 < ε ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
        0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (V : Action (j + 2)) (ell Z : ℝ),
          Functional.Step a (j + 1) (fun i => (w i, z i)) V →
          Jets (j + 2) V ell Z →
          let T := (printedFixedRatioFoldedProjectionCut D 0 w z true (j + 2) (j + 2) (j + 2)).rawReadout
            D (fun k => 1 + (z k : ℂ)) j
          ‖T.quartic / 2 - (ell : ℂ) / 4‖ ≤ Q * η ^ 2 * memory (1 / 2) (j + 1) 0 := by
  obtain ⟨ε₁, hε₁, H₁⟩ := printedFixedRatioSchedule_quartic_of_step_uniform E
  obtain ⟨ε₂, _, Q, hε₂, _, hQ, H₂⟩ :=
    printedFixedRatioFolded_scalarQuartic_comparison_uniform E
  refine ⟨min ε₁ ε₂, Q, lt_min hε₁ hε₂, hQ, ?_⟩
  intro D a w z η j hη hε ha hw₀ hz₀ hw hz V ell Z hstep hjets T
  rw [← H₁ D a w z η j hη (hε.trans (min_le_left _ _)) ha hw₀ hz₀ hw hz V ell Z hstep hjets]
  exact (H₂ D η hη (hε.trans (min_le_right _ _)) a w z ha hw hz j).2

end TiltedIsing.Impl.Reference.GMT17Printed
