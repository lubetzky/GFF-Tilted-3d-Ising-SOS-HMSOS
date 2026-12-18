-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticFibre
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchPreparedQuartic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePreparedUnary

/-! # The signed prepared shell-one seed on all common packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The receiving seed matches the signed printed placement fibre of
every shell-zero tree on one bare interval, in every positive even degree.
The finite normalization uses the ordered factorial in that degree. -/
theorem printedPreparedShellOneSeed_hasSum_fibre (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (d : ℕ) (q : Probe 1 (2 * (d + 1))) (τ : ShellTree 0),
        let S := printedPreparedShellOneSeed D a z
        let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
        HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
          (S.term i.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) * ∑ γ : Fin (2 * (d + 1)) → Fin 4,
            ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
              (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) d γ)) := by
  obtain ⟨ru, hru, hu⟩ := printedPreparedShellOneBareFibre_hasSum D
  obtain ⟨r₂, hr₂, h₂⟩ := printedPreparedShellOneBareBranchFibre_hasSum_quadratic D
  obtain ⟨r₄, hr₄, h₄⟩ := printedPreparedShellOneBareBranchFibre_hasSum_quartic D
  obtain ⟨rh, hrh, hh⟩ := printedPreparedShellOneBareBranchFibre_hasSum_high D
  refine ⟨min ru (min r₂ (min r₄ rh)), lt_min hru (lt_min hr₂ (lt_min hr₄ hrh)), ?_⟩
  intro a z ha hz d q τ
  rcases τ with ⟨_ | k, children⟩
  · have hc : children = fun _ => children 0 := funext fun i => congrArg children (Fin.eq_zero i)
    have ht : (⟨0, children⟩ : ShellTree 0) = ⟨0, fun _ => children 0⟩ :=
      congrArg (fun cs : Fin 1 → BareEndpoint => (⟨0, cs⟩ : ShellTree 0)) hc
    rw [ht]
    exact hu a z (ha.trans_le (min_le_left _ _)) hz (children 0) d q
  · have ha' : |a| < min r₂ (min r₄ rh) := ha.trans_le (min_le_right _ _)
    have ha'' : |a| < min r₄ rh := ha'.trans_le (min_le_right _ _)
    rcases d with _ | _ | d
    · exact h₂ a z (ha'.trans_le (min_le_left _ _)) hz k children q
    · exact h₄ a z (ha''.trans_le (min_le_left _ _)) hz k children q
    · exact hh a (ha''.trans_le (min_le_right _ _)) z k children (d + 2) (by omega) q

end TiltedIsing.Impl.Reference.GMT17Printed
