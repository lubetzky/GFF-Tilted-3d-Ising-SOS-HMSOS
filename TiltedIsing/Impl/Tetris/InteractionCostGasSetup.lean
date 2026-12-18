-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.Activities
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Finite hard-core gas families for interaction costs

The finite support carrier and hard-core family law in
`sec:interaction-cost#gas-setup`, §6.2.2 [`sec:interaction-cost`].
This module formalizes the general finite hard-core gas clause. The identification of the
complete one-step fiber with this support gas uses the full component factorization from
`lem:polymer-factorization` and remains a separate map.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

open scoped BigOperators

/-- Nonempty connected supports contained in a finite region, as in
`sec:interaction-cost#gas-setup`, §6.2.2 [`sec:interaction-cost`]. -/
abbrev GasPolymer (Λ : Finset Square) :=
  {D : Finset Square // D ∈ Λ.powerset ∧ D.Nonempty ∧ SqStarConnected (D : Set Square)}

noncomputable instance gasPolymerFintype (Λ : Finset Square) : Fintype (GasPolymer Λ) := by
  classical
  let S : Set (Finset Square) :=
    {D | D ∈ Λ.powerset ∧ D.Nonempty ∧ SqStarConnected (D : Set Square)}
  have hS : S.Finite := Λ.powerset.finite_toSet.subset (by
    intro D hD
    exact hD.1)
  exact hS.fintype

/-- Two finite supports are compatible precisely when they are disjoint and no pair of their
squares is `*`-adjacent (§6.2.2 [`sec:interaction-cost`]). -/
def GasSupportsCompatible {Λ : Finset Square} (D E : GasPolymer Λ) : Prop :=
  D.1 ∩ E.1 = ∅ ∧
    ∀ x ∈ D.1, ∀ y ∈ E.1, ¬ SqStarAdj x y

/-- Finite compatible collections of polymers in `Λ`. -/
abbrev GasFamily (Λ : Finset Square) :=
  {F : Finset (GasPolymer Λ) //
    (F : Set (GasPolymer Λ)).Pairwise GasSupportsCompatible}

noncomputable instance gasFamilyFintype (Λ : Finset Square) : Fintype (GasFamily Λ) := by
  classical
  exact Fintype.ofFinite (GasFamily Λ)

/-- Product activity of one compatible polymer family. Activities use `ℝ≥0`, so each finite
gas partition function is finite without an extra summability premise. -/
noncomputable def finiteGasFamilyWeight {Λ : Finset Square}
    (z : GasPolymer Λ → NNReal) (F : GasFamily Λ) : ENNReal :=
  ∏ D ∈ F.1, ENNReal.ofNNReal (z D)

/-- The finite-volume partition function of the hard-core gas. -/
noncomputable def finiteGasPartition {Λ : Finset Square}
    (z : GasPolymer Λ → NNReal) : ENNReal :=
  ∑ F : GasFamily Λ, finiteGasFamilyWeight z F

/-- The hard-core gas law on compatible families, normalized by its full partition function. -/
noncomputable def finiteHardCoreGasPMF {Λ : Finset Square}
    (z : GasPolymer Λ → NNReal) : PMF (GasFamily Λ) := by
  classical
  let w : GasFamily Λ → ENNReal := finiteGasFamilyWeight z
  let Z : ENNReal := finiteGasPartition z
  refine PMF.normalize w ?_ ?_
  · rw [tsum_fintype]
    apply ne_of_gt
    let F₀ : GasFamily Λ := ⟨∅, by simp⟩
    have hterm : 0 < w F₀ := by simp [w, F₀, finiteGasFamilyWeight]
    have hle : w F₀ ≤ ∑ F : GasFamily Λ, w F :=
      Finset.single_le_sum (s := Finset.univ) (f := w)
        (fun F hF => bot_le) (Finset.mem_univ F₀)
    exact hterm.trans_le (by simpa [Z] using hle)
  · rw [tsum_fintype]
    have hweight : ∀ F : GasFamily Λ, w F ≠ ⊤ := by
      intro F
      change finiteGasFamilyWeight z F ≠ ⊤
      unfold finiteGasFamilyWeight
      apply ENNReal.prod_ne_top
      intro D hD
      exact ENNReal.coe_ne_top
    exact (ENNReal.sum_ne_top).2 (by intro F hF; exact hweight F)

/-- In the finite hard-core gas law, a compatible family has probability equal to its product
activity divided by the full partition function (§6.2.2 [`sec:interaction-cost`]). -/
theorem finiteHardCoreGas_family_probability {Λ : Finset Square}
    (z : GasPolymer Λ → NNReal) (F : GasFamily Λ) :
    finiteHardCoreGasPMF z F = finiteGasFamilyWeight z F *
      (finiteGasPartition z)⁻¹ := by
  classical
  rw [finiteHardCoreGasPMF, PMF.normalize_apply]
  simp [finiteGasFamilyWeight, finiteGasPartition, tsum_fintype]

end TiltedIsing.Impl.Tetris

end
