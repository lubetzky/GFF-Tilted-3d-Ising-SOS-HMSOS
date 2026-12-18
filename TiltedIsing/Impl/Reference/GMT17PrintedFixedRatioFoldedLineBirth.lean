-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTopHighSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import Mathlib.Tactic

/-! # Fixed-ratio line cuts on the actual folded prefixes -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Before the cut use the folded Taylor line, and from the cut
onward use the folded sine line. -/
@[expose] noncomputable def printedFixedRatioFoldedLineCut
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh cut : ℕ) : PrintedFixedRatioSchedule :=
  printedFixedRatioFoldedLineSchedule D a w z fresh (fun l => if l < cut then 1 else 0)

/-- The input to a changed line is identical address by address for
the adjacent cuts. The only change at birth is the shell's Taylor
minus sine multiplier on that input. -/
theorem printedFixedRatioFoldedLineCut_birth
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (fresh j : ℕ) :
    let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
    let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let defect := printedFoldedPairing (printedFoldedLineDefect (j + 1) (z (j + 1)))
    S.input ζ j = T.input ζ j ∧
      S.pair (j + 1) = printedFixedRatioReceivingPair D w z (j + 1) ∧
      T.pair (j + 1) = (S.pair (j + 1)).perturb defect 1 := by
  intro S T ζ defect
  have hR : S.inherit ζ j = T.inherit ζ j :=
    S.inherit_congr T ζ j rfl (fun _ _ => rfl)
      (fun l hl => by
        simp only [S, T, printedFixedRatioFoldedLineCut, printedFixedRatioFoldedLineSchedule,
          ite_eq_left (show l < j + 1 by omega), ite_eq_left (show l < j + 2 by omega)])
      (fun _ _ => rfl)
  have hS : S.pair (j + 1) = printedFixedRatioReceivingPair D w z (j + 1) := by
    simp only [S, printedFixedRatioFoldedLineCut, printedFixedRatioFoldedLineSchedule,
      printedFixedRatioFoldedLine, Nat.lt_irrefl, ite_false]
    apply pairing_ext
    funext l m
    simp only [JetKernelOneStepPairingData.perturb, zero_mul, add_zero]
  refine ⟨?_, hS, ?_⟩
  · rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hR]
    rfl
  · rw [hS]
    simp only [T, defect, printedFixedRatioFoldedLineCut, printedFixedRatioFoldedLineSchedule,
      printedFixedRatioFoldedLine, ite_eq_left (Nat.lt_succ_self (j + 1))]

/-- The adjacent line cuts share one receiving reserve at which the
ordinary mass is linear and its higher-degree part is quadratic. The
bounds use the actual recursively prepared mixed inputs. -/
theorem printedFixedRatioFoldedLineCut_inputMass (D : InfraredShellData) :
    ∃ cap c₁ cΓ : ℝ, 0 < cap ∧ 0 < c₁ ∧ 0 < cΓ ∧
      ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ b₀ : ℝ, 1 ≤ b₀ ∧ ∀ b : ℝ, b₀ ≤ b →
      ∃ C Q ε : ℝ, 0 < C ∧ 0 < Q ∧ 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ fresh cut j : ℕ,
        let S := printedFixedRatioFoldedLineCut D a w z fresh cut
        let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
        let U := S.input ζ j
        let s := infraredScale D (j + 1)
        (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal (C * η) ∧
        (∑' i, wickJoinedNormAt (chartHigherDegree (U.term i)) κ b s) ≤ ENNReal.ofReal (Q * η ^ 2) ∧
        Nonempty (JetKernelTreeShellControl (S.pair (j + 1)) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ) := by
  obtain ⟨p, c₁, cΓ, hp, h₁, hΓ, HP⟩ := printedFixedRatioFoldedLineSchedule_joinedMass D
  obtain ⟨q, hq, HQ⟩ := printedFixedRatioFoldedLineSchedule_higherDegreeMass D
  refine ⟨min p q, c₁, cΓ, lt_min hp hq, h₁, hΓ, ?_⟩
  intro κ hκ hk
  obtain ⟨bP, hbP, HP⟩ := HP κ hκ (hk.trans (min_le_left _ _))
  obtain ⟨bQ, _, HQ⟩ := HQ κ hκ (hk.trans (min_le_right _ _))
  refine ⟨max bP bQ, hbP.trans (le_max_left _ _), ?_⟩
  intro b hb
  obtain ⟨C, δ, hC, hδ, HP⟩ := HP b ((le_max_left _ _).trans hb)
  obtain ⟨Q, r, hQ, hr, HQ⟩ := HQ b ((le_max_right _ _).trans hb)
  refine ⟨C, Q, min δ r, hC, hQ, lt_min hδ hr, ?_⟩
  intro η hη hε a w z ha hw hz fresh cut j S ζ U s
  let θ (l : ℕ) : ℂ := if l < cut then 1 else 0
  have hθ (l : ℕ) : ‖θ l‖ ≤ 1 := by
    dsimp only [θ]
    split_ifs <;> simp
  obtain ⟨_, hP, hG⟩ := HP η hη (hε.trans (min_le_left _ _)) a w z ha hw hz θ hθ fresh j
  exact ⟨hP, HQ η hη (hε.trans (min_le_right _ _)) a w z ha hw hz θ hθ fresh j, hG⟩

end TiltedIsing.Impl.Reference.GMT17Printed
