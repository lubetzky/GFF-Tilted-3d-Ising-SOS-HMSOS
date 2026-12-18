-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineComparisonUniform
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutComparison
import Mathlib.Tactic

/-! # Consecutive fresh-quartic and line replacements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem inherit_congr_positive (S T : PrintedFixedRatioSchedule) (ζ : ℕ → ℂ)
    (d : ℕ) (hs : S.seed = T.seed)
    (hf : ∀ l, 1 ≤ l → l ≤ d → S.fresh l = T.fresh l)
    (hg : ∀ l, 1 ≤ l → l ≤ d → S.pair l = T.pair l)
    (hp : ∀ l, 2 ≤ l → l ≤ d + 1 → S.prepare l = T.prepare l) :
    S.inherit ζ d = T.inherit ζ d := by
  induction d with
  | zero => exact hs
  | succ d ih =>
    have hR := ih (fun l hl hd => hf l hl (Nat.le_succ_of_le hd))
      (fun l hl hd => hg l hl (Nat.le_succ_of_le hd))
      (fun l hl hd => hp l hl (Nat.le_succ_of_le hd))
    let step (R : KernelRoots chartCellFermi) (B : JetKernel chartCellFermi)
        (g : JetKernelOneStepPairingData chartCellFermi)
        (P : JetKernel chartCellFermi → JetKernel chartCellFermi) : KernelRoots chartCellFermi :=
      let O := (R.insert B).contract g
      ⟨R.Ix ⊕ PrintedFastIx (Unit ⊕ R.Ix),
        Sum.elim (fun i => (R.term i).normalize (ζ (d + 2)))
          (fun i => P ((O.term (.inr i)).normalize (ζ (d + 2)))),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    change step (S.inherit ζ d) (S.fresh (d + 1)) (S.pair (d + 1)) (S.prepare (d + 2)) =
      step (T.inherit ζ d) (T.fresh (d + 1)) (T.pair (d + 1)) (T.prepare (d + 2))
    rw [hR, hf _ (by omega) le_rfl, hg _ (by omega) le_rfl, hp _ (by omega) le_rfl]

/-- The first line cut is exactly the sine schedule with the same
fresh-quartic cut, including its top seed and inherited subtraction. -/
theorem printedFixedRatioFoldedLineCut_one_rawReadout (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh d : ℕ) :
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    (printedFixedRatioFoldedLineCut D a w z fresh 1).rawReadout D ζ d =
      (printedFixedRatioFreshCut D a w z fresh).rawReadout D ζ d := by
  intro ζ
  let S := printedFixedRatioFoldedLineCut D a w z fresh 1
  let F := printedFixedRatioFreshCut D a w z fresh
  have hPair (k : ℕ) (hk : 1 ≤ k) : S.pair k = F.pair k :=
    printedFixedRatioFoldedLineCut_pair_eq_of_le D a w z fresh 1 k hk
  have hI : S.inherit ζ d = F.inherit ζ d :=
    inherit_congr_positive S F ζ d rfl (fun _ _ _ => rfl) (fun k hk _ => hPair k hk) (fun _ _ _ => rfl)
  have hU : S.input ζ d = F.input ζ d := by
    change (S.inherit ζ d).insert (F.fresh (d + 1)) = (F.inherit ζ d).insert (F.fresh (d + 1))
    rw [hI]
  change S.rawReadout D ζ d = F.rawReadout D ζ d
  rw [PrintedFixedRatioSchedule.rawReadout, PrintedFixedRatioSchedule.rawReadout,
    hU, hPair (d + 1) (by omega)]

/-- With no fresh replacement the raw output is the printed schedule. -/
theorem printedFixedRatioFreshCut_one_rawReadout (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (d : ℕ) :
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    (printedFixedRatioFreshCut D a w z 1).rawReadout D ζ d =
      (printedFixedRatioSchedule D a w z).rawReadout D ζ d := by
  intro ζ
  let S := printedFixedRatioFreshCut D a w z 1
  let F := printedFixedRatioSchedule D a w z
  have hFresh (k : ℕ) (hk : 1 ≤ k) : S.fresh k = F.fresh k := by
    simp only [S, F, printedFixedRatioFreshCut, printedFixedRatioSchedule, ite_eq_right (Nat.not_lt_of_ge hk)]
  have hI : S.inherit ζ d = F.inherit ζ d :=
    inherit_congr_positive S F ζ d rfl (fun k hk _ => hFresh k hk) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
  have hU : S.input ζ d = F.input ζ d := by
    rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hI, hFresh (d + 1) (by omega)]
  change S.rawReadout D ζ d = F.rawReadout D ζ d
  rw [PrintedFixedRatioSchedule.rawReadout, PrintedFixedRatioSchedule.rawReadout,
    hU, show S.pair (d + 1) = F.pair (d + 1) from rfl]

/-- Centering the fresh quartics and then changing the positive-shell
lines is a single path out of the printed schedule. Its scalar and raw
quartic errors are uniform over auxiliary receiver data and resizes.
Both replacement families use the same inherited preparation. -/
theorem printedFixedRatioFoldedLineFresh_rawReadout_comparison_uniform (E : InfraredShellData) :
    ∃ ε A Q : ℝ, 0 < ε ∧ 0 < A ∧ 0 < Q ∧
      ∀ (D : InfraredShellData) (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ d : ℕ,
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let P := (printedFixedRatioSchedule D a w z).rawReadout D ζ d
        let T := (printedFixedRatioFoldedLineCut D a w z (d + 2) (d + 2)).rawReadout D ζ d
        (∀ ω i, ‖T.slope ω i - P.slope ω i‖ ≤ A * η * memory (1 / 2) (d + 1) 0) ∧
          ‖T.quartic - P.quartic‖ ≤ Q * η ^ 2 * memory (1 / 2) (d + 1) 0 := by
  obtain ⟨ε₁, A₁, Q₁, hε₁, hA₁, hQ₁, H₁⟩ := printedFixedRatioFreshCarry_rawReadout_comparison_uniform E
  obtain ⟨ε₂, A₂, Q₂, hε₂, hA₂, hQ₂, H₂⟩ := printedFixedRatioFoldedLine_rawReadout_comparison_uniform E
  refine ⟨min ε₁ ε₂, A₁ + A₂, Q₁ + Q₂, lt_min hε₁ hε₂, by positivity, by positivity, ?_⟩
  intro D η hη hε a w z ha hw hz d ζ P T
  let M := (printedFixedRatioFreshCut D a w z (d + 2)).rawReadout D ζ d
  have h₁ := H₁ D η hη (hε.trans (min_le_left _ _)) a w z ha hw hz d
  have h₂ := H₂ D η hη (hε.trans (min_le_right _ _)) a w z ha hw hz (d + 2) d
  have hP : (printedFixedRatioFreshCut D a w z 1).rawReadout D ζ d = P :=
    printedFixedRatioFreshCut_one_rawReadout D a w z d
  have hM : (printedFixedRatioFoldedLineCut D a w z (d + 2) 1).rawReadout D ζ d = M :=
    printedFixedRatioFoldedLineCut_one_rawReadout D a w z (d + 2) d
  dsimp only at h₁ h₂
  rw [hP] at h₁
  rw [hM] at h₂
  have hMem : memory (3 / 4) (d + 1) 0 ≤ memory (1 / 2) (d + 1) 0 := by
    unfold memory
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    nlinarith only [Nat.cast_nonneg (α := ℝ) (d + 1 - 0)]
  constructor
  · intro ω i
    calc
      _ ≤ ‖T.slope ω i - M.slope ω i‖ + ‖M.slope ω i - P.slope ω i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ A₂ * η * memory (1 / 2) (d + 1) 0 + A₁ * η * memory (1 / 2) (d + 1) 0 :=
        add_le_add (h₂.1 ω i) ((norm_sub_rev _ _).le.trans
          ((h₁.1 ω i).trans (mul_le_mul_of_nonneg_left hMem (by positivity))))
      _ = _ := by ring
  · calc
      _ ≤ ‖T.quartic - M.quartic‖ + ‖M.quartic - P.quartic‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Q₂ * η ^ 2 * memory (1 / 2) (d + 1) 0 + Q₁ * η ^ 2 * memory (1 / 2) (d + 1) 0 :=
        add_le_add h₂.2 ((norm_sub_rev _ _).le.trans
          (h₁.2.trans (mul_le_mul_of_nonneg_left hMem (by positivity))))
      _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT17Printed
