-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentShellOneSeed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import Mathlib.Tactic

/-! # Depth-uniform receiving mass from the prepared shell-one seed -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The addressed recursion starts with the prepared bare shell-one
family, uses the same printed subtraction at every subsequent receiver,
and adds each prescribed fresh quartic separately. -/
@[expose] noncomputable def printedPreparedReceivingRoots
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) :
    ℕ → KernelRoots chartCellFermi :=
  printedPreparedInheritedRoots D w z (printedPreparedShellOneSeed D a (z 1))
    (printedPreparedReceivingRepresentative D)

/-- The inherited roots prepared at shell `j+1` use quartics through
shell `j` and ratios through the receiving shell. -/
theorem printedPreparedReceivingRoots_congr_prefix (D : InfraredShellData) (a : ℝ)
    (j : ℕ) {w w' z z' : ℕ → ℝ}
    (hw : ∀ k ≤ j, w k = w' k) (hz : ∀ k ≤ j + 1, z k = z' k) :
    printedPreparedReceivingRoots D a w z j = printedPreparedReceivingRoots D a w' z' j := by
  induction j with
  | zero =>
    simp only [printedPreparedReceivingRoots, printedPreparedInheritedRoots, hz 1 (by omega)]
  | succ j ih =>
    have hR := ih (fun k hk => hw k (by omega)) (fun k hk => hz k (by omega))
    have hHist : (fun i : Fin (j + 1 + 1) => (w i.val, z i.val)) =
        fun i => (w' i.val, z' i.val) := by
      funext i
      exact Prod.ext (hw i (by omega)) (hz i (by omega))
    let next (P : KernelRoots chartCellFermi) (v r : ℝ) (s : ShellHistory (j + 1)) :
        KernelRoots chartCellFermi :=
      let U := P.insert (preparedParentPrintedQuarticKernel D (j + 1) v)
      let O := U.contract ((chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s))
      let ζ : ℂ := 1 + (r : ℂ)
      ⟨P.Ix ⊕ PrintedFastIx U.Ix,
        Sum.elim (fun i => (P.term i).normalize ζ)
          (fun i => printedPreparedReceivingRepresentative D (j + 2) ((O.term (.inr i)).normalize ζ)),
        Sum.elim P.initialR (fun i => O.initialR (.inr i))⟩
    change next (printedPreparedReceivingRoots D a w z j) (w (j + 1)) (z (j + 2))
      (fun i => (w i, z i)) =
      next (printedPreparedReceivingRoots D a w' z' j) (w' (j + 1)) (z' (j + 2))
        (fun i => (w' i, z' i))
    rw [hR, hw (j + 1) le_rfl, hz (j + 2) le_rfl, hHist]

/-- The joined receiving bound for the constructed kernel family on
the common occurrence index. The weights and the smallness threshold
are chosen before the histories and the depth. The ratios need only
lie in the guarded disc, independently of the quartic activity. The
positive spatial rate controls the raw addresses before subtraction. -/
theorem printedPreparedReceivingRoots_joinedMass_withPositiveShellControl (D : InfraredShellData) :
    ∃ κ b C ε c₁ cΓ : ℝ, 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
      0 < c₁ ∧ 0 < cΓ ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1) ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η → z 0 = 0 →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ j : ℕ,
        let l := j + 1
        let R := printedPreparedReceivingRoots D a w z j
        let P := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        Nonempty (JetKernelTreeShellControl
          ((chartTwoStartUnitCandidate D).pair
            (preparedParentCellFiniteHistory (fun i : Fin (j + 1 + 1) => (w i, z i))))
          (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D l) c₁ cΓ) ∧
        Nonempty (JetKernelTreeShellControl
          ((chartTwoStartUnitCandidate D).pair
            (preparedParentCellFiniteHistory (fun i : Fin (j + 1 + 1) => (w i, z i))))
          0 (infraredScale D l) c₁ cΓ) := by
  obtain ⟨cap₁, hcap₁, hreceiving⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨cap₂, bMin, hcap₂, _, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨Cf, cap₃, hCf, hcap₃, hfresh⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, cap₄, hc₁, hcΓ, hcap₄, hShell⟩ := printedPreparedPositiveShellControl D
  let κ := min cap₁ (min cap₂ (min cap₃ cap₄))
  have hκ : 0 < κ := lt_min hcap₁ (lt_min hcap₂ (lt_min hcap₃ hcap₄))
  have hκ₁ : κ ≤ cap₁ := min_le_left _ _
  have hκ₂ : κ ≤ cap₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₃₄ : κ ≤ min cap₃ cap₄ := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨T, hT, hreceive⟩ := hreceiving κ hκ hκ₁
  obtain ⟨b, hb, hbMin, hmass⟩ := preparedReceivingMass_of_bounds D
    (κ := κ) (bMin := max bMin (16 * Real.sqrt cΓ)) hκ hT hCf.le hc₁ hcΓ
  have hbudget : 4 * (Real.sqrt cΓ / b) ≤ 1 / 4 := by
    have h := (le_max_right bMin (16 * Real.sqrt cΓ)).trans hbMin
    rw [← mul_div_assoc, div_le_iff₀ (zero_lt_one.trans_le hb)]
    linarith only [h]
  have hreserve (ζ : ℂ) (hz : ‖ζ - 1‖ ≤ 1 / 96) :
      1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have h := jetSharp_normalization_reserve ζ hz
    rw [Real.rpow_neg (by positivity)] at h
    rw [one_div, Real.sqrt_eq_rpow]
    linarith only [h, hbudget]
  obtain ⟨A, r, hA, hr, hseed⟩ := hseed κ b hκ hκ₂ ((le_max_left _ _).trans hbMin)
  obtain ⟨C, ε, hC, hε, hε₉₆, hmass⟩ := hmass A hA.le
  refine ⟨κ, b, C, min ε (r / 2), c₁, cΓ, hκ, hb, hC, lt_min hε (half_pos hr),
    (min_le_left _ _).trans hε₉₆, hc₁, hcΓ, hreserve, ?_⟩
  intro η hη hηε a w z ha _ hw hz j
  have hηε' : η ≤ ε := hηε.trans (min_le_left _ _)
  have ha' : |a| < r := (ha.trans (hηε.trans (min_le_right _ _))).trans_lt (half_lt_self hr)
  obtain ⟨_, hseedI, hseedMass⟩ := hseed a (z 1) ha' (hz 1)
  have hseedMass' := hseedMass.trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ha hA.le))
  have hFresh := printedFresh_joinedMass D hCf.le (zero_lt_one.trans_le hb) hη
    (fun l hl => hfresh D l hl κ b (hκ₃₄.trans (min_le_left _ _)) (w l)) hw
  have H := hmass η hη hηε' w z hz (printedPreparedShellOneSeed D a (z 1))
    (printedPreparedQuadraticCorrection D) hseedMass' hseedI
    (printedPreparedQuadraticCorrection_irrelevant D)
    (fun j K hN => (hreceive b hb j K hN).2.1) hFresh
    (hShell κ hκ.le (hκ₃₄.trans (min_le_right _ _)) w z hz) j
  obtain ⟨S₀⟩ := hShell 0 le_rfl hcap₄.le w z hz j
  rw [zero_mul] at S₀
  exact ⟨H.1, H.2, hShell κ hκ.le (hκ₃₄.trans (min_le_right _ _)) w z hz j, ⟨S₀⟩⟩

/-- The joined receiving bound for the constructed kernel family on
the common occurrence index. The weights and the smallness threshold
are chosen before the histories and the depth. The ratios need only
lie in the guarded disc, independently of the quartic activity. -/
theorem printedPreparedReceivingRoots_joinedMass_withShellControl (D : InfraredShellData) :
    ∃ κ b C ε c₁ cΓ : ℝ, 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
      0 < c₁ ∧ 0 < cΓ ∧
      (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1 ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η → z 0 = 0 →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ j : ℕ,
        let l := j + 1
        let R := printedPreparedReceivingRoots D a w z j
        let P := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        Nonempty (JetKernelTreeShellControl
          ((chartTwoStartUnitCandidate D).pair
            (preparedParentCellFiniteHistory (fun i : Fin (j + 1 + 1) => (w i, z i))))
          0 (infraredScale D l) c₁ cΓ) := by
  obtain ⟨κ, b, C, ε, c₁, cΓ, hκ, hb, hC, hε, hε₉₆, hc₁, hcΓ, hreserve, HM⟩ :=
    printedPreparedReceivingRoots_joinedMass_withPositiveShellControl D
  have hreserve₀ := hreserve 1 (by norm_num)
  rw [norm_one, mul_one, one_div, Real.sqrt_eq_rpow,
    ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))] at hreserve₀
  refine ⟨κ, b, C, ε, c₁, cΓ, hκ, hb, hC, hε, hε₉₆, hc₁, hcΓ, hreserve₀, ?_⟩
  intro η hη hηε a w z ha hzero hw hz j
  have H := HM η hη hηε a w z ha hzero hw hz j
  exact ⟨H.1, H.2.1, H.2.2.2⟩

/-- The joined receiving bound for the constructed kernel family on
the common occurrence index. The weights and the smallness threshold
are chosen before the histories and the depth. The ratios need only
lie in the guarded disc, independently of the quartic activity. -/
theorem printedPreparedReceivingRoots_joinedMass_of_ratioGuard (D : InfraredShellData) :
    ∃ κ b C ε : ℝ, 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η → z 0 = 0 →
        (∀ l, |w l| ≤ η) → (∀ l, |z l| ≤ 1 / 96) →
      ∀ j : ℕ,
        let l := j + 1
        let R := printedPreparedReceivingRoots D a w z j
        let P := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) := by
  obtain ⟨κ, b, C, ε, _, _, hκ, hb, hC, hε, hε', _, _, _, H⟩ :=
    printedPreparedReceivingRoots_joinedMass_withShellControl D
  refine ⟨κ, b, C, ε, hκ, hb, hC, hε, hε', ?_⟩
  intro η hη hηε a w z ha hz hw hguard j
  have h := H η hη hηε a w z ha hz hw hguard j
  exact ⟨h.1, h.2.1⟩

/-- The common small-activity form of the receiving bound. -/
theorem printedPreparedReceivingRoots_joinedMass (D : InfraredShellData) :
    ∃ κ b C ε : ℝ, 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η → z 0 = 0 →
        (∀ l, |w l| ≤ η ∧ |z l| ≤ η) →
      ∀ j : ℕ,
        let l := j + 1
        let R := printedPreparedReceivingRoots D a w z j
        let P := R.insert (preparedParentPrintedQuarticKernel D l (w l))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D l)) ≤
          ENNReal.ofReal (C * η) := by
  obtain ⟨κ, b, C, ε, hκ, hb, hC, hε, hε', h⟩ :=
    printedPreparedReceivingRoots_joinedMass_of_ratioGuard D
  refine ⟨κ, b, C, ε, hκ, hb, hC, hε, hε', ?_⟩
  intro η hη hηε a w z ha hz hprefix
  exact h η hη hηε a w z ha hz (fun l => (hprefix l).1)
    (fun l => (hprefix l).2.trans (hηε.trans hε'))

/-- At the next contraction, the receiving mass is controlled by its
guarded finite prefix. The outgoing ratio is computed afterwards. -/
theorem printedPreparedReceivingRoots_prefixJoinedMass (D : InfraredShellData) :
    ∃ κ b C ε : ℝ, 0 < κ ∧ 1 ≤ b ∧ 0 < C ∧ 0 < ε ∧ ε ≤ 1 / 96 ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ) (j : ℕ), |a| ≤ η → z 0 = 0 →
        (∀ l ≤ j + 1, |w l| ≤ η) → (∀ l ≤ j + 1, |z l| ≤ 1 / 96) →
        let R := printedPreparedReceivingRoots D a w z j
        let P := R.insert (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
        (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D (j + 1))) ≤
          ENNReal.ofReal (C * η) ∧
        (∑' i, (P.term i).normAt κ b (infraredScale D (j + 1))) ≤
          ENNReal.ofReal (C * η) := by
  obtain ⟨κ, b, C, ε, hκ, hb, hC, hε, hε', h⟩ :=
    printedPreparedReceivingRoots_joinedMass_of_ratioGuard D
  refine ⟨κ, b, C, ε, hκ, hb, hC, hε, hε', ?_⟩
  intro η hη hηε a w z j ha hz hw hzg
  let w' k := if k ≤ j + 1 then w k else 0
  let z' k := if k ≤ j + 1 then z k else 0
  have hw' l : |w' l| ≤ η := by
    by_cases hl : l ≤ j + 1
    · simpa only [w', ite_eq_left hl] using hw l hl
    · simpa only [w', ite_eq_right hl, abs_zero] using hη
  have hz' l : |z' l| ≤ 1 / 96 := by
    by_cases hl : l ≤ j + 1
    · simpa only [z', ite_eq_left hl] using hzg l hl
    · simp only [z', ite_eq_right hl, abs_zero]
      norm_num
  have hzero : z' 0 = 0 := by simpa only [z', ite_eq_left (Nat.zero_le _)] using hz
  have hR := printedPreparedReceivingRoots_congr_prefix D a j (w := w) (w' := w') (z := z) (z' := z')
    (fun k hk => by simp only [w', ite_eq_left (hk.trans (Nat.le_succ _))])
    (fun k hk => by simp only [z', ite_eq_left hk])
  let massBound (P : KernelRoots chartCellFermi) : Prop :=
    (∑' i, wickJoinedNormAt (P.term i) κ b (infraredScale D (j + 1))) ≤ ENNReal.ofReal (C * η) ∧
    (∑' i, (P.term i).normAt κ b (infraredScale D (j + 1))) ≤ ENNReal.ofReal (C * η)
  let input (R : KernelRoots chartCellFermi) (v : ℝ) :=
    R.insert (preparedParentPrintedQuarticKernel D (j + 1) v)
  have hp : massBound (input (printedPreparedReceivingRoots D a w' z' j) (w' (j + 1))) :=
    h η hη hηε a w' z' ha hzero hw' hz' j
  have hlast : w' (j + 1) = w (j + 1) := if_pos le_rfl
  change massBound (input (printedPreparedReceivingRoots D a w z j) (w (j + 1)))
  rwa [← hR, hlast] at hp

end TiltedIsing.Impl.Reference.GMT17Printed
