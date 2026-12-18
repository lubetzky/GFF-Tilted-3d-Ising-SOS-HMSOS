-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumSeries
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

/-! # Discharge the unmarked scalar cutoff estimate on the production reserve -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem one_le_unrestrictedSegments (D : KernelChart) {τ : ℝ} (hτ : 0 ≤ τ)
    (tags : List (Option ℕ)) (lines : List Item5WickLink) (edges : List (Pt × Pt)) :
    1 ≤ Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) tags lines edges := by
  unfold Item5AddressFamily.allSegmentsWeight
  simp only [ite_true, ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  exact Real.one_le_exp_iff.mpr (mul_nonneg hτ (add_nonneg
    (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)))

private theorem ordinaryCutoffMass_at_zero_le {D : KernelChart} (X : Item5PrimitivePrefix D)
    (j : ℕ) (F : Item5Cutoff) {κ τ b s : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hs : 0 < s) :
    Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F (fun _ _ _ => 1)) 0 b s s ≤
      Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True))) κ b s s := by
  apply ENNReal.tsum_le_tsum
  intro i
  split_ifs
  · exact le_rfl
  · apply mul_le_mul'
    · unfold Item5OrdinaryRow.weight
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (pow_nonneg hs.le _)
      rw [zero_mul]
      exact mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _))
    · unfold Item5AddressFamily.cutoffMass
      refine Finset.sum_le_sum fun a _ => mul_le_mul_right ?_ _
      exact one_le_unrestrictedSegments D hτ _ _ _

private theorem relativeCutoffEnv_at_zero_of_weighted {D : KernelChart} {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (T : Item5RelativeOccurrenceTransport A) (F : Item5Cutoff)
    {κ τ b s : ℝ} (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hb : 0 ≤ b) (hs : 0 < s) (cap : ENNReal)
    (h : Env (item5RelativeOccurrenceRow A (T m) F
      (Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)) κ b s s) cap) :
    Env (item5RelativeOccurrenceRow A (T m) F (fun _ _ _ => 1) 0 b s s) cap := by
  refine h.of_le (fun u a => ?_) le_rfl
  unfold item5RelativeOccurrenceRow
  dsimp only
  split_ifs
  · apply mul_le_mul'
    · unfold Item5RelativeSourceSlot.weight
      dsimp only
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
      rw [zero_mul]
      exact mul_nonneg hκ ((Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _))
    · exact mul_le_mul_right (one_le_unrestrictedSegments D hτ _ _ _) _
  · exact le_rfl

/-- The common production predecessor envelopes imply a finite original
vacuum cutoff cap at every positive shell. Only the exhaustion uses the
weaker zero spatial rate. The quantitative marked estimate keeps its
spatial reserves. -/
theorem Item5PrescribedExpansion.exists_vacuumCutoffMass_positive_le_of_admissible
    {D : KernelChart} (P : Item5PrescribedExpansion D) (j J : ℕ) (hj : j + 1 ≤ J) (e : PosWord)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M B₀ δ η : ℝ}
    (hκ : 0 ≤ κ) (hκWide : 0 ≤ κWide) (hτ : 0 ≤ τ) (hb : 1 ≤ b)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 1 / 2)
    (hBranch : c₁ / cΓ * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1)
    (hU : (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ ≤ 1)
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (C : ℕ → ENNReal) (hC : ∀ o, C o < ⊤) :
    let X := P.toPrimitive
    let s := infraredScale D.shell (j + 1)
    let w := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
    (∀ F, Item5OrdinaryRow.mass (fun r => (X.addressRemainder (j + 1) r.slot).cutoffMass F w) κ b s s ≤
      ENNReal.ofReal (B₀ * δ)) →
    (∀ o, ∀ F, Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
      (D.item5PositiveAddressTransport.remainder X (j + 1) o) F w κ b s s) (C o)) →
    ∃ cap : ENNReal, cap < ⊤ ∧ ∀ F : Item5Cutoff,
      (X.addressVacuumRows (j + 1) e).cutoffMass F (fun _ _ _ => 1) ≤ cap := by
  intro X s w hOrd hSrc
  obtain ⟨hLoc, hz, _, hSource, hShell⟩ := hP.2.2.2.2.2.2 (j + 1) hj
  let ζ := 1 + (X.history (j + 1)).2
  have hz' : ‖(X.history (j + 1)).2‖ ≤ 1 / 96 := hz.trans hsmall
  have hζlo : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have hh := norm_sub_le ζ (X.history (j + 1)).2
    rw [show ζ - (X.history (j + 1)).2 = 1 from add_sub_cancel_right .., norm_one] at hh
    linarith
  have hζhi : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (X.history (j + 1)).2
    rw [norm_one] at hh
    change ‖ζ‖ ≤ _ at hh
    linarith
  have hzpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlo
  have hζ : ζ ≠ 0 := norm_pos_iff.mp hzpos
  let c₁' := ‖ζ‖ * c₁
  let cΓ' := ‖ζ‖ * cΓ
  have hdiv : cΓ' / ‖ζ‖ = cΓ := by unfold cΓ'; field_simp
  have hRatio : c₁' / cΓ' = c₁ / cΓ := mul_div_mul_left _ _ hzpos.ne'
  have hPaired : D.item5ShellControl (j + 1) (X.paired (j + 1)) 0 c₁' cΓ' M :=
    D.item5ShellControl_rescale _ (D.item5ShellControl_positive_lowerRate j le_rfl hκWide hShell) ζ hζ
  let K := ∑ o ∈ Finset.range (e.2.length + 1), C o
  have hK : K < ⊤ := ENNReal.sum_lt_top.mpr fun o _ => hC o
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hδOrd : B₀ * δ + D.item5OrdinaryBranchLocalConstant b M * δ =
      (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ := (add_mul ..).symm
  apply X.exists_vacuumCutoffMass_positive_le_of_predecessorEnvelopes j e
    (c₁ := c₁') (cΓ := cΓ') (O := B₀ * δ) hb
    (mul_nonneg hzpos.le h₁.le) (mul_pos hzpos hΓ) hM (mul_nonneg hB₀ hδ) hδ hδ₁
    (by rw [hRatio, hδOrd]; exact hBranch) (hδOrd.trans_le hU) hζ hζhi
    (by change 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1 / 2; rwa [hdiv])
    hPaired (max_le hLoc (hz.trans hzδ)) hSource K hK
  · exact fun F => (ordinaryCutoffMass_at_zero_le X (j + 1) F hκ hτ hs).trans (hOrd F)
  · intro o ho F
    exact relativeCutoffEnv_at_zero_of_weighted _ _ F hκ hτ (zero_le_one.trans hb) hs K
      ((hSrc o F).of_le (fun _ _ => le_rfl)
        (Finset.single_le_sum (f := C) (fun _ _ => zero_le) (Finset.mem_range.mpr (Nat.lt_succ_of_le ho))))

end TiltedIsing.Impl.RG.Packet3
