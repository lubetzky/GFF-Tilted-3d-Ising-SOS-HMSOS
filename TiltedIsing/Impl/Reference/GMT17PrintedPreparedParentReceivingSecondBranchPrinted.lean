-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingSecondBranchClasses
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedQuadraticCoefficient
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopBranchClass
import Mathlib.Tactic

/-! # The signed printed fibre at the second positive branching shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The actual second positive-shell branch has the complete signed
printed fibre when each inherited child is a branch from shell one.
The two prescribed quartics and ratios are independent. The factor
on the printed fibre is the outgoing external factorial. -/
theorem printedPreparedShellTwo_branch_hasSum_printed_of_branchingChildren (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w z : ℕ → ℝ),
      w 0 = bareCoordinate a → z 0 = 0 → |a| < r → |w 1| < r →
      |z 1| ≤ 1 / 96 → |z 2| ≤ 1 / 96 →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 1),
      (∀ i (τ : ShellTree 0), trees i ≠ .inr (.inl τ)) →
      ∀ (d : ℕ) (q : Probe 3 (2 * (d + 1))),
      let R := printedPreparedReceivingRoots D a w z 1
      let s : ShellHistory 2 := fun i => (w i.val, z i.val)
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let U := R.insert (preparedParentPrintedQuarticKernel D 2 (w 2))
      let O := U.contract g
      ∀ (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ}
        (_S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
        (_hreserve : (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
        (x : ℝ) (_hx : 0 ≤ x) (_hsmall : (c₁ / cΓ) * x ≤ 1),
        (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal x →
        HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellTwoTree D a w z) v =
            .inr (.inr ⟨k, trees⟩)} =>
          (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
          (printedPreparedFibreFactor (2 * (d + 1)) *
            preparedParentSampledForestFibre D a 1 s d q (.inr (.inr ⟨k, trees⟩))) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellTwo_branch_hasSum_of_branchingChildren D
  refine ⟨r, hr, ?_⟩
  intro a w z hw₀ hz₀ ha hw hz₁ hz₂ k trees htrees d q R s g U O Q c₁ cΓ S hreserve x hx hsmall hMass
  have hbound (i : Fin 3) : ‖((s i).2 : ℂ)‖ ≤ 1 / 96 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    fin_cases i
    · simp [s, hz₀]
    · exact hz₁
    · exact hz₂
  have hZ (i : Fin 3) : 1 + (s i).2 ≠ 0 := by
    have hi := hbound i
    rw [Complex.norm_real, Real.norm_eq_abs] at hi
    intro he
    rw [show (s i).2 = -1 by linarith only [he]] at hi
    norm_num at hi
  have hD (i : Fin 3) : dressingDefined i.val (s i).2 := by
    intro p _ he
    have hi := chartDressing_norm_lower ((hbound i).trans (by norm_num)) i.val p
    have hc : 1 + ((s i).2 : ℂ) * (cutoffLift i.val p : ℂ) = 0 := by exact_mod_cast he
    rw [hc, norm_zero] at hi
    norm_num at hi
  have hz : ‖((s (Fin.last 2)).2 : ℂ)‖ < 1 :=
    (hbound _).trans_lt (by norm_num)
  have hpast : s ∘ Fin.castSucc = ![(bareCoordinate a, 0), (w 1, z 1)] := by
    funext i
    fin_cases i <;> simp [s, hw₀, hz₀]
  have hFull (i : Fin (k + 2)) : PrintedPreparedSampledChildFullCoefficient D a 1
      (s ∘ Fin.castSucc) (w 2) (z 2) (trees i) := by
    have hpZ (i : Fin 2) : 1 + ((s ∘ Fin.castSucc) i).2 ≠ 0 := hZ i.castSucc
    have hpD (i : Fin 2) : dressingDefined i.val ((s ∘ Fin.castSucc) i).2 := hD i.castSucc
    rw [hpast] at hpZ hpD ⊢
    exact printedPreparedSampledShellOneChild_fullCoefficient D a (w 1) (z 1) (w 2) (z 2)
      ((hbound 1).trans_lt (by norm_num)) hpZ hpD (trees i)
  let Q₀ : JetKernelTreeNormParameters := {Q with κ := 0}
  let S₀ : JetKernelTreeShellControl g Q₀.κ Q₀.s c₁ cΓ := receivingShellControl_zeroWeight S
  have h := H a w z hw₀ hz₀ ha hw hz₁ hz₂ trees htrees d q Q S hreserve x hx hsmall hMass
  have he := printedPrepared_branchColorSum_eq_printed_of_coefficients D a s hZ hD hz trees q
    Q₀ S₀ rfl hFull
  exact he ▸ h

/-- The actual signed second-shell branching fibre on one guarded
prefix. The chart-root mass and covariance control are supplied by the
existing receiving induction. -/
theorem printedPreparedShellTwo_branch_hasSum_printed_of_guardedPrefix (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ) (w z : ℕ → ℝ),
      w 0 = bareCoordinate a → z 0 = 0 → |a| < r →
      (∀ l ≤ 2, |w l| < r ∧ |z l| ≤ 1 / 96) →
      ∀ {k : ℕ} (trees : Fin (k + 2) → Unit ⊕ ShellTree 1),
      (∀ i (τ : ShellTree 0), trees i ≠ .inr (.inl τ)) →
      ∀ (d : ℕ) (q : Probe 3 (2 * (d + 1))),
      let R := printedPreparedReceivingRoots D a w z 1
      let s : ShellHistory 2 := fun i => (w i.val, z i.val)
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let U := R.insert (preparedParentPrintedQuarticKernel D 2 (w 2))
      let O := U.contract g
      HasSum (fun v : {v : O.Ix // printedPreparedOutputTree (printedPreparedShellTwoTree D a w z) v =
          .inr (.inr ⟨k, trees⟩)} =>
        (O.term v.val).lowForm (2 * d) (preparedParentCellProbe D q))
        (printedPreparedFibreFactor (2 * (d + 1)) *
          preparedParentSampledForestFibre D a 1 s d q (.inr (.inr ⟨k, trees⟩))) := by
  obtain ⟨rF, hrF, HF⟩ := printedPreparedShellTwo_branch_hasSum_printed_of_branchingChildren D
  obtain ⟨κ, b, C, ε, c₁, cΓ, hκ, hb, hC, hε, _, hc₁, hcΓ, hreserve, HM⟩ :=
    printedPreparedReceivingRoots_joinedMass_withShellControl D
  let J := (c₁ / cΓ) * C
  have hJ : 0 < J := mul_pos (div_pos hc₁ hcΓ) hC
  let r := min rF (min ε (1 / (1 + J)))
  have hr : 0 < r := lt_min hrF (lt_min hε (by positivity))
  refine ⟨r, hr, ?_⟩
  intro a w z hw₀ hz₀ ha hp k trees htrees d q R s g U O
  let W (l : ℕ) := if l ≤ 2 then w l else 0
  let Z (l : ℕ) := if l ≤ 2 then z l else 0
  have hw (l : ℕ) : |W l| ≤ r := by
    by_cases hl : l ≤ 2
    · simpa only [W, ite_eq_left hl] using (hp l hl).1.le
    · simpa only [W, ite_eq_right hl, abs_zero] using hr.le
  have hz (l : ℕ) : |Z l| ≤ 1 / 96 := by
    by_cases hl : l ≤ 2
    · simpa only [Z, ite_eq_left hl] using (hp l hl).2
    · simp only [Z, ite_eq_right hl, abs_zero]
      norm_num
  have hzero : Z 0 = 0 := by simpa [Z] using hz₀
  have hs : (fun i : Fin 3 => (W i.val, Z i.val)) = s := by
    funext i
    have hi : i.val ≤ 2 := by omega
    simp only [W, Z, s, ite_eq_left hi]
  have hR : printedPreparedReceivingRoots D a W Z 1 = R :=
    printedPreparedReceivingRoots_congr_prefix D a 1
      (fun _ h => ite_eq_left (by omega)) (fun _ h => ite_eq_left h)
  have hW : W 2 = w 2 := ite_eq_left le_rfl
  have H := HM r hr.le ((min_le_right _ _).trans (min_le_left _ _)) a W Z ha.le hzero hw hz 1
  let scale := infraredScale D 2
  have hscale : 0 < scale := div_pos D.dStar.property (by positivity)
  let Q : JetKernelTreeNormParameters := ⟨0, b, scale, zero_lt_one.trans_le hb, hscale⟩
  obtain ⟨S⟩ := H.2.2
  have hS : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ := by
    change JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
      (preparedParentCellFiniteHistory (fun i : Fin 3 => (W i, Z i)))) 0 scale c₁ cΓ at S
    rw [hs] at S
    exact S
  have hm := H.2.1
  change (∑' v, (((printedPreparedReceivingRoots D a W Z 1).insert
    (preparedParentPrintedQuarticKernel D 2 (W 2))).term v).normAt κ b scale) ≤
      ENNReal.ofReal (C * r) at hm
  rw [hR, hW] at hm
  have hMass : (∑' v, (U.term v).normAt Q.κ Q.ρ Q.s) ≤ ENNReal.ofReal (C * r) :=
    (ENNReal.tsum_le_tsum fun v =>
      (U.term v).normAt_le_of_spatialWeight_le hscale.le hκ.le).trans hm
  have hsmall : (c₁ / cΓ) * (C * r) ≤ 1 := by
    have h := (le_div_iff₀ (by positivity : 0 < 1 + J)).mp
      ((min_le_right rF (min ε (1 / (1 + J)))).trans (min_le_right _ _))
    rw [← mul_assoc]
    change J * r ≤ 1
    nlinarith only [h, hr.le]
  exact HF a w z hw₀ hz₀ (ha.trans_le (min_le_left _ _))
    ((hp 1 (by decide)).1.trans_le (min_le_left _ _)) (hp 1 (by decide)).2 (hp 2 le_rfl).2
    trees htrees d q Q hS hreserve (C * r) (mul_nonneg hC.le hr.le) hsmall hMass

end TiltedIsing.Impl.Reference.GMT17Printed
