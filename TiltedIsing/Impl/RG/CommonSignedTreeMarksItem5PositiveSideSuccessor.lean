-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedBranchStrictOrder
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryCutoff
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedArity
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5TaggedMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthAllocationSeries
import Mathlib.Tactic

/-! # One-sided positive Wick bounds at a prescribed successor -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- The order-independent coefficient for positive self-contraction. -/
@[expose] noncomputable def item5SourceUnaryCost (cΓ b : ℝ) : ℝ :=
  4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2

theorem item5SourceUnaryCost_nonneg {cΓ b : ℝ} (hcΓ : 0 ≤ cΓ) :
    0 ≤ item5SourceUnaryCost cΓ b := by
  have hSelf := jetKernelOneStep_le_self_constant 0
  norm_num at hSelf
  have hSelf₀ : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [hSelf]
  unfold item5SourceUnaryCost
  positivity

/-- The lower allocation count on the untouched successor at source order
`m + 1`. The degree and arity reserves are already included in the count. -/
@[expose] noncomputable def item5SourceAllocationCount (lam : ℝ) (m : ℕ) : ENNReal :=
  ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
    ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r)

theorem item5SourceAllocationCount_lt_top (lam : ℝ) (m : ℕ) :
    item5SourceAllocationCount lam m < ⊤ :=
  ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (item5_covarianceBirth_allocationConstant_lt_top (m + 2))

namespace Item5PrescribedExpansion

/-- Assemble the actual untouched unary and branching envelopes at a
positive shell. The ordinary input is the cutoff mass of the prescribed
expansion. Only strict lower source orders enter the forcing bound. -/
theorem sourceWick_sideEnv_of_admissible
    {D : KernelChart} (P : Item5PrescribedExpansion D)
    {κ κWide τ b bWide ρ Cend Cz Cs c₁ cΓ M δ η q B₀ : ℝ} {J m : ℕ}
    (hP : P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J)
    (tags : Set (Option ℕ)) (hTags : P.OrdinaryEndpointBudget κWide bWide J tags q)
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hrate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide)
    (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hCs : 0 ≤ Cs)
    (hδ : 0 ≤ δ) (hq : 0 ≤ q) (hB₀ : 0 ≤ B₀)
    (hsmall : Cz * δ ^ 2 ≤ 1 / 96) (hzδ : Cz * δ ^ 2 ≤ δ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100)
    (F : Item5Cutoff) (j : ℕ) (hj : j + 1 ≤ J)
    (side : Bool → ℕ → ENNReal) {K : ENNReal} {E ET : ℝ}
    (hK : 1 ≤ K) (hKfin : K < ⊤) (hE : 0 ≤ E) (hET : 0 ≤ ET)
    (hSide : ∀ tag u, u < m → side tag u +
      (if tag = false ∧ u = 0 then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) ≤ K)
    (hFull : side false m +
      (if m = 0 then ENNReal.ofReal (inheritedSingletonConstant b Cs) else 0) ≤ ENNReal.ofReal E ∧
      side true m ≤ ENNReal.ofReal ET) :
    let X := P.toPrimitive
    let n := j + 1
    let s := infraredScale D.shell n
    let t := infraredScale D.shell (n + 1)
    let keep (tag : Bool) : List (Option ℕ) → Prop :=
      if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
    let w tag := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
    let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
    let lam := c₁ / cΓ
    let g := ENNReal.ofReal ((2 : ℝ) ^ (η * (n : ℝ)))
    let activity (tag : Bool) := if tag then ENNReal.ofReal q else 1
    U * δ ≤ 1 → lam * (U * δ) ≤ 1 →
    (∀ tag, Item5OrdinaryRow.mass
      (fun r => (X.addressRemainder n r.slot).cutoffMass F (w tag)) κ b s s ≤
        ENNReal.ofReal (B₀ * (if tag then q else δ))) →
    (∀ u ≤ m, ∀ tag, Env (item5RelativeOccurrenceRow (X.addressRemainder n)
      (D.item5PositiveAddressTransport.remainder X n u) F (w tag) κ b s s)
      (activity tag * g ^ (u + 1) * side tag u)) →
    ∀ tag, Env (item5RelativeOccurrenceRow (fun p => X.addressFieldRows n p (X.addressRemainder n))
      (X.unchangedWickTransport n m) F (w tag) κ b s t)
      (ENNReal.ofReal (item5SourceUnaryCost cΓ b) * (activity tag * g ^ (m + 1) * side tag m) +
        (if tag then ENNReal.ofReal (U * q) else 1) * g ^ (m + 1) *
          ((if tag then ENNReal.ofReal (2 * lam * (U * δ * ET + E))
            else ENNReal.ofReal (2 * lam * (U * δ) * E)) + K ^ (m + 3) * item5SourceAllocationCount lam m)) := by
  intro X n s t keep w U lam g activity hUδ hLamδ hOrd hPred tag
  let ζ : ℂ := 1 + (X.history n).2
  let G : ℝ := (2 : ℝ) ^ (η * (n : ℝ))
  have hG : 0 ≤ G := by unfold G; positivity
  have hPair : X.paired n = rescalePairing (P.oldPair n) ζ := rfl
  obtain ⟨hLoc, hz, _, hSource, hShell⟩ := hP.2.2.2.2.2.2 n hj
  have hzSmall : ‖(X.history n).2‖ ≤ 1 / 96 := hz.trans hsmall
  have hζlo : (95 / 96 : ℝ) ≤ ‖ζ‖ := by
    have hh := norm_sub_le ζ (X.history n).2
    rw [show ζ - (X.history n).2 = 1 from add_sub_cancel_right .., norm_one] at hh
    exact le_of_sub_nonneg (by linarith only [hh, hzSmall])
  have hζhi : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (X.history n).2
    rw [norm_one] at hh
    exact hh.trans (by linarith only [hzSmall])
  have hzpos : 0 < ‖ζ‖ := (by norm_num : (0 : ℝ) < 95 / 96).trans_le hζlo
  have hζ : ζ ≠ 0 := norm_pos_iff.mp hzpos
  have hreserve := jetKernelOneStep_history_self_reserve _ _ hζlo hdegree
  have hδ₁ : δ ≤ 1 :=
    (le_mul_of_one_le_left hδ (show 1 ≤ U from le_max_left ..)).trans hUδ
  have hHist : max ‖(X.history n).1‖ ‖(X.history n).2‖ ≤ δ :=
    max_le hLoc (hz.trans hzδ)
  have hLocal a (ha : keep a [some n]) :
      max ‖(X.history n).1‖ ‖(X.history n).2‖ ≤ if a then q else δ := by
    cases a
    · exact hHist
    · have htag : some n ∈ tags := by simpa [keep] using ha
      have h := hTags.2 n hj htag
      exact max_le ((le_add_of_nonneg_right (norm_nonneg _)).trans h)
        ((le_add_of_nonneg_left (norm_nonneg _)).trans h)
  have hκWide : κ ≤ κWide :=
    (le_add_of_nonneg_right hτ).trans ((le_mul_of_one_le_right (add_nonneg hκ hτ)
      (show (1 : ℝ) ≤ Real.sqrt (Real.sqrt 2) from Real.le_sqrt_of_sq_le (by simp))).trans hrate)
  have hOld : Nonempty (JetKernelTreeShellControl (P.oldPair n) κ s c₁ cΓ) := by
    cases hD : D.loc with
    | taylor =>
      obtain ⟨S⟩ : Nonempty (JetKernelTreeShellControl (P.oldPair n) κWide s c₁ cΓ) := by
        simpa only [n, KernelChart.item5ShellControl, hD] using hShell
      exact ⟨S.lowerRate hκ hκWide⟩
    | sine =>
      obtain ⟨S⟩ : Nonempty (SineBranchShellControl (P.oldPair n) κWide s c₁ cΓ M) := by
        simpa only [n, KernelChart.item5ShellControl, hD] using hShell
      have hwide' : κ ≤ κWide * Real.sqrt (Real.sqrt 2) :=
        hκWide.trans (le_mul_of_one_le_right (hκ.trans hκWide) (Real.le_sqrt_of_sq_le (by simp)))
      exact ⟨S.shell.lowerRate hκ hwide'⟩
  obtain ⟨S⟩ := hOld
  have hUnary := X.unchangedWickUnary_env_of_shellControl n m hκ (zero_lt_one.trans_le hb) F
    (w tag) S hPair hζ hreserve (hPred m le_rfl tag)
  let c₁' := ‖ζ‖ * c₁
  let cΓ' := ‖ζ‖ * cΓ
  have hRatio : c₁' / cΓ' = lam := mul_div_mul_left _ _ hzpos.ne'
  have hdiv : cΓ' / ‖ζ‖ = cΓ := (mul_div_cancel_left₀ _ hzpos.ne')
  have hreserveB : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1 := by
    rw [hdiv]
    have ht : 0 ≤ Real.sqrt cΓ / b := by positivity
    linarith only [hreserve, hdegree, ht]
  have hPaired : D.item5ShellControl n (X.paired n)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁' cΓ' M := by
    rw [hPair]
    exact D.item5ShellControl_rescale n
      (D.item5ShellControl_positive_lowerRate j (by positivity) hrate hShell) ζ hζ
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_env_of_ordinaryCutoff_strict
    X j word hw pivot F tags hκ hτ hb (mul_nonneg hzpos.le hc₁) (mul_pos hzpos hcΓ)
    hM hCs hδ hq hB₀ hE hET hK hKfin side hSide hFull hUδ
    (hRatio.symm ▸ hLamδ) hζ hζhi hreserveB hPaired hSource
    (hHist.trans hδ₁) hLocal hOrd hPred tag
  rw [show ‖ζ‖ * c₁ / (‖ζ‖ * cΓ) = lam from hRatio] at hBranch
  simp only [hw] at hBranch
  have hWick := X.unchangedWick_env_of_arity n m F τ (keep tag) hUnary hBranch
  refine hWick.of_le (fun _ _ => le_rfl) (add_le_add ?_ le_rfl)
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  have htwo : (2 : ℝ)⁻¹ ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc
    _ ≤ 1 * item5SourceUnaryCost cΓ b :=
      mul_le_mul_of_nonneg_right htwo (item5SourceUnaryCost_nonneg hcΓ.le)
    _ = _ := one_mul _

end Item5PrescribedExpansion
end TiltedIsing.Impl.RG.Packet3
