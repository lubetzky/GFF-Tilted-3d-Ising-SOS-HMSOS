-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedWick

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstTrim
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryMixedSeed
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstUnary
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFirstBranch
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryEndpointSupport
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible

import TiltedIsing.Impl.RG.RouteBUniformItem5Trim
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import Mathlib.Tactic

/-! # One-sided ordinary masses at a prescribed degree weight -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The unmarked ordinary cutoff mass and activity threshold are uniform
over physical Taylor charts at each prescribed degree weight. -/
theorem physical_ordinaryMixedRemainder_at_weights_of_admissible
    {c₁ cΓ Cz : ℝ} (hc₁ : 0 < c₁) (hΓ : 0 < cΓ) (hCz : 0 ≤ Cz)
    (M : ℝ) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∃ CTrim : ℝ, 0 < CTrim ∧
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      CTrim * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2) ≤
        (1 - (2 : ℝ) ^ (-(15 / 16 : ℝ))) / 8 →
      ∃ B ε : ℝ, 1 ≤ B ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ {X Y : Item5PrescribedExpansion D} {κWide bWide τ ρ Cend Cs δ η q : ℝ} {J : ℕ},
        X.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        Y.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        ∀ tags : Set (Option ℕ),
          X.OrdinaryEndpointBudget κWide bWide J tags q →
          Y.OrdinaryEndpointBudget κWide bWide J tags q →
          0 ≤ τ → κ + 12 * τ ≤ κWide →
          (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
          0 ≤ δ → δ ≤ ε → 0 ≤ q → ∀ (cursor : ℕ) (F : Item5Cutoff),
            let Z := X.toPrimitive.replaceBefore Y.toPrimitive cursor
            let keep (tag : Bool) : List (Option ℕ) → Prop :=
              if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
            let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
            let activity (tag : Bool) := if tag then q else δ
            ∀ n ≤ J + 1, ∀ tag : Bool,
              let s := infraredScale D.shell n
              Item5OrdinaryRow.mass (fun r => (Z.addressRemainder n r.slot).cutoffMass F (w tag))
                κ b s s ≤ ENNReal.ofReal (B * activity tag) := by
  obtain ⟨cap, hcap, htrim⟩ := Item5OrdinaryTrimAddress.physical_summedProbeMass_bound
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨CTrim, hCTrim, htrim⟩ := htrim κ hκ hk
  refine ⟨CTrim, hCTrim, fun b hb hdegree hUnary => ?_⟩
  let CLocal : ℝ := 1
  let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
  let lam := c₁ / cΓ
  have hlam := div_pos hc₁ hΓ
  have hU : 0 ≤ U := by
    have hSelf := jetKernelOneStep_le_self_constant 0
    norm_num at hSelf
    have hSelf₀ : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [hSelf]
    unfold U
    positivity
  let WFirst := U + 2 * lam
  have hWF : 0 ≤ WFirst := add_nonneg hU (mul_nonneg zero_le_two hlam.le)
  let BFirst := CTrim * (2 + WFirst)
  let g := 1 - (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hg : 0 < g := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  let C := 6 * b ^ 2 + 5 * b ^ 4
  have hC : 0 ≤ C := by unfold C; positivity
  let B := max 1 (max (BFirst) (max C (4 * CLocal / g)))
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ := zero_lt_one.trans_le hB
  have hBC : C ≤ B := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hBFirst : BFirst ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hLocal : CLocal ≤ g * B / 4 := by
    have h : 4 * CLocal / g ≤ B := (le_max_right ..).trans
      ((le_max_right ..).trans (le_max_right ..))
    have hp := (div_le_iff₀ hg).mp h
    linarith only [hp]
  let ε₁ := min 1 (min (1 / (lam * (B + C))) (g / (32 * CTrim * lam * B)))
  have hε₁ : 0 < ε₁ := by unfold ε₁; positivity
  have hεone : ε₁ ≤ 1 := min_le_left _ _
  have hreserve δ (hδ : 0 ≤ δ) (hδε : δ ≤ ε₁) :
      lam * ((B + C) * δ) ≤ 1 ∧ CLocal +
        CTrim * (U * (B + C) + 2 * lam * (B + C) ^ 2 * δ) ≤ g * B := by
    have hSmall : δ ≤ 1 / (lam * (B + C)) :=
      hδε.trans ((min_le_right ..).trans (min_le_left ..))
    constructor
    · have h := (le_div_iff₀ (by positivity : 0 < lam * (B + C))).mp hSmall
      simpa only [mul_left_comm δ, mul_comm δ] using h
    · have hSum : B + C ≤ 2 * B := by linarith only [hBC]
      have hu : CTrim * (U * (B + C)) ≤ g * B / 4 := calc
        _ = (CTrim * U) * (B + C) := by ring
        _ ≤ (g / 8) * (2 * B) :=
          mul_le_mul hUnary hSum (by positivity) (by positivity)
        _ = _ := by ring
      have hε : δ ≤ g / (32 * CTrim * lam * B) :=
        hδε.trans ((min_le_right ..).trans (min_le_right ..))
      have hd := (le_div_iff₀ (by positivity : 0 < 32 * CTrim * lam * B)).mp hε
      have hs : (B + C) ^ 2 ≤ (2 * B) ^ 2 := pow_le_pow_left₀ (by positivity) hSum 2
      have hbr : CTrim * (2 * lam * (B + C) ^ 2 * δ) ≤ g * B / 4 := calc
        _ ≤ CTrim * (2 * lam * (2 * B) ^ 2 * δ) := by gcongr
        _ = (δ * (32 * CTrim * lam * B)) * (B / 4) := by ring
        _ ≤ g * (B / 4) := mul_le_mul_of_nonneg_right hd (by positivity)
        _ = _ := by ring
      rw [mul_add]
      linarith only [hLocal, hu, hbr, mul_nonneg hg.le hB₀.le]
  let ε := min ε₁ (1 / (96 * (Cz + 1)))
  have hε : 0 < ε := by unfold ε; positivity
  have hεle : ε ≤ ε₁ := min_le_left _ _
  refine ⟨B, ε, hB, hε, hεle.trans hεone, ?_⟩
  intro A D X Y κWide bWide τ ρ Cend Cs δ η q J hX hY tags hTX hTY hτ hspace hrate hbb
    hδ hδε hq cursor F Z keep w activity
  have hValid (j : ℕ) : D.sampler.Valid D.shell (j + 1) :=
    jetF54SamplingKernel_valid (physicalNativeShellChart A) (j + 1)
  have hTrimAt := htrim A b hb
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hδ₁ : δ ≤ 1 := hδε.trans (hεle.trans hεone)
  have hcz : Cz * δ ≤ 1 / 96 := by
    have h := (le_div_iff₀ (by positivity : 0 < 96 * (Cz + 1))).mp (hδε.trans (min_le_right ..))
    nlinarith only [h, hδ]
  have hsmall : Cz * δ ^ 2 ≤ 1 / 96 := calc
    _ = (Cz * δ) * δ := by ring
    _ ≤ (1 / 96) * 1 := mul_le_mul hcz hδ₁ hδ (by norm_num)
    _ = _ := mul_one _
  have hzδ : Cz * δ ^ 2 ≤ δ := calc
    _ = (Cz * δ) * δ := by ring
    _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (hcz.trans (by norm_num)) hδ
    _ = _ := one_mul _
  let P := X.replaceBefore Y cursor
  have he : P.toPrimitive = Z := X.toPrimitive_replaceBefore Y cursor
  have hP := admissible_replaceBefore hX hY cursor
  have hz₀ : (Z.history 0).2 = 0 := he ▸ hP.1
  have hactivity (tag : Bool) : 0 ≤ activity tag := by cases tag <;> assumption
  have hseed (tag : Bool) :=
    ordinaryMixedSeed_le_of_admissible hX hY tags hTX hTY hb₀ hbb hτ hspace cursor F tag
  have hFirst (hδbranch : lam * δ ≤ 1) (tag : Bool) :
      (∑' r, Z.ordinaryUnchangedWickMassAtArity F 0 (r + 1) κ b τ (keep tag)) ≤
        ENNReal.ofReal (2 * lam * δ * activity tag) := by
    have hp : Z.paired 0 = P.oldPair 0 := by
      rw [← he]
      change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
      rw [hP.1, add_zero, item5_rescalePairing_one]
    let s := infraredScale D.shell 0
    let H : Hist 0 := fun i => Z.history i.val
    let ζ := 1 + KernelChart.z H
    have hunit : ζ = 1 := by
      change 1 + (Z.history 0).2 = 1
      rw [hz₀, add_zero]
    have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
    have hControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
      cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
    obtain ⟨S⟩ := hControl
    have hrate₀ : 0 ≤ (κ + τ) * Real.sqrt (Real.sqrt 2) := by positivity
    have S₀ : JetKernelTreeShellControl (Z.paired 0) ((κ + τ) * Real.sqrt (Real.sqrt 2)) s
        (‖ζ‖ * c₁) (‖ζ‖ * cΓ) := by
      simpa only [hunit, norm_one, one_mul] using (hp.symm ▸ S.lowerRate hrate₀ hrate)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) :=
      (div_le_iff₀ (by positivity)).mpr (by
        have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [hroot])
    have hres : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
      rw [hunit, norm_one, mul_one]
      linarith only [hinv, hdegree]
    cases tag
    · let all := fun _ : List (Option ℕ) => True
      let T : Set (Option ℕ) := Set.univ
      have hN :
          Item5OrdinaryRow.mass (fun r => (Z.addressRemainder 0 r.slot).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ (fun ts => ∃ v ∈ ts, v ∈ T))) κ b s s =
          Item5OrdinaryRow.mass (fun r => (Z.addressRemainder 0 r.slot).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ all)) κ b s s := by
        apply congrArg (fun f => Item5OrdinaryRow.mass f κ b s s)
        funext r
        exact (Item5AddressFamily.cutoffMass_eq_universalTag_of_endpoint
          (Z.addressRemainder_ordinary_hasEndpoint hz₀ 0 r.slot rfl F) D τ).symm
      have hbnd := Z.ordinaryInitialWickMass_branch_tagged_le_of_joined F hz₀ T hκ.le hτ hb hΓ
        hδ hδ S₀ hres (hseed false) (hN.trans_le (hseed false)) hδbranch
      change (∑' r, Z.ordinaryUnchangedWickMassAtArity F 0 (r + 1) κ b τ all) ≤ _
      simp_rw [all, Z.ordinaryInitialWickMassAtArity_eq_universalTag F _ hz₀ κ b τ]
      exact hbnd
    · exact Z.ordinaryInitialWickMass_branch_tagged_le_of_joined F hz₀ tags hκ.le hτ hb hΓ
        hδ hq S₀ hres (hseed false) (hseed true) hδbranch
  have hpass := hreserve δ hδ (hδε.trans hεle)
  intro n
  induction n with
  | zero =>
    intro _ tag
    exact (hseed tag).trans (ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (hactivity tag) hB))
  | succ n ih =>
    intro hn tag
    let e := activity tag
    have he₀ : 0 ≤ e := hactivity tag
    cases n with
    | zero =>
      let s := infraredScale D.shell 0
      let t := infraredScale D.shell 1
      have hp : Z.paired 0 = P.oldPair 0 := by
        rw [← he]
        change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
        rw [hP.1, add_zero, item5_rescalePairing_one]
      have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
      have hControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
        cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
      obtain ⟨S⟩ := hControl
      have hκWide : κ ≤ κWide := by linarith only [hspace, hτ]
      have S₀ : JetKernelTreeShellControl (Z.paired 0) κ s c₁ cΓ :=
        hp.symm ▸ S.lowerRate hκ.le hκWide
      have hres : 1 / Real.sqrt 2 + Real.sqrt cΓ / b ≤ 4 / 5 := by
        simpa only [mul_one] using jetKernelOneStep_history_self_reserve 1
          (Real.sqrt cΓ / b) (by norm_num) hdegree
      have hu := Z.ordinaryInitialUnaryMass_le_of_shellControl hz₀ F τ (keep tag) hκ.le
        (zero_lt_one.trans_le hb) S₀ hres
      have hδbranch : lam * δ ≤ 1 := by
        have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
        have hcoeff : 1 ≤ B + D.item5OrdinaryBranchLocalConstant b M := by linarith only [hB, hC]
        have h := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ hcoeff) hlam.le
        exact h.trans hpass.1
      have hbr := hFirst hδbranch tag
      have hwick : Item5OrdinaryRow.mass (fun r =>
          (Z.addressFieldRows 0 r.slot (Z.addressRemainder 0)).cutoffMass F (w tag)) κ b s t ≤
          ENNReal.ofReal (WFirst * e) := by
        rw [Z.ordinaryUnchangedWickMass_eq_tsum_arity F 0 κ b τ (keep tag),
          tsum_eq_zero_add' ENNReal.summable]
        have hU₀ : Z.ordinaryUnchangedWickMassAtArity F 0 0 κ b τ (keep tag) ≤
            ENNReal.ofReal (U * e) := by
          rw [ENNReal.ofReal_mul (hU)]
          exact hu.trans (mul_le_mul_right (hseed tag) _)
        have hB₀ : (∑' r, Z.ordinaryUnchangedWickMassAtArity F 0 (r + 1) κ b τ (keep tag)) ≤
            ENNReal.ofReal (2 * lam * e) := hbr.trans (ENNReal.ofReal_le_ofReal (by
          change 2 * lam * δ * e ≤ 2 * lam * e
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hδ₁ (by positivity : 0 ≤ 2 * lam)).trans_eq (mul_one _)) he₀))
        change _ ≤ ENNReal.ofReal ((U + 2 * lam) * e)
        rw [add_mul, ENNReal.ofReal_add (mul_nonneg (hU) he₀)
          (mul_nonneg (mul_nonneg zero_le_two hlam.le) he₀)]
        exact add_le_add hU₀ hB₀
      have ht := Z.addressRemainder_ordinary_first_le_of_wick F τ (keep tag) κ b CTrim hb₀ hz₀
        (hTrimAt 0 F.1)
      refine ht.trans (le_trans (mul_le_mul_right
        (add_le_add (mul_le_mul_right (hseed tag) 2) hwick) _) ?_)
      change ENNReal.ofReal CTrim * (2 * ENNReal.ofReal e +
        ENNReal.ofReal (WFirst * e)) ≤ ENNReal.ofReal (B * e)
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
        ← ENNReal.ofReal_add (by positivity) (mul_nonneg (hWF) he₀),
        ← ENNReal.ofReal_mul hCTrim.le]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = BFirst * e := by unfold BFirst; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hBFirst he₀
    | succ j =>
      have hj : j + 1 ≤ J := by omega
      have hz : ‖(Z.history (j + 1)).2‖ ≤ 1 / 96 :=
        ((he ▸ (hP.2.2.2.2.2.2 (j + 1) hj).2.1) :
          ‖(Z.history (j + 1)).2‖ ≤ Cz * δ ^ 2).trans hsmall
      have hstep := Z.addressRemainder_ordinary_step_le_of_nonCarry j F τ (keep tag)
        (hValid (j + 1)) κ b CTrim hκ.le hb₀ hz₀ hz
        (hTrimAt (j + 1) F.1)
      have hlocalTag :
          Item5OrdinaryRow.mass (Item5OrdinaryTrimAddress.probeMass D F.1 (j + 1)
            (Z.ordinaryLocalCarryMass (j + 1) (keep tag))) κ b
            (infraredScale D.shell (j + 2)) (infraredScale D.shell (j + 2)) ≤
            ENNReal.ofReal (CLocal * e) := by
        simp only [Z.ordinaryLocalCarry_probeMass_taylor_eq_zero (rfl : D.loc = .taylor),
          Item5OrdinaryRow.mass, mul_zero, ite_self, tsum_zero, zero_le]
      have hwick := X.ordinaryMixedWickMass_le_of_admissible Y hX hY tags hTX hTY
        hκ.le hτ hrate hb hc₁ hΓ hδ hδ₁ hq (zero_le_one.trans hB) hsmall hzδ hdegree
        cursor F j hj hpass.1 (ih (by omega) false) (ih (by omega) true) tag
      refine hstep.trans (le_trans (add_le_add (add_le_add
        (mul_le_mul_right (ih (by omega) tag) _) hlocalTag) (mul_le_mul_right hwick _)) ?_)
      let C := D.item5OrdinaryBranchLocalConstant b M
      let U := 4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2
      let lam := c₁ / cΓ
      let CW := U * (B + C) + 2 * lam * (B + C) ^ 2 * δ
      let carry := (2 : ℝ) ^ (-(15 / 16 : ℝ))
      have hcarry : 0 ≤ carry := by unfold carry; positivity
      have hCW : 0 ≤ CW := by
        have hC := D.item5OrdinaryBranchLocalConstant_nonneg b M
        have hSelf := jetKernelOneStep_le_self_constant 0
        norm_num at hSelf
        have hSelf₀ : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [hSelf]
        unfold CW U lam
        positivity
      change ENNReal.ofReal carry * ENNReal.ofReal (B * e) +
        ENNReal.ofReal (CLocal * e) + ENNReal.ofReal CTrim * ENNReal.ofReal (CW * e) ≤ _
      rw [← ENNReal.ofReal_mul hcarry, ← ENNReal.ofReal_mul hCTrim.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have htotal : carry * B + (CLocal + CTrim * CW) ≤ B := by
        have hp : CLocal + CTrim * CW ≤ (1 - carry) * B := hpass.2
        linarith only [hp]
      calc
        _ = (carry * B + (CLocal + CTrim * CW)) * e := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right htotal he₀

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
