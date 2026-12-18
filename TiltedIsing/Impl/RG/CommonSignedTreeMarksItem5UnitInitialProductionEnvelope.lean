-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldOccurrenceProduction

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedInput

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialProfileBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitInitialEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSeeds

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProfileEndpointSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # Shell-zero seed for the fixed-edge unit source -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- The complete initial unit Wick rows retain their envelope on the
production indices for every birth shell and fixed edge. Both endpoint
restrictions retain the profile and activity, including when either vanishes. -/
theorem unitSourceFieldRows_zero_env_of_admissible
    (D : KernelChart) {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) :
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 → ∀ m : ℕ,
    ∃ C : ENNReal, C < ⊤ ∧
    ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q ρ Cend Cz Cs η : ℝ} {J : ℕ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.withUnitSource k e v w
      let keep (tag : Bool) : List (Option ℕ) → Prop :=
        if tag then fun ts => ∃ a ∈ ts, a ∈ tags else fun _ => True
      ∀ tag, Env (item5RelativeOccurrenceRow
        (fun p => X.addressFieldRows 0 p (X.addressRemainder 0))
        (X.fieldRowsTransport 0 m) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b
        (infraredScale D.shell 0) (infraredScale D.shell 1))
        (C * (if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal (item5UnitProfile k 0) ^ (m + 1)) := by
  intro b hb hdegree m
  let lam := c₁ / cΓ
  let S := inheritedSingletonConstant b 1
  let U := item5SourceUnaryCost cΓ b
  let L := ENNReal.ofReal (2 * lam) + item5SourceAllocationCount lam m
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hU : 0 ≤ U := item5SourceUnaryCost_nonneg hcΓ.le
  refine ⟨(ENNReal.ofReal U + L) * ENNReal.ofReal S ^ (m + 1), ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, item5SourceAllocationCount_lt_top lam m⟩⟩)
      (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
  intro P k e v w F tags κ κWide τ bWide δ q ρ Cend Cz Cs η J hκ hτ hwide hrate hbb
    hδ hδ₁ hq hsmall hP hTag X keep tag
  let s := infraredScale D.shell 0
  let weight := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let t := infraredScale D.shell 1
  let Q := if tag then ENNReal.ofReal q else 1
  let G := ENNReal.ofReal (item5UnitProfile k 0 * S)
  have hG : 0 ≤ item5UnitProfile k 0 := by unfold item5UnitProfile memory; split <;> positivity
  have hz : (X.history 0).2 = 0 := hP.1
  have hpair : X.paired 0 = P.oldPair 0 := by
    change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
    rw [hP.1, add_zero, item5_rescalePairing_one]
  have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hBranchControl : D.item5ShellControl 0 (X.paired 0)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    rw [hpair]
    exact KernelChart.item5ShellControl_initial_lowerRate (by positivity) hrate hPrim
  have hUnaryControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
  obtain ⟨S₀⟩ := hUnaryControl
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hOrd : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ :=
    (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans hP.2.1
  have hOrdTag (ht : none ∈ tags) : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q :=
    (joinedEndpoint_le_of_degree _ (zero_le_one.trans hb) hbb hs).trans (hTag.1 ht)
  have hPred (o : ℕ) (a : Bool) : Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 o) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep a)) κ b s s)
        (if a then 0 else G ^ (o + 1)) := by
    have h := unitSource_initialSourceEnv_of_profile P.toPrimitive k e v w
      (zero_le_one.trans hb) hτ hwide F tags o a
    have hkeep : (fun ts : List (Option ℕ) => a = true → ∃ v ∈ ts, v ∈ tags) = keep a := by
      cases a <;> simp [keep]
    have hG' : G = ENNReal.ofReal (inheritedSingletonConstant b 1 * item5UnitProfile k 0) :=
      congrArg ENNReal.ofReal (mul_comm _ _)
    simpa only [hkeep, hG'] using h
  have hUnaryReserve :
      1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hBranchReserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hκw : κ ≤ κWide := by linarith
  have hp : X.paired 0 = rescalePairing (P.oldPair 0) (1 + (X.history 0).2) := rfl
  have hUnary := X.unchangedWickUnary_env_of_shellControl 0 m hκ (zero_lt_one.trans_le hb) F weight
    (S₀.lowerRate hκ hκw) hp
    (by rw [hz, add_zero]; exact one_ne_zero) hUnaryReserve (hPred m tag)
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  let word : SourceWord := List.replicate (m + 1) e
  have hw : word.length = m + 1 := List.length_replicate
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_initial_env_of_predecessorEnvelope
    X hz word hw pivot F tags (G := G) ENNReal.ofReal_lt_top hκ hτ (zero_lt_one.trans_le hb)
    hwide hc₁ hcΓ hM hδ hδ₁ hsmall hBranchReserve hBranchControl hOrd hOrdTag
    (fun o a _ => hPred o a) tag
  have hBranch' : Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 m) F weight κ b s t) (Q * G ^ (m + 1) * L) := by
    refine hBranch.of_le (fun _ _ => le_rfl) ?_
    change Q * G ^ (m + 1) * ((if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + _) ≤ _
    rw [hw]
    apply mul_le_mul_right
    change (if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + item5SourceAllocationCount lam m ≤ L
    apply add_le_add ?_ le_rfl
    cases tag
    · exact ENNReal.ofReal_le_ofReal (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁
          (mul_nonneg zero_le_two (div_nonneg hc₁ hcΓ.le)))
    · exact le_rfl
  have hWick := X.unchangedWick_env_of_arity 0 m F τ (keep tag) hUnary hBranch'
  change Env (item5RelativeOccurrenceRow (m := m)
    (fun p => X.addressFieldRows 0 p (X.addressRemainder 0)) (X.unchangedWickTransport 0 m)
    F weight κ b s t) _
  refine hWick.of_le (fun _ _ => le_rfl) ?_
  have hE : (if tag then 0 else G ^ (m + 1)) ≤ Q * G ^ (m + 1) := by cases tag <;> simp [Q]
  have hU' : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * U) ≤ ENNReal.ofReal U := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left hU (pow_le_one₀ (by norm_num) (by norm_num))
  refine (add_le_add (mul_le_mul' hU' hE) le_rfl).trans_eq ?_
  unfold G
  rw [ENNReal.ofReal_mul hG, mul_pow]
  ring

/-- The fixed-edge unit has a finite production occurrence envelope at
both initial depths, at every source order needed by exhaustion. -/
theorem unitSourceRemainder_seeds_env_of_admissible
    (D : KernelChart) {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    ∀ m : ℕ,
    ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (tags : Set (Option ℕ)) {κWide τ bWide δ q ρ Cend Cz Cs η : ℝ} {J : ℕ},
      D.sampler.Valid D.shell 1 → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.withUnitSource k e v w
      let keep (tag : Bool) : List (Option ℕ) → Prop :=
        if tag then fun ts => ∃ a ∈ ts, a ∈ tags else fun _ => True
      ∀ n ≤ 1, ∀ tag, ∃ C : ENNReal, C < ⊤ ∧ ∀ F : Item5Cutoff,
        let s := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (X.addressRemainder n)
          (D.item5PositiveAddressTransport.remainder X n m) F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s) C := by
  obtain ⟨cap, hcap, hTrim⟩ := Item5PrimitivePrefix.addressRemainder_canonicalTrim_env_of_valid D
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap b hb hdegree m P k e v w tags κWide τ bWide δ q ρ Cend Cz Cs η J
    hv hτ hspace hrate hbb hδ hδ₁ hq hLam hP hTag X keep n hn tag
  obtain ⟨K, hK, _, trim⟩ := hTrim κ hκ hκcap
  obtain ⟨B, hB, hW⟩ := unitSourceFieldRows_zero_env_of_admissible
    D hc₁ hcΓ hM b hb hdegree m
  let G := ENNReal.ofReal (inheritedSingletonConstant b 1 * item5UnitProfile k 0)
  let E := if tag then 0 else G ^ (m + 1)
  let W := B * (if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal (item5UnitProfile k 0) ^ (m + 1)
  have hE : E < ⊤ := by
    unfold E
    split
    · exact ENNReal.zero_lt_top
    · exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hWfin : W < ⊤ := by
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top hB ?_) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    split <;> simp
  let weight := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  have hInitial F :
      Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
        (D.item5PositiveAddressTransport.remainder X 0 m) F weight κ b
        (infraredScale D.shell 0) (infraredScale D.shell 0)) E := by
    have hk : (fun ts : List (Option ℕ) => tag = true → ∃ v ∈ ts, v ∈ tags) = keep tag := by
      cases tag <;> simp [keep]
    simpa only [hk] using unitSource_initialSourceEnv_of_profile P.toPrimitive k e v w
      (zero_le_one.trans hb) hτ hspace F tags m tag
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact ⟨E, hE, hInitial⟩
  · refine ⟨K * (E + W), ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK)
      (ENNReal.add_lt_top.mpr ⟨hE, hWfin⟩), fun F => ?_⟩
    have hWick := hW P k e v w F tags hκ.le hτ hspace hrate hbb hδ hδ₁ hq hLam hP hTag tag
    have hField := X.addressField_initial_env_of_wick_and_endpoint hP.1 F m τ (keep tag)
      (zero_le_one.trans hb) (hInitial F) (show Env (item5RelativeOccurrenceRow (m := m)
        (fun p => X.addressFieldRows 0 p (X.addressRemainder 0)) (X.unchangedWickTransport 0 m)
        F weight κ b (infraredScale D.shell 0) (infraredScale D.shell 1)) W from hWick)
    exact trim X 0 hv F m b τ (keep tag) (zero_lt_one.trans_le hb) _ hField

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
