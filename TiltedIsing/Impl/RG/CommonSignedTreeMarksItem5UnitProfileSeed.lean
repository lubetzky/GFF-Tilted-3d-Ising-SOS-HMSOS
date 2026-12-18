-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InitialProfileBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitInitialEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitMemory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSeeds

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # Shell-zero seed for the fixed-edge unit source -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

open Item5BranchPlacementLabel (inheritedSingletonConstant)

/-- Seed the unit profile before and after the first trim. The positive
child at shell zero uses its anchor-uniform local envelope, while each
empty child uses the ordinary endpoint with its own tag. -/
theorem unitSourceRemainder_seedEnv_of_admissible
    (D : KernelChart) {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    ∃ seed : ℝ, 0 < seed ∧
    ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide δ q ρ Cend Cz Cs η : ℝ} {J : ℕ},
      D.sampler.Valid D.shell 1 → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive.withUnitSource k e v w
      let keep (tag : Bool) : List (Option ℕ) → Prop :=
        if tag then fun ts => ∃ a ∈ ts, a ∈ tags else fun _ => True
      ∀ n ≤ 1, ∀ tag, let s := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (X.addressRemainder n)
          (D.item5PositiveAddressTransport.remainder X n 0) F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b s s)
          (ENNReal.ofReal ((if tag then q else 1) * item5UnitProfile k n * seed)) := by
  obtain ⟨cap, hcap, trim⟩ := Item5PrimitivePrefix.addressRemainder_canonicalTrim_env_of_valid D
  refine ⟨cap, hcap, fun κ hκ hκcap b hb hdegree => ?_⟩
  obtain ⟨K, hK, _, trim⟩ := trim κ hκ hκcap
  let lam := c₁ / cΓ
  let S := inheritedSingletonConstant b 1
  let U := item5SourceUnaryCost cΓ b
  let L := ENNReal.ofReal (2 * lam) + item5SourceAllocationCount lam 0
  let W := 1 + ENNReal.ofReal U + L
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hU : 0 ≤ U := item5SourceUnaryCost_nonneg hcΓ.le
  have hW : W < ⊤ := ENNReal.add_lt_top.mpr
    ⟨ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, ENNReal.ofReal_lt_top⟩,
      ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, item5SourceAllocationCount_lt_top lam 0⟩⟩
  have hKW : K * W < ⊤ := ENNReal.mul_lt_top hK.lt_top hW
  let seed := (1 + (K * W).toReal * (2 : ℝ) ^ (1 / 4 : ℝ)) * S + 1
  refine ⟨seed, by unfold seed; positivity, ?_⟩
  intro P k e v w F tags κWide τ bWide δ q ρ Cend Cz Cs η J hv hτ hwide hrate hbb
    hδ hδ₁ hq hsmall hP hTag X keep n hn tag t
  let s := infraredScale D.shell 0
  let weight := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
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
  have hPred (a : Bool) : Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep a)) κ b s s) (if a then 0 else G) := by
    refine (P.toPrimitive.withUnitSource_initialSourceOccurrence_env k e v w
      (zero_le_one.trans hb) hτ hwide F (keep a)).of_le (fun _ _ => le_rfl) ?_
    cases a
    · simp only [keep, Bool.false_eq_true, ite_false, ite_true]
      rw [show (if k = 0 then 1 else 0 : ℝ) = item5UnitProfile k 0 by
        by_cases hk : k = 0 <;> simp [hk, item5UnitProfile, memory]]
      unfold G S inheritedSingletonConstant
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith only [mul_nonneg (show 0 ≤ (Fintype.card (Fin 2 → JetLeg) : ℝ) *
        (3 * (b ^ 2 / 2)) by positivity) hG]
    · simp [keep]
  have hQ : Q = ENNReal.ofReal (if tag then q else 1) := by cases tag <;> simp [Q]
  have hq' : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · refine (hPred tag).of_le (fun _ _ => le_rfl) ?_
    cases tag
    · simp only [Bool.false_eq_true, ite_false, one_mul, G]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left (by unfold seed; nlinarith only [hS,
        (mul_nonneg (ENNReal.toReal_nonneg (a := K * W))
          (show 0 ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * S by positivity))]) hG
    · exact zero_le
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
  have hUnary := X.unchangedWickUnary_env_of_shellControl 0 0 hκ.le (zero_lt_one.trans_le hb) F weight
    (S₀.lowerRate hκ.le hκw) hp
    (by rw [hz, add_zero]; exact one_ne_zero) hUnaryReserve (hPred tag)
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_initial_env_of_predecessorEnvelope
    X hz [e] rfl pivot F tags (G := G) ENNReal.ofReal_lt_top hκ.le hτ (zero_lt_one.trans_le hb)
    hwide hc₁ hcΓ hM hδ hδ₁ hsmall hBranchReserve hBranchControl hOrd hOrdTag
    (fun o a ho => by
      have he : o = 0 := Nat.eq_zero_of_le_zero ho
      subst o
      simpa only [zero_add, pow_one] using hPred a) tag
  have hBranch' : Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 0) F weight κ b s t) (Q * G * L) := by
    refine hBranch.of_le (fun _ _ => le_rfl) ?_
    change Q * G ^ [e].length * ((if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + _) ≤ _
    rw [show [e].length = 1 by rfl, pow_one]
    apply mul_le_mul_right
    change (if tag then ENNReal.ofReal (2 * lam)
      else ENNReal.ofReal (2 * lam * δ)) + item5SourceAllocationCount lam 0 ≤ L
    apply add_le_add ?_ le_rfl
    cases tag
    · exact ENNReal.ofReal_le_ofReal (by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁
          (mul_nonneg zero_le_two (div_nonneg hc₁ hcΓ.le)))
    · exact le_rfl
  have hWick := X.unchangedWick_env_of_arity 0 0 F τ (keep tag) hUnary hBranch'
  have hField := X.addressField_initial_env_of_wick_and_endpoint hz F 0 τ (keep tag)
    (zero_le_one.trans hb) (hPred tag) hWick
  have hOut := trim X 0 hv F 0 b τ (keep tag) (zero_lt_one.trans_le hb) _ hField
  refine hOut.of_le (fun _ _ => le_rfl) ?_
  have hE : (if tag then 0 else G) ≤ Q * G := by cases tag <;> simp [Q]
  have hU' : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (0 + 1 : ℕ) * U) ≤ ENNReal.ofReal U := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left hU (by norm_num)
  calc
    _ ≤ K * (Q * G + (ENNReal.ofReal U * (Q * G) + Q * G * L)) :=
      mul_le_mul_right (add_le_add hE (add_le_add (mul_le_mul' hU' hE) le_rfl)) K
    _ = Q * (G * (K * W)) := by unfold W; ring
    _ = ENNReal.ofReal ((if tag then q else 1) * (item5UnitProfile k 0 * S * (K * W).toReal)) := by
      rw [hQ]
      unfold G
      conv_lhs => rw [← ENNReal.ofReal_toReal hKW.ne]
      simp only [← ENNReal.ofReal_mul (mul_nonneg hG hS), ← ENNReal.ofReal_mul hq']
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc (if tag then q else 1) (item5UnitProfile k 1) seed]
      apply mul_le_mul_of_nonneg_left _ hq'
      have hP := item5UnitProfile_succ k 0
      have hBirth : 0 ≤ (if k = 0 + 1 then 1 else 0 : ℝ) := by split <;> norm_num
      have hDecay : 0 < (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
      have hRec : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k 0 ≤ item5UnitProfile k 1 := by
        rw [hP]; exact le_add_of_nonneg_right hBirth
      have hCancel : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (2 : ℝ) ^ (1 / 4 : ℝ) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      calc
        _ = ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * item5UnitProfile k 0) *
            ((2 : ℝ) ^ (1 / 4 : ℝ) * S * (K * W).toReal) := by
          linear_combination -item5UnitProfile k 0 * S * (K * W).toReal * hCancel
        _ ≤ item5UnitProfile k 1 * ((2 : ℝ) ^ (1 / 4 : ℝ) * S * (K * W).toReal) :=
          mul_le_mul_of_nonneg_right hRec (by positivity)
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ ((mul_nonneg hDecay.le hG).trans hRec)
          have he : seed = (2 : ℝ) ^ (1 / 4 : ℝ) * S * (K * W).toReal + (S + 1) := by
            unfold seed
            ring
          rw [he]
          exact le_add_of_nonneg_right (add_nonneg hS zero_le_one)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
