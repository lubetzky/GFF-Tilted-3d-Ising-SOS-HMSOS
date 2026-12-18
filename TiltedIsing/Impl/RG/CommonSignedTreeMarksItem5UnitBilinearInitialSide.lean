-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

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

/-- The old, carry-subtracted unit field row at shell zero carries the unit
profile and the selected ordinary activity. This is the row multiplying
the outgoing-divisor variation at that shell. -/
theorem unitSourceFieldRowsAtPin_zero_le_of_admissible
    (D : KernelChart) {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) :
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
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
      ∀ tag u, item5SourceAddressMassAtPin
        (fun p => (X.addressFieldRows 0 p (X.addressRemainder 0)).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ (keep tag))) κ b
        (infraredScale D.shell 0) (infraredScale D.shell 1) 0 u ≤
          C * (if tag then ENNReal.ofReal q else 1) * ENNReal.ofReal (item5UnitProfile k 0) := by
  intro b hb hdegree
  let lam := c₁ / cΓ
  let S := inheritedSingletonConstant b 1
  let U := item5SourceUnaryCost cΓ b
  let L := ENNReal.ofReal (2 * lam) + item5SourceAllocationCount lam 0
  have hS : 0 ≤ S := by unfold S inheritedSingletonConstant; positivity
  have hU : 0 ≤ U := item5SourceUnaryCost_nonneg hcΓ.le
  refine ⟨(ENNReal.ofReal U + L) * ENNReal.ofReal S, ?_, ?_⟩
  · exact ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.add_lt_top.mpr
        ⟨ENNReal.ofReal_lt_top, item5SourceAllocationCount_lt_top lam 0⟩⟩) ENNReal.ofReal_lt_top
  intro P k e v w F tags κ κWide τ bWide δ q ρ Cend Cz Cs η J hκ hτ hwide hrate hbb
    hδ hδ₁ hq hsmall hP hTag X keep tag u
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
  have hPred (a : Bool) : Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 0) F
      (Item5AddressFamily.allSegmentsWeight D τ (keep a)) κ b s s) (if a then 0 else G) := by
    have h := unitSource_initialSourceEnv_of_profile P.toPrimitive k e v w
      (zero_le_one.trans hb) hτ hwide F tags 0 a
    have hkeep : (fun ts : List (Option ℕ) => a = true → ∃ v ∈ ts, v ∈ tags) = keep a := by
      cases a <;> simp [keep]
    have hG' : G = ENNReal.ofReal (inheritedSingletonConstant b 1 * item5UnitProfile k 0) :=
      congrArg ENNReal.ofReal (mul_comm _ _)
    simpa only [hkeep, zero_add, pow_one, hG'] using h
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
  have hUnary := X.unchangedWickUnary_env_of_shellControl 0 0 hκ (zero_lt_one.trans_le hb) F weight
    (S₀.lowerRate hκ hκw) hp
    (by rw [hz, add_zero]; exact one_ne_zero) hUnaryReserve (hPred tag)
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_initial_env_of_predecessorEnvelope
    X hz [e] rfl pivot F tags (G := G) ENNReal.ofReal_lt_top hκ hτ (zero_lt_one.trans_le hb)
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
  refine (item5SourceAddressMassAtPin_le_of_occurrenceEnvelope _ _ F weight κ b s t u hWick).trans ?_
  have hE : (if tag then 0 else G) ≤ Q * G := by cases tag <;> simp [Q]
  have hU' : ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (0 + 1 : ℕ) * U) ≤ ENNReal.ofReal U := by
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left hU (by norm_num)
  refine (add_le_add (mul_le_mul' hU' hE) le_rfl).trans_eq ?_
  unfold G
  rw [ENNReal.ofReal_mul hG]
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
