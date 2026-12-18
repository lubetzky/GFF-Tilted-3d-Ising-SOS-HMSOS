-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSeeds
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldOccurrenceProduction

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedInput

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSuccessor
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # The one-sided initial field estimate before the outgoing divisor -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Retain the one-sided initial Wick estimate before summing at a fixed pin.
The bound is uniform over the absolute source anchor on the original
production occurrence carrier, with either choice of endpoint restriction. -/
theorem sourceFieldRows_zero_env_of_admissible
    {b c₁ cΓ M ρ Cend : ℝ} (hb : 1 ≤ b) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 9 / 100) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {D : KernelChart} (P : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κ κWide τ bWide δ q Cz Cs η : ℝ},
      0 ≤ κ → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive
      let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
      ∀ tag, Env (item5RelativeOccurrenceRow
        (fun p => X.addressFieldRows 0 p (X.addressRemainder 0))
        (X.fieldRowsTransport 0 m) F
        (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b
        (infraredScale D.shell 0) (infraredScale D.shell 1))
        (ENNReal.ofReal (C * (if tag then q else 1))) := by
  let lam := c₁ / cΓ
  let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
  let B := G ^ (m + 1) * (ENNReal.ofReal (2 * lam) + item5SourceAllocationCount lam m)
  let E := ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ (m + 1))
  let U := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2))
  have hB : B < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, item5SourceAllocationCount_lt_top lam m⟩)
  have hE : E < ⊤ := ENNReal.div_lt_top ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ _)))
  have hfin : U * E + B < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE, hB⟩
  refine ⟨(U * E + B).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro D P J F tags κ κWide τ bWide δ q Cz Cs η hκ hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hTags
    X keep tag
  let s := infraredScale D.shell 0
  let t := infraredScale D.shell 1
  let w := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let Etag := if tag then 0 else E
  let A := ENNReal.ofReal (if tag then q else 1)
  have hA : A = (if tag then ENNReal.ofReal q else 1) := by cases tag <;> simp [A]
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hbpos := zero_lt_one.trans_le hb
  have hκWide : κ ≤ κWide := by linarith
  have hz : (X.history 0).2 = 0 := hP.1
  have hp : X.paired 0 = P.oldPair 0 := by
    change rescalePairing (P.oldPair 0) (1 + (P.history 0).2) = _
    rw [hP.1, add_zero, item5_rescalePairing_one]
  have hPrim := (hP.2.2.2.2.2.2 0 (Nat.zero_le J)).2.2.2.2
  have hBranchControl : D.item5ShellControl 0 (X.paired 0)
      ((κ + τ) * Real.sqrt (Real.sqrt 2)) c₁ cΓ M := by
    rw [hp]
    exact KernelChart.item5ShellControl_initial_lowerRate (by positivity) hrate hPrim
  have hUnaryControl : Nonempty (JetKernelTreeShellControl (P.oldPair 0) κWide s c₁ cΓ) := by
    cases hloc : D.loc <;> simpa only [KernelChart.item5ShellControl, hloc] using hPrim
  obtain ⟨S₀⟩ := hUnaryControl
  have hOrd : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal δ :=
    (joinedEndpoint_le_of_degree _ hbpos.le hbb hs).trans hP.2.1
  have hOrdTag (ht : none ∈ tags) : wickJoinedNormAt X.ordinary κWide b s ≤ ENNReal.ofReal q :=
    (joinedEndpoint_le_of_degree _ hbpos.le hbb hs).trans (hTags.1 ht)
  have hSource : item5EndpointMass (Item5Expansion.positiveWords X.initial) κWide b s ρ ≤ ENNReal.ofReal Cend :=
    (sourceEndpoint_le_of_degree _ hbpos.le hbb hs).trans hP.2.2.2.2.2.1
  have hPred : Env (item5RelativeOccurrenceRow (X.addressRemainder 0)
      (D.item5PositiveAddressTransport.remainder X 0 m) F w κ b s s) Etag := by
    have h := X.initialSourceOccurrence_env_of_endpointMass hP.2.2.2.2.1
      hκ hbpos.le hρ hτ hwide m F (keep tag) hSource
    exact h.of_le (fun _ _ => le_rfl) (by cases tag <;> simp [keep, Etag, E])
  have hUnaryReserve :
      1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hBranchReserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hUnary := X.unchangedWickUnary_env_of_shellControl 0 m hκ hbpos F w
    (S₀.lowerRate hκ hκWide) rfl (by rw [hz, add_zero]; exact one_ne_zero) hUnaryReserve hPred
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_initial_env_of_endpointMass
    X hz hP.2.2.2.2.1 word hw pivot F tags hκ hτ hbpos hρ hwide hc₁ hcΓ hM hδ hδ₁ hsmall
    hBranchReserve hBranchControl hOrd hOrdTag hSource tag
  have hBranch' : Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 m) F w κ b s t) (A * B) := by
    have hkeep : (if tag then fun ts : List (Option ℕ) => ∃ k ∈ ts, k ∈ tags else fun _ => True) =
        keep tag := by cases tag <;> simp [keep]
    simp only [hkeep] at hBranch
    refine hBranch.of_le (fun _ _ => le_rfl) ?_
    have harg : (if tag then ENNReal.ofReal (2 * lam) else ENNReal.ofReal (2 * lam * δ)) ≤
        ENNReal.ofReal (2 * lam) := by
      cases tag
      · exact ENNReal.ofReal_le_ofReal (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁
            (mul_nonneg zero_le_two (div_nonneg hc₁ hcΓ.le)))
      · exact le_rfl
    simpa only [hA, B, hw, mul_assoc, item5SourceAllocationCount] using
      (mul_le_mul_right (add_le_add harg (le_refl (item5SourceAllocationCount lam m)))
        ((if tag then ENNReal.ofReal q else 1) * G ^ (m + 1)))
  have hWick := X.unchangedWick_env_of_arity 0 m F τ (keep tag) hUnary hBranch'
  change Env (item5RelativeOccurrenceRow (m := m)
    (fun p => X.addressFieldRows 0 p (X.addressRemainder 0)) (X.unchangedWickTransport 0 m) F w κ b s t) _
  refine hWick.of_le (fun _ _ => le_rfl) ?_
  have hact : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  rw [mul_comm (U * E + B).toReal, ENNReal.ofReal_mul hact, ENNReal.ofReal_toReal hfin.ne]
  change U * Etag + A * B ≤ A * (U * E + B)
  cases tag
  · simp [A, Etag]
  · simpa [Etag] using mul_le_mul_right (le_add_of_nonneg_left (show 0 ≤ U * E from zero_le)) A

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
