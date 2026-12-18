-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnchangedInitialBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnchangedInitialField

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthAllocationSeries
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import Mathlib.Tactic

/-! # One-sided source seeds on common spatial and degree reserves -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- Both initial depths have one uniform source-relative envelope cap
at each order. The spatial rate is chosen before the degree weight,
allowing the latter to absorb the subsequent sampler cost. -/
theorem addressRemainder_sourceSeeds_env_of_admissible
    (D : KernelChart) {c₁ cΓ M ρ Cend : ℝ}
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    ∃ κTrim : ℝ, 0 < κTrim ∧
    ∀ κ, 0 < κ → κ ≤ κTrim →
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (P : Item5PrescribedExpansion D) (J : ℕ)
      (F : Item5Cutoff) (tags : Set (Option ℕ)) {κWide τ bWide δ q Cz Cs η : ℝ},
      D.sampler.Valid D.shell 1 → 0 ≤ τ → κ + 12 * τ ≤ κWide →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide → b ≤ bWide →
      0 ≤ δ → δ ≤ 1 → 0 ≤ q → c₁ / cΓ * δ ≤ 1 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.OrdinaryEndpointBudget κWide bWide J tags q →
      let X := P.toPrimitive
      let T := D.item5PositiveAddressTransport
      let keep (tag : Bool) : List (Option ℕ) → Prop :=
        if tag then fun ts => ∃ v ∈ ts, v ∈ tags else fun _ => True
      ∀ n ≤ 1, ∀ tag, let t := infraredScale D.shell n
        Env (item5RelativeOccurrenceRow (X.addressRemainder n) (T.remainder X n m)
          F (Item5AddressFamily.allSegmentsWeight D τ (keep tag)) κ b t t)
        (ENNReal.ofReal ((if tag then q else 1) * C)) := by
  obtain ⟨κTrim, hκTrim, htrim⟩ := Item5PrimitivePrefix.addressRemainder_canonicalTrim_env_of_valid D
  refine ⟨κTrim, hκTrim, fun κ hκ hκT b hb hdegree m => ?_⟩
  obtain ⟨K, hK, _, hTrim⟩ := htrim κ hκ hκT
  let lam := c₁ / cΓ
  let G := ENNReal.ofReal (max 1 Cend * ρ⁻¹)
  let S := ENNReal.ofReal ((max 1 lam) ^ (m + 2)) *
    ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r)
  let B := G ^ (m + 1) * (ENNReal.ofReal (2 * lam) + S)
  let E := ENNReal.ofReal Cend / ENNReal.ofReal (ρ ^ (m + 1))
  let U := ENNReal.ofReal ((2 : ℝ)⁻¹ ^ (m + 1) * (4 * jetKernelOneStepSelfConstant * cΓ / b ^ 2))
  let L := K * (E + (U * E + B))
  have hbpos := zero_lt_one.trans_le hb
  have hS : S < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (item5_covarianceBirth_allocationConstant_lt_top (m + 2))
  have hB : B < ⊤ := ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, hS⟩)
  have hE : E < ⊤ := ENNReal.div_lt_top ENNReal.ofReal_ne_top
    (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hρ _)))
  have hL : L < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hK)
    (ENNReal.add_lt_top.mpr ⟨hE, ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE, hB⟩⟩)
  let C := E.toReal + L.toReal + 1
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro P J F tags κWide τ bWide δ q Cz Cs η hv hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hTag X T keep n hn tag t
  let s := infraredScale D.shell 0
  let w := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let Q := if tag then ENNReal.ofReal q else 1
  let Etag := if tag then 0 else E
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hκw : κ ≤ κWide := by linarith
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
    (joinedEndpoint_le_of_degree _ hbpos.le hbb hs).trans (hTag.1 ht)
  have hSource : item5EndpointMass (Item5Expansion.positiveWords X.initial) κWide b s ρ ≤ ENNReal.ofReal Cend :=
    (sourceEndpoint_le_of_degree _ hbpos.le hbb hs).trans hP.2.2.2.2.2.1
  have hPred : Env (item5RelativeOccurrenceRow (X.addressRemainder 0) (T.remainder X 0 m)
      F w κ b s s) Etag := by
    have h := X.initialSourceOccurrence_env_of_endpointMass hP.2.2.2.2.1
      hκ.le hbpos.le hρ hτ hwide m F (keep tag) hSource
    have hEtag : (if keep tag [] then E else 0) = Etag := by
      cases tag <;> simp [keep, Etag]
    exact h.of_le (fun _ _ => le_rfl) hEtag.le
  have hQ : Q = ENNReal.ofReal (if tag then q else 1) := by cases tag <;> simp [Q]
  have hq' : 0 ≤ (if tag then q else 1 : ℝ) := by cases tag <;> simp [hq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · refine hPred.of_le (fun _ _ => le_rfl) ?_
    rw [ENNReal.ofReal_mul hq', ← hQ]
    cases tag
    · change E ≤ 1 * ENNReal.ofReal C
      rw [one_mul, ← ENNReal.ofReal_toReal hE.ne]
      exact ENNReal.ofReal_le_ofReal (by unfold C; linarith [ENNReal.toReal_nonneg (a := L)])
    · exact zero_le
  have hUnaryReserve :
      1 / Real.sqrt (2 * ‖1 + (X.history 0).2‖) + Real.sqrt cΓ / b ≤ 4 / 5 := by
    rw [hz, add_zero, norm_one]
    exact jetKernelOneStep_history_self_reserve _ _ (by norm_num) hdegree
  have hBranchReserve : 1 / Real.sqrt 2 + 4 * (Real.sqrt cΓ / b) ≤ 1 := by
    have hroot : (5 / 4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hinv : 1 / Real.sqrt 2 ≤ (4 / 5 : ℝ) := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hUnary := X.unchangedWickUnary_env_of_shellControl 0 m hκ.le hbpos F w
    (S₀.lowerRate hκ.le hκw) rfl (by rw [hz, add_zero]; exact one_ne_zero) hUnaryReserve hPred
  let word : SourceWord := List.replicate (m + 1) (0, 0)
  have hw : word.length = m + 1 := List.length_replicate
  let pivot (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)) :
      Fin (d.family.words i).length := ⟨0, by rw [d.length i]; omega⟩
  have hBranch := Item5UntouchedRootedLabel.untouchedWickBranch_initial_env_of_endpointMass
    X hz hP.2.2.2.2.1 word hw pivot F tags hκ.le hτ hbpos hρ hwide hc₁ hcΓ hM hδ hδ₁ hsmall
    hBranchReserve hBranchControl hOrd hOrdTag hSource tag
  have hBranch' : Env (item5RelativeOccurrenceRow (X.unchangedWickAddresses 0 false)
      (X.unchangedWickTransport 0 m) F w κ b s t) (Q * B) := by
    refine hBranch.of_le (fun _ _ => le_rfl) ?_
    change Q * G ^ (m + 1) * ((if tag then ENNReal.ofReal (2 * lam)
        else ENNReal.ofReal (2 * lam * δ)) + _) ≤ _
    have harg : (if tag then ENNReal.ofReal (2 * lam) else ENNReal.ofReal (2 * lam * δ)) ≤
        ENNReal.ofReal (2 * lam) := by
      cases tag
      · exact ENNReal.ofReal_le_ofReal (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left hδ₁
            (mul_nonneg zero_le_two (div_nonneg hc₁ hcΓ.le)))
      · exact le_rfl
    change _ ≤ Q * (G ^ (m + 1) * (ENNReal.ofReal (2 * lam) + S))
    rw [← mul_assoc Q]
    have hsum : (∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (word.length + 2) * (1 / 2 : ℝ) ^ r)) =
        ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (m + 3) * (1 / 2 : ℝ) ^ r) := by rw [hw]
    rw [hsum, hw]
    exact mul_le_mul_right (add_le_add harg le_rfl) _
  have hWick := X.unchangedWick_env_of_arity 0 m F τ (keep tag) hUnary hBranch'
  have hField := X.addressField_initial_env_of_wick_and_endpoint hz F m τ (keep tag) hbpos.le hPred hWick
  have hOut := hTrim X 0 hv F m b τ (keep tag) hbpos _ hField
  refine hOut.of_le (fun _ _ => le_rfl) ?_
  have hcap : K * (Etag + (U * Etag + Q * B)) ≤ Q * L := by
    cases tag <;> simp only [Etag, Q, ite_true, ite_false, Bool.false_eq_true, mul_zero, zero_add,
      one_mul, L]
    · exact le_rfl
    · calc
        _ = ENNReal.ofReal q * (K * B) := by ac_rfl
        _ ≤ _ := by
          have hBE : B ≤ E + (U * E + B) :=
            (le_add_of_nonneg_left (show 0 ≤ U * E from zero_le)).trans
              (le_add_of_nonneg_left (show 0 ≤ E from zero_le))
          exact mul_le_mul_right (mul_le_mul_right hBE K) _
  refine hcap.trans ?_
  rw [hQ, ENNReal.ofReal_mul hq']
  apply mul_le_mul_right
  calc
    L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hL.ne).symm
    _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by unfold C; linarith [ENNReal.toReal_nonneg (a := E)])

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
