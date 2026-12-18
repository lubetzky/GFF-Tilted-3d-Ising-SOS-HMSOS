-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBUniformItem5SourceTrim
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveSideSeeds
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthRemainder
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimStep
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedCovarianceInitialAdmissible
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialAdmissible
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthAllocationSeries
import Mathlib.Tactic

/-! # Uniform source seeds for the Item 5 recurrences -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The marked positive trim and the pinned output mass use a common
column constant for the physical Taylor charts. -/
theorem physical_addressRemainderChange_positiveTrim_of_valid :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (X Y : Item5PrimitivePrefix D) (j : ℕ), D.sampler.Valid D.shell (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b τ : ℝ) (keep : List (Option ℕ) → Prop),
        0 < b →
        let t := infraredScale D.shell (j + 1)
        let s := infraredScale D.shell j
        let A := X.markedTrimInput Y j
        let pull := X.markedTrimInputTransport Y j
        let w := Item5AddressFamily.allSegmentsWeight D τ keep
        ∀ cap : ENNReal,
          Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap →
          Env (item5PositiveTrimRow (m := m) D j F A pull w κ b t) (K * cap) ∧
          ∀ u : Pt, item5SourceAddressMassAtPin
            (fun r => (X.addressRemainderChange Y (j + 1) r).cutoffMass F w) κ b t t m u ≤ K * cap := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.physical_tsum_weight_le
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro AD D X Y j hv F m b τ keep hb t s A pull w cap h
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hgap : t ≤ s / 2 := (infraredScale_succ D.shell j).le
  have hc := hcolumns AD j b s hb hs hgap m (F.1.sourceTrim j)
  have hout := item5PositiveTrimRow_env_of_columnMass D j F A pull w κ b s t hb ht hc h
  refine ⟨hout, fun u => ?_⟩
  simp only [addressRemainderChange_succ_eq_trimFamily]
  exact item5TrimFamily_massAtPin_le_of_columnMass D j F A pull w κ b s t hb ht hc h u

/-- The marked canonical envelope inherits the uniform column constant. -/
theorem physical_addressRemainderChange_canonicalTrim_env_of_valid :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (X Y : Item5PrimitivePrefix D) (j : ℕ), D.sampler.Valid D.shell (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b τ : ℝ) (keep : List (Option ℕ) → Prop),
        0 < b →
        let t := infraredScale D.shell (j + 1)
        let s := infraredScale D.shell j
        let A := X.markedTrimInput Y j
        let pull := X.markedTrimInputTransport Y j
        let w := Item5AddressFamily.allSegmentsWeight D τ keep
        ∀ cap : ENNReal, Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap →
          Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
            (D.item5PositiveAddressTransport.marked X Y (j + 1) m) F w κ b t t) (K * cap) := by
  obtain ⟨κ₀, hκ₀, htrim⟩ := physical_addressRemainderChange_positiveTrim_of_valid
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, htrim⟩ := htrim κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro AD D X Y j hv F m b τ keep hb t s A pull w cap h
  have hout := (htrim AD X Y j hv F m b τ keep hb cap h).1
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D j A
    (fun u => X.translateFieldChange Y j u (X.translateRemainder u j)
      (Y.translateRemainder u j) (X.translateRemainderChange Y u j))
    F w κ b t hout

/-- The unchanged canonical envelope inherits the uniform column constant. -/
theorem physical_addressRemainder_canonicalTrim_env_of_valid :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (X : Item5PrimitivePrefix D) (j : ℕ), D.sampler.Valid D.shell (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b τ : ℝ) (keep : List (Option ℕ) → Prop),
        0 < b →
        let t := infraredScale D.shell (j + 1)
        let s := infraredScale D.shell j
        let A r := X.addressField j r (X.addressRemainder j)
        let pull : Item5RelativeOccurrenceTransport A := fun _ u r =>
          (X.translateField j u (X.translateRemainder u j) (r.atAnchor 0)).trans
            (Equiv.cast (congrArg (fun s => (A s).Ix) (r.atAnchor_eq_translate_zero u).symm))
        let w := Item5AddressFamily.allSegmentsWeight D τ keep
        ∀ cap : ENNReal, Env (item5RelativeOccurrenceRow A (pull m) F w κ b s t) cap →
          Env (item5RelativeOccurrenceRow (X.addressRemainder (j + 1))
            (D.item5PositiveAddressTransport.remainder X (j + 1) m) F w κ b t t) (K * cap) := by
  obtain ⟨κ₀, hκ₀, hcolumns⟩ := Item5PositiveTrimColumn.physical_tsum_weight_le
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨K, hK, hK₁, hcolumns⟩ := hcolumns κ hκ hk
  refine ⟨K, hK, hK₁, ?_⟩
  intro AD D X j hv F m b τ keep hb t s A pull w cap h
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hc := hcolumns AD j b s hb hs (infraredScale_succ D.shell j).le m (F.1.sourceTrim j)
  have hout := item5PositiveTrimRow_env_of_columnMass D j F A pull w κ b s t hb ht hc h
  exact item5RelativeOccurrenceRow_trimFamily_env_of_selected D j A
    (fun u => X.translateField j u (X.translateRemainder u j)) F w κ b t hout

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The uniform marked trim applies at the birth shell to the actual
carry, unary, and branching rows. -/
theorem physical_addressRemainderChange_birth_env_of_admissible_and_wick :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
      ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
      ∀ (P Q : Item5PrescribedExpansion D) (j J : ℕ), j ≤ J →
      D.sampler.Valid D.shell (j + 1) →
      ∀ (F : Item5Cutoff) (m : ℕ) (b τ : ℝ) (keep : List (Option ℕ) → Prop)
        {κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ},
      0 < b → Cz * δ ^ 2 ≤ 1 / 96 →
      P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κWide bWide ρ c₁ cΓ M η aIn a J →
      let X := P.toPrimitive.replaceBefore Q.toPrimitive j
      let Y := P.toPrimitive.replaceBefore Q.toPrimitive (j + 1)
      let s := infraredScale D.shell j
      let t := infraredScale D.shell (j + 1)
      let T := D.item5PositiveAddressTransport
      let w := Item5AddressFamily.allSegmentsWeight D τ keep
      ∀ pred unary branch : ENNReal,
        Env (item5RelativeOccurrenceRow (X.addressRemainder j)
          (T.remainder X j m) F w κ b s s) pred →
        Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j true)
          (T.wick X Y j true m) F w κ b s t) unary →
        Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
          (T.wick X Y j false m) F w κ b s t) branch →
        Env (item5RelativeOccurrenceRow (X.addressRemainderChange Y (j + 1))
          (T.marked X Y (j + 1) m) F w κ b t t)
          (K * ((ENNReal.ofReal (3 * a j) * pred +
            (if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
              (3 * ENNReal.ofReal (b ^ 2 / 2 * (a j * (2 : ℝ) ^ (η * (j : ℝ))))) else 0)) +
            (unary + branch))) := by
  obtain ⟨κ₀, hκ₀, hTrim⟩ := Item5PrimitivePrefix.physical_addressRemainderChange_canonicalTrim_env_of_valid
  refine ⟨κ₀, hκ₀, fun κ hκ hκle => ?_⟩
  obtain ⟨K, hK, hK₁, hTrim⟩ := hTrim κ hκ hκle
  refine ⟨K, hK, hK₁, ?_⟩
  intro AD D P Q j J hj hv F m b τ keep κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η aIn a
    hb hz hP hQ hDiff X Y s t T w pred unary branch hPred hUnary hBranch
  have hXH : X.history j = P.history j := by
    simp only [X, Item5PrimitivePrefix.replaceBefore, lt_irrefl, ite_false, toPrimitive]
  have hYH : Y.history j = Q.history j := by
    simp only [Y, Item5PrimitivePrefix.replaceBefore, Nat.lt_succ_self, ite_true, toPrimitive]
  have hXS : X.source j = P.source j := by
    simp only [X, Item5PrimitivePrefix.replaceBefore, lt_irrefl, ite_false, toPrimitive]
  have hYS : Y.source j = Q.source j := by
    simp only [Y, Item5PrimitivePrefix.replaceBefore, Nat.lt_succ_self, ite_true, toPrimitive]
  have hXz : ‖(X.history j).2‖ ≤ 1 / 96 := by
    rw [hXH]
    exact (hP.2.2.2.2.2.2 j hj).2.1.trans hz
  have hYz : ‖(Y.history j).2‖ ≤ 1 / 96 := by
    rw [hYH]
    exact (hQ.2.2.2.2.2.2 j hj).2.1.trans hz
  obtain ⟨hX₀, hIX⟩ := birth_inverse_bounds _ hXz
  obtain ⟨hY₀, hIY⟩ := birth_inverse_bounds _ hYz
  have hΓ (e : CoefficientRgEdge) (v w : Fin 2) :
      ‖Y.source j e v w - X.source j e v w‖ ≤ a j * (2 : ℝ) ^ (η * (j : ℝ)) := by
    rw [hXS, hYS, norm_sub_rev]
    exact (hDiff.2.2.2 j hj).2.2.1 e v w
  have hRatio : ‖(Y.history j).2 - (X.history j).2‖ ≤ a j := by
    rw [hXH, hYH, norm_sub_rev]
    linarith [(hDiff.2.2.2 j hj).2.1, norm_nonneg ((P.history j).1 - (Q.history j).1),
      norm_nonneg (P.outgoing j - Q.outgoing j)]
  let localCap := if m = 0 ∧ keep [] then (Fintype.card (Fin 2 → JetLeg) : ENNReal) *
    (3 * ENNReal.ofReal (b ^ 2 / 2 * (a j * (2 : ℝ) ^ (η * (j : ℝ))))) else 0
  let carry := ENNReal.ofReal (3 * a j) * pred + localCap
  have hCarry : Env (item5RelativeOccurrenceRow (X.markedFieldPart Y j false)
      (X.markedFieldPartTransport Y j false m) F w κ b s t) carry := by
    refine (Item5PrimitivePrefix.markedFieldCarry_birth_env_of_predecessor P.toPrimitive Q.toPrimitive j m
      F τ keep hb.le pred hX₀ hY₀ hIX hIY hΓ hPred).of_le (fun _ _ => le_rfl) ?_
    have hr : ENNReal.ofReal (3 * ‖(Y.history j).2 - (X.history j).2‖) ≤
        ENNReal.ofReal (3 * a j) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hRatio (by norm_num))
    exact add_le_add (mul_le_mul_left hr pred) le_rfl
  exact hTrim AD X Y j hv F m b τ keep hb (carry + (unary + branch))
    (X.markedTrimInput_env_of_arityEnvelopes_and_carry Y j m F w κ b carry unary branch
      hCarry hUnary hBranch)

/-- The source seed envelopes at depths zero and one have a common
spatial cap and common mass constants on the physical Taylor charts. -/
theorem physical_addressRemainder_sourceSeeds_env_of_admissible
    {c₁ cΓ M ρ Cend : ℝ}
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M) (hρ : 0 < ρ) :
    ∃ κTrim : ℝ, 0 < κTrim ∧
    ∀ κ, 0 < κ → κ ≤ κTrim →
    ∀ b, 1 ≤ b → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
    ∀ m : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ A : AdaptedInfraredCutoffData, let D := physicalKernelChart A false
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
  obtain ⟨κTrim, hκTrim, htrim⟩ := Item5PrimitivePrefix.physical_addressRemainder_canonicalTrim_env_of_valid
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
  intro AD D P J F tags κWide τ bWide δ q Cz Cs η hv hτ hwide hrate hbb hδ hδ₁ hq hsmall hP hTag X T keep n hn tag t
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
  have hOut := hTrim AD X 0 hv F m b τ (keep tag) hbpos _ hField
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
