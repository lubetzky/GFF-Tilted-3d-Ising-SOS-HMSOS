-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitProductionPredecessors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SimultaneousExhaustion

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitOccurrenceProduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ProductionFieldCarry
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnitOrdinaryAddresses
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import Mathlib.Tactic

/-! # Exhaustion of the actual fixed-edge unit column -/

public section

open Classical Filter Topology
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The fixed-edge unit column exhausts on the original cutoff at every
birth shell through the readout shell. The ordinary cutoff estimates
remain those of the unmodified prescribed expansion. -/
theorem tendsto_unit_of_admissible_and_ordinaryCutoff
    (D : KernelChart) {c₁ cΓ M : ℝ} (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hM : 0 ≤ M)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ, 0 < κ → κ ≤ cap →
      ∀ (P : Item5PrescribedExpansion D) (k : ℕ) (e : CoefficientRgEdge) (v w : Fin 2)
        {κWide τ b bWide ρ Cend Cz Cs δ η B₀ ℓ : ℝ} {J : ℕ},
        P.Admissible κWide bWide ρ Cend Cz Cs c₁ cΓ M δ η J →
        0 ≤ τ → κ + 12 * τ ≤ κWide → (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κWide →
        1 ≤ b → b ≤ bWide → 0 ≤ B₀ → 0 ≤ δ →
        Cz * δ ^ 2 ≤ 1 / 96 → Cz * δ ^ 2 ≤ δ →
        4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
        0 < ℓ → ℓ ≤ 1 / 192 → Cz * δ ^ 2 ≤ 1 - (2 : ℝ) ^ (-(2 * ℓ)) →
        let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
        let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
        let B := P.toPrimitive
        U * δ ≤ 1 → c₁ / cΓ * (U * δ) ≤ 1 →
        (∀ n ≤ J, ∀ F : Item5Cutoff, let s := infraredScale D.shell n
          Item5OrdinaryRow.mass (fun r => (B.addressRemainder n r.slot).cutoffMass F weight)
            κ b s s ≤ ENNReal.ofReal (B₀ * δ)) →
        (∀ n ≤ J, ∃ A : ENNReal, A < ⊤ ∧ ∀ F : Item5Cutoff,
          Item5OrdinaryRow.mass
            (fun r => (B.addressField n r.slot (B.addressRemainder n)).cutoffMass F (fun _ _ _ => 1))
            κ b (infraredScale D.shell n) (infraredScale D.shell (n + 1)) ≤ A) →
        ∀ j ≤ J, ∀ v' w',
          Tendsto (fun F : Item5Cutoff => Item5Observation.finite B F.1 F.2 j (.unit k e v w v' w'))
            Item5Cutoff.exhaustion (𝓝 (Item5Observation.production B j (.unit k e v w v' w'))) := by
  obtain ⟨capC, hcapC, hC⟩ := unitSourceRemainder_production_env_of_ordinaryCutoff D hc₁ hcΓ hM hValid
  obtain ⟨capL, hcapL, hExhaust⟩ := Item5PrimitivePrefix.tendsto_centeredPrefix_of_occurrenceEnvelopes D hValid
  refine ⟨min capC capL, lt_min hcapC hcapL, ?_⟩
  intro κ hκ hcap P k e v w κWide τ b bWide ρ Cend Cz Cs δ η B₀ ℓ J hP hτ hspace hline
    hb hbb hB₀ hδ hsmall hzδ hdegree hℓ₀ hℓ hℓsmall U weight B hUδ hLamδ hOrd hPretrim
  let X := B.withUnitSource k e v w
  let tags : Set (Option ℕ) := ∅
  have hTag : P.OrdinaryEndpointBudget κWide bWide J tags 0 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  have hδU : δ ≤ U * δ := le_mul_of_one_le_left hδ (le_max_left 1 _)
  have hδ₁ := hδU.trans hUδ
  have hLam : c₁ / cΓ * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left hδU (div_nonneg hc₁ hcΓ.le)).trans hLamδ
  have hOrdX n (hn : n ≤ J) F :
      Item5OrdinaryRow.mass (fun r => (X.addressRemainder n r.slot).cutoffMass F weight)
        κ b (infraredScale D.shell n) (infraredScale D.shell n) ≤ ENNReal.ofReal (B₀ * δ) := by
    have he : (fun r : Item5OrdinaryRow => (X.addressRemainder n r.slot).cutoffMass F weight) =
      fun r => (B.addressRemainder n r.slot).cutoffMass F weight := by
      funext r
      rw [B.withUnitSource_addressRemainder_nil n k e v w r.slot rfl]
    exact he.symm ▸ hOrd n hn F
  let A (n : ℕ) := if hn : n ≤ J then (hPretrim n hn).choose else 0
  have hAx n (hn : n ≤ J) F :
      Item5OrdinaryRow.mass
        (fun r => (X.addressField n r.slot (X.addressRemainder n)).cutoffMass F (fun _ _ _ => 1))
        κ b (infraredScale D.shell n) (infraredScale D.shell (n + 1)) ≤ A n := by
    have he : (fun r : Item5OrdinaryRow =>
          (X.addressField n r.slot (X.addressRemainder n)).cutoffMass F (fun _ _ _ => 1)) =
        fun r => (B.addressField n r.slot (B.addressRemainder n)).cutoffMass F (fun _ _ _ => 1) := by
      funext r
      congr 1
      exact B.withUnitSource_addressField_nil_congr n k e v w r.slot.legs r.slot.positions
        (X.addressRemainder n) (B.addressRemainder n)
        (B.withUnitSource_addressRemainder_nil n k e v w)
    rw [he]
    simpa only [A, dite_eq_left hn] using (hPretrim n hn).choose_spec.2 F
  have hAxFin n (hn : n ≤ J) : A n < ⊤ := by
    simpa only [A, dite_eq_left hn] using (hPretrim n hn).choose_spec.1
  have hPrior := hC κ hκ (hcap.trans (min_le_left ..)) P k e v w hP hτ hspace hline hb hbb hB₀
    hδ hsmall hzδ hdegree hℓ₀ hℓ hℓsmall hUδ hLamδ hOrd
  let C (n m : ℕ) := if hn : n ≤ J + 1 then (hPrior n hn m).choose else 0
  have hCN n m : 0 ≤ C n m := by
    by_cases hn : n ≤ J + 1
    · simpa only [C, dite_eq_left hn] using (hPrior n hn m).choose_spec.1
    · simp [C, hn]
  have hCX n (hn : n ≤ J) m F :
      Env (item5RelativeOccurrenceRow (X.addressRemainder n)
        (D.item5PositiveAddressTransport.remainder X n m) F weight κ b
        (infraredScale D.shell n) (infraredScale D.shell n)) (ENNReal.ofReal (C n m)) := by
    have hn' := hn.trans (Nat.le_succ J)
    simpa only [C, dite_eq_left hn'] using (hPrior n hn' m).choose_spec.2 F
  let E (n m : ℕ) := ∑ o ∈ Finset.range (m + 1), C n o
  have hE n m : 0 ≤ E n m := Finset.sum_nonneg fun o _ => hCN n o
  have hCE n m o (ho : o ≤ m) : C n o ≤ E n m :=
    Finset.single_le_sum (fun i _ => hCN n i) (Finset.mem_range.mpr (by omega))
  choose K₀ hK₀ zeroField using (unitSourceFieldRows_zero_env_of_admissible D hc₁ hcΓ hM b hb hdegree)
  choose K₁ _hK₁ positiveField using fun (n m : ℕ) =>
    sourceFieldRows_profile_env_of_predecessors (D := D) (Cprofile := 1)
      hb hc₁ hcΓ hM zero_le_one hB₀ (hE n m) hdegree m
  let W n m := if n = 0 then K₀ m * ENNReal.ofReal (item5UnitProfile k 0) ^ (m + 1)
    else ENNReal.ofReal (K₁ n m)
  have hWF n m : W n m < ⊤ := by
    unfold W
    split
    · exact ENNReal.mul_lt_top (hK₀ m) (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
    · exact ENNReal.ofReal_lt_top
  have hUnitSource n f v' w' : ‖X.source n f v' w'‖ ≤ 1 := by
    by_cases hn : n = k <;> by_cases he : f = e ∧ v' = v ∧ w' = w <;>
      simp [X, Item5PrimitivePrefix.withUnitSource, hn, he]
  have hWX n (hn : n ≤ J) m F : Env (item5RelativeOccurrenceRow
      (fun r => X.addressFieldRows n r (X.addressRemainder n)) (X.fieldRowsTransport n m)
      F weight κ b (infraredScale D.shell n) (infraredScale D.shell (n + 1))) (W n m) := by
    cases n with
    | zero =>
      have h := zeroField m P k e v w F tags hκ.le hτ hspace hline hbb hδ hδ₁ le_rfl hLam hP hTag false
      simpa only [W, ite_true, mul_one, Bool.false_eq_true, ite_false] using h
    | succ j =>
      have h := positiveField (j + 1) m P X j J F tags rfl rfl (G := 1) zero_le_one
        (by simpa only [one_mul] using hUnitSource (j + 1)) hn hκ.le hτ hline hδ le_rfl
        hsmall hzδ hP hTag hUδ hLamδ (fun tag => ?_) (fun o ho tag => ?_) false
      · simpa only [W, Nat.succ_ne_zero, ite_false, Bool.false_eq_true, false_implies, one_pow, mul_one] using h
      · cases tag
        · simpa only [Bool.false_eq_true, false_implies, ite_false] using hOrdX (j + 1) hn F
        · simp [tags, Item5AddressFamily.allSegmentsWeight, Item5AddressFamily.cutoffMass,
            Item5OrdinaryRow.mass]
      · cases tag
        · have he := (hCX (j + 1) hn o F).of_le (fun _ _ => le_rfl)
            (ENNReal.ofReal_le_ofReal (hCE (j + 1) m o ho))
          simpa only [Bool.false_eq_true, false_implies, ite_false, one_pow, one_mul] using he
        · refine ⟨fun _ => 0, ?_, by simp⟩
          intro u i
          unfold item5RelativeOccurrenceRow
          simp [tags, Item5AddressFamily.allSegmentsWeight]
  have hShell n (hn : n ≤ J) (hD : D.loc = .sine) (hn₀ : n ≠ 0) :
      ∃ c₁ cΓ R, Nonempty (SineBranchShellControl (X.paired n) κ (infraredScale D.shell n) c₁ cΓ R) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
    have hzSmall : ‖(X.history (j + 1)).2‖ ≤ 1 / 96 := (hP.2.2.2.2.2.2 (j + 1) hn).2.1.trans hsmall
    let ζ := 1 + (X.history (j + 1)).2
    have hζ : ζ ≠ 0 := by
      have h := norm_sub_le ζ (X.history (j + 1)).2
      rw [show ζ - (X.history (j + 1)).2 = 1 from add_sub_cancel_right .., norm_one] at h
      exact norm_ne_zero_iff.mp (by linarith only [h, hzSmall])
    have hOld := (hP.2.2.2.2.2.2 (j + 1) hn).2.2.2.2
    have hPaired := D.item5ShellControl_rescale (j + 1)
      (D.item5ShellControl_positive_lowerRate j hκ.le (by linarith : κ ≤ κWide) hOld) ζ hζ
    have hPair : X.paired (j + 1) = rescalePairing (P.oldPair (j + 1)) ζ := rfl
    exact ⟨‖ζ‖ * c₁, ‖ζ‖ * cΓ, M, by
      simpa only [KernelChart.item5ShellControl, hD, ← hPair] using hPaired⟩
  let K := (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * 1))
  let L n := 2 * ENNReal.ofReal (C n 0) + (K + W n 0)
  have hLFin n : L n < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top,
      ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
        (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top), hWF n 0⟩⟩
  have hCarry n (hn : n ≤ J) :
      let A (p : Item5RemainderSlot) := X.addressField n p (X.addressRemainder n)
      let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
        (X.translateField n u (X.translateRemainder u n) (r.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
      ∀ F, Env (item5RelativeOccurrenceRow A (T 0) F weight κ b
        (infraredScale D.shell n) (infraredScale D.shell (n + 1))) (L n) := by
    intro A T F
    have hζ := sine_inverse_le_two (X.history n).2 ((hP.2.2.2.2.2.2 n hn).2.1.trans hsmall)
    have h := X.addressField_production_env_of_predecessor_and_wick n 0 F τ (fun _ => True)
      (zero_le_one.trans hb) hζ (hUnitSource n) (hCX n hn 0 F) (hWX n hn 0 F)
    simpa only [L, K, and_true, ite_true] using h
  have hLimits := hExhaust κ hκ (hcap.trans (min_le_right ..)) b hb X τ hτ J
    (fun _ => ENNReal.ofReal (B₀ * δ)) A L (fun n m => ENNReal.ofReal (C n m)) W
    (fun _ _ => ENNReal.ofReal_lt_top) hAxFin (fun n _ => hLFin n)
    (fun _ _ _ => ENNReal.ofReal_lt_top) (fun n _ m => hWF n m)
    hShell hOrdX hAx hCX hWX hCarry
  intro j hj v' w'
  obtain ⟨ho, hs⟩ := hLimits j (hj.trans (Nat.le_succ J))
  obtain ⟨c₁', cΓ', R, hSine⟩ :
      ∃ c₁' cΓ' R, D.loc = .sine → j ≠ 0 →
        Nonempty (SineBranchShellControl (X.paired j) κ (infraredScale D.shell j) c₁' cΓ' R) := by
    by_cases h : D.loc = .sine ∧ j ≠ 0
    · obtain ⟨a, b, r, h⟩ := hShell j hj h.1 h.2
      exact ⟨a, b, r, fun _ _ => h⟩
    · exact ⟨0, 0, 0, fun hD hj₀ => (h ⟨hD, hj₀⟩).elim⟩
  have hNorm := (X.ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits hValid j κ b τ hτ
    ho (hOrdX j hj)).trans_lt ENNReal.ofReal_lt_top
  exact B.tendsto_bilinearObservation_withUnitSource_of_predecessorEnvelopes hValid j k hP.1
    e v w v' w' hκ.le (zero_lt_one.trans_le hb) hτ ENNReal.ofReal_lt_top (hWF j 0)
    hSine ho hs hNorm (hCX j hj 0) (hWX j hj 0)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
