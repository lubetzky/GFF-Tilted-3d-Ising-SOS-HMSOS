-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionBound
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CommonPredecessors
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SimultaneousExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumOccurrenceProduction

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BilinearOccurrenceProduction
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SectorScale
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5UnmarkedVacuumAdmissible

import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedInheritedAdmissible
import Mathlib.Tactic

/-! # Production exhaustion from the common predecessor reserve -/

public section

open Classical Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

/-- The common predecessor estimates supply the pretrim bounds required
by simultaneous exhaustion on the original cutoffs. The same proof
covers arbitrary positive order and keeps each complete Wick occurrence
on its production carrier. -/
theorem tendsto_centeredPrefix_of_admissible_and_commonPredecessors
    (D : KernelChart) (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ rate : ℝ, 0 < rate ∧
    ∀ {κ κ₀ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ} {a : ℕ → ℝ} {J : ℕ}
      (P Q : Item5PrescribedExpansion D),
      0 < κ → κ ≤ rate → 0 ≤ τ → κ + 12 * τ ≤ κ₀ →
      (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ κ₀ →
      1 ≤ b → 1 ≤ B₀ → 0 < c₁ → 0 < cΓ → 0 ≤ M → 0 < ρ → 0 ≤ Cs →
      0 ≤ δ → δ ≤ ε → 0 ≤ η → 4 * (Real.sqrt cΓ / b) ≤ 9 / 100 →
      P.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η J →
      Q.Admissible κ₀ (2 * b) ρ Cend Cz Cs c₁ cΓ M δ η J →
      P.DifferenceBudget Q κ₀ (2 * b) ρ c₁ cΓ M η aIn a J →
      (∀ m, ∃ E ET S ST, 0 ≤ S ∧ 0 ≤ ST ∧
        Item5CommonPredecessorBounds D κ₀ ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ m E ET S ST) →
      let X := P.toPrimitive
      (∀ j ≤ J + 1,
        (∀ n l x, Tendsto (fun F : Item5Cutoff => (X.centeredPrefix F.1 j).ordinary.value n l x)
          Item5Cutoff.exhaustion (𝓝 ((X.ordinaryRemainder j).value n l x))) ∧
        (∀ e n l x, Tendsto (fun F : Item5Cutoff => (X.centeredPrefix F.1 j).source e n l x)
          Item5Cutoff.exhaustion (𝓝 (X.sourcePrefix j e n l x)))) ∧
      (∀ j ≤ J, ∀ e v w,
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.bilinear e v w))
          Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.bilinear e v w)))) ∧
      (∀ j ≤ J, ∀ e : PosWord, ∀ K : ENNReal, K < ⊤ →
        (∀ F : Item5Cutoff, (X.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) →
        Tendsto (fun F : Item5Cutoff => Item5Observation.finite X F.1 F.2 j (.scalar e))
          Item5Cutoff.exhaustion (𝓝 (Item5Observation.production X j (.scalar e)))) ∧
      (∀ j ≤ J, j ≠ 0 → ∀ e : PosWord, ∃ K : ENNReal, K < ⊤ ∧
        ∀ F : Item5Cutoff, (X.addressVacuumRows j e).cutoffMass F (fun _ _ _ => 1) ≤ K) := by
  obtain ⟨rate, hrate, exhaust⟩ := Item5PrimitivePrefix.tendsto_centeredPrefix_of_occurrenceEnvelopes D hValid
  refine ⟨rate, hrate, ?_⟩
  intro κ κ₀ τ b ε B₀ ρ Cend Cz Cs c₁ cΓ M δ η aIn a J P Q hκ hκrate hτ hspace hline
    hb hB₀ h₁ hΓ hM hρ hCs hδ hδε hη hdegree hP hQ hDiff pred X
  choose E ET S ST hS hST pred using pred
  let tags : Set (Option ℕ) := ∅
  let keep (tag : Bool) (ts : List (Option ℕ)) := tag = true → ∃ k ∈ ts, k ∈ tags
  let w (tag : Bool) := Item5AddressFamily.allSegmentsWeight D τ (keep tag)
  let weight := Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
  let O := ENNReal.ofReal (B₀ * δ)
  let g (j : ℕ) := (2 : ℝ) ^ (η * (j : ℝ))
  let C (j m : ℕ) := ENNReal.ofReal (g j ^ (m + 1) * S m)
  have hTag (Z : Item5PrescribedExpansion D) : Z.OrdinaryEndpointBudget κ₀ (2 * b) J tags 0 :=
    ⟨fun h => (Set.notMem_empty _ h).elim, fun _ _ h => (Set.notMem_empty _ h).elim⟩
  have hside m j (hj : j ≤ J) F tag :=
    (pred m P Q J F tags hδ hδε le_rfl hη hP hQ hDiff (hTag P) (hTag Q)
      none j (Nat.zero_le j) hj tag).2.2.1 X (.inl rfl)
  have hOrd j (hj : j ≤ J) F :
      Item5OrdinaryRow.mass (fun r => (X.addressRemainder j r.slot).cutoffMass F weight)
        κ b (infraredScale D.shell j) (infraredScale D.shell j) ≤ O := by
    simpa only [w, keep, Bool.false_eq_true, false_implies, ite_false] using (hside 0 j hj F false).1
  have hC j (hj : j ≤ J) m F :
      Env (item5RelativeOccurrenceRow (X.addressRemainder j)
        (D.item5PositiveAddressTransport.remainder X j m) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell j)) (C j m) := by
    simpa only [keep, Bool.false_eq_true, false_implies, ite_false, one_mul] using (hside m j hj F false).2
  obtain ⟨hδ₁, hsmall, hzδ, hU, hLam, _, _⟩ :=
    (pred 0 P Q J Item5Cutoff.empty tags hδ hδε le_rfl hη hP hQ hDiff (hTag P) (hTag Q)
      none 0 le_rfl (Nat.zero_le J) false).2.2.2
  let U := max 1 (B₀ + D.item5OrdinaryBranchLocalConstant b M)
  have hUδ : U * δ ≤ 1 := (mul_le_mul_of_nonneg_right (max_le_max_left 1 (le_max_left ..)) hδ).trans hU
  have hLamδ : c₁ / cΓ * (U * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (max_le_max_left 1 (le_max_left ..)) hδ) (div_nonneg h₁.le hΓ.le)).trans hLam
  have hBranch : c₁ / cΓ * ((B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hδ)
      (div_nonneg h₁.le hΓ.le)).trans hLamδ
  have hlamδ : c₁ / cΓ * δ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hδ (le_max_left 1 _))
      (div_nonneg h₁.le hΓ.le)).trans hLamδ
  have hbb : b ≤ 2 * b := by linarith
  have hb₀ := zero_le_one.trans hb
  have hA := P.ordinaryProductionPretrim_le_of_admissible_and_predecessor hP hκ.le hτ hspace hline
    hb hbb h₁ hΓ hδ hδ₁ hB₀ hsmall hzδ hdegree hBranch hOrd
  let A (j : ℕ) := if hj : j ≤ J then (hA j hj).choose else 0
  have hA₁ j (hj : j ≤ J) : A j < ⊤ := by simpa only [A, dite_eq_left hj] using (hA j hj).choose_spec.1
  have hA₂ j (hj : j ≤ J) (F : Item5Cutoff) : Item5OrdinaryRow.mass
      (fun r => (X.addressField j r.slot (X.addressRemainder j)).cutoffMass F (fun _ _ _ => 1))
      κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) ≤ A j := by
    simpa only [A, dite_eq_left hj] using (hA j hj).choose_spec.2 F
  let B (m : ℕ) := ∑ o ∈ Finset.range (m + 1), (S o + ST o)
  have hB m : 0 ≤ B m := Finset.sum_nonneg fun o _ => add_nonneg (hS o) (hST o)
  have hBS (m o : ℕ) (ho : o ≤ m) (tag : Bool) : (if tag then ST o else S o) ≤ B m := by
    have hh : S o + ST o ≤ B m := Finset.single_le_sum
      (f := fun k => S k + ST k) (fun k _ => add_nonneg (hS k) (hST k)) (Finset.mem_range.mpr (by omega))
    cases tag <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> linarith only [hh, hS o, hST o]
  choose W₀ _hW₀ first using fun m => sourceFieldRows_zero_env_of_admissible
    (Cend := Cend) hb h₁.le hΓ hM hρ hdegree m
  choose W₁ _hW₁ next using fun m => sourceFieldRows_positive_env_of_predecessors
    (D := D) (Cs := Cs) (M := M) hb h₁.le hΓ hM hCs (zero_le_one.trans hB₀) (hB m) hdegree m
  let W (j m : ℕ) := ENNReal.ofReal (if j = 0 then W₀ m else W₁ m * g j ^ (m + 1))
  have hW j (hj : j ≤ J) m F : Env (item5RelativeOccurrenceRow
      (fun p => X.addressFieldRows j p (X.addressRemainder j)) (X.fieldRowsTransport j m)
      F weight κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (W j m) := by
    cases j with
    | zero =>
      have h := first m P J F tags hκ.le hτ hspace hline hbb hδ hδ₁ le_rfl hlamδ hP (hTag P) false
      simpa only [W, ite_true, keep, Bool.false_eq_true, false_implies, ite_false, mul_one] using h
    | succ j =>
      have h := next m P j J F tags hj hκ.le hτ hline hδ le_rfl hsmall hzδ hP (hTag P)
        hUδ hLamδ (fun tag => (hside 0 (j + 1) hj F tag).1) (fun o ho tag => ?_) false
      · simpa only [W, Nat.succ_ne_zero, ite_false, keep, Bool.false_eq_true, false_implies,
          mul_one] using h
      · exact ((hside o (j + 1) hj F tag).2).of_le (fun _ _ => le_rfl)
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hBS m o ho tag) (by positivity)))
  let localCap (j : ℕ) :=
    (Fintype.card (Fin 2 → JetLeg) : ENNReal) * (3 * ENNReal.ofReal (b ^ 2 / 2 * (Cs * g j)))
  let L (j : ℕ) := 2 * C j 0 + (localCap j + W j 0)
  have hL j : L j < ⊤ := by
    apply ENNReal.add_lt_top.mpr
    refine ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, ENNReal.add_lt_top.mpr ⟨?_, ENNReal.ofReal_lt_top⟩⟩
    exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top)
  have hShell j (hj : j ≤ J) (hD : D.loc = .sine) (hj₀ : j ≠ 0) :
      ∃ c₁ cΓ R, Nonempty (SineBranchShellControl (X.paired j) κ (infraredScale D.shell j) c₁ cΓ R) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
    have hSmall : ‖(X.history (k + 1)).2‖ ≤ 1 / 96 :=
      (hP.2.2.2.2.2.2 (k + 1) hj).2.1.trans hsmall
    let ζ := 1 + (X.history (k + 1)).2
    have hζ : ζ ≠ 0 := by
      have h := norm_sub_le ζ (X.history (k + 1)).2
      rw [show ζ - (X.history (k + 1)).2 = 1 from add_sub_cancel_right .., norm_one] at h
      exact norm_ne_zero_iff.mp (by linarith only [h, hSmall])
    have hOld := (hP.2.2.2.2.2.2 (k + 1) hj).2.2.2.2
    have hPaired := D.item5ShellControl_rescale (k + 1)
      (D.item5ShellControl_positive_lowerRate k hκ.le (by linarith : κ ≤ κ₀) hOld) ζ hζ
    have hPair : X.paired (k + 1) = rescalePairing (P.oldPair (k + 1)) ζ := rfl
    exact ⟨‖ζ‖ * c₁, ‖ζ‖ * cΓ, M, by
      simpa only [KernelChart.item5ShellControl, hD, ← hPair] using hPaired⟩
  have hCarry j (hj : j ≤ J) :
      let A (p : Item5RemainderSlot) := X.addressField j p (X.addressRemainder j)
      let T : Item5RelativeOccurrenceTransport A := fun _ u r =>
        (X.translateField j u (X.translateRemainder u j) (r.atAnchor 0)).trans
          (Equiv.cast (congrArg (fun p => (A p).Ix) (r.atAnchor_eq_translate_zero u).symm))
      ∀ F, Env (item5RelativeOccurrenceRow A (T 0) F weight κ b
        (infraredScale D.shell j) (infraredScale D.shell (j + 1))) (L j) := by
    intro A T F
    have hζ := sine_inverse_le_two (X.history j).2 ((hP.2.2.2.2.2.2 j hj).2.1.trans hsmall)
    have hsource := (hP.2.2.2.2.2.2 j hj).2.2.2.1
    have h := X.addressField_production_env_of_predecessor_and_wick j 0 F τ (fun _ => True)
      hb₀ hζ hsource (hC j hj 0 F) (hW j hj 0 F)
    simpa only [L, localCap, and_true, ite_true] using h
  have hLimits := exhaust κ hκ hκrate b hb X τ hτ J (fun _ => O) A L C W
    (fun _ _ => ENNReal.ofReal_lt_top) hA₁ (fun j _ => hL j)
    (fun _ _ _ => ENNReal.ofReal_lt_top) (fun _ _ _ => ENNReal.ofReal_lt_top)
    hShell hOrd hA₂ hC hW hCarry
  have hSineAt j (hj : j ≤ J) :
      ∃ c₁' cΓ' R, D.loc = .sine → j ≠ 0 →
        Nonempty (SineBranchShellControl (X.paired j) κ (infraredScale D.shell j) c₁' cΓ' R) := by
    by_cases h : D.loc = .sine ∧ j ≠ 0
    · obtain ⟨a, b, r, h⟩ := hShell j hj h.1 h.2
      exact ⟨a, b, r, fun _ _ => h⟩
    · exact ⟨0, 0, 0, fun hD hj₀ => (h ⟨hD, hj₀⟩).elim⟩
  have hNorm j (hj : j ≤ J) :
      wickJoinedNormAt (X.ordinaryRemainder j) κ b (infraredScale D.shell j) < ⊤ :=
    (X.ordinaryRemainder_joinedNorm_le_of_cutoffMass_and_limits hValid j κ b τ hτ
      (hLimits j (hj.trans (Nat.le_succ J))).1 (hOrd j hj)).trans_lt ENNReal.ofReal_lt_top
  have hStart : SourceTranslation D.p X.initial ∧
      item5EndpointMass (Item5Expansion.positiveWords X.initial) κ b
        (infraredScale D.shell 0) ρ ≤ ENNReal.ofReal Cend := by
    refine ⟨hP.2.2.2.2.1, ?_⟩
    apply le_trans _ hP.2.2.2.2.2.1
    unfold item5EndpointMass
    apply ENNReal.tsum_le_tsum
    intro m
    apply mul_le_mul_right
    exact ENNReal.tsum_le_tsum fun n => item5JointSectorMass_mono _ (by linarith) hb₀ hbb
      (div_pos D.shell.dStar.property (by positivity)) n m
  refine ⟨hLimits, ?_, ?_, ?_⟩
  · intro j hj e v w
    obtain ⟨ho, hs⟩ := hLimits j (hj.trans (Nat.le_succ J))
    obtain ⟨c₁', cΓ', R, hSine⟩ := hSineAt j hj
    exact X.tendsto_bilinearObservation_of_predecessorEnvelopes hValid j hP.1 e v w hκ.le
      (zero_lt_one.trans_le hb) hρ hτ ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      ENNReal.ofReal_lt_top (fun _ => hStart) hSine ho hs (hNorm j hj) (hC j hj 0) (hW j hj 0)
  · intro j hj e K hK hMass
    obtain ⟨ho, hs⟩ := hLimits j (hj.trans (Nat.le_succ J))
    obtain ⟨c₁', cΓ', R, hSine⟩ := hSineAt j hj
    exact (X.tendsto_scalar_and_hasSum_of_occurrenceEnvelopes hValid j e hK hMass ho hs hκ.le
      (zero_lt_one.trans_le hb) hτ (fun hD hj₀ => (hSine hD hj₀).some) (hNorm j hj)
      (C j) (fun _ _ => ENNReal.ofReal_lt_top) (fun m _ => hC j hj m)).1
  · intro j hj hj₀ e
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
    have hActivity : (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ ≤ 1 :=
      (mul_le_mul_of_nonneg_right (le_max_right ..) hδ).trans hUδ
    exact P.exists_vacuumCutoffMass_positive_le_of_admissible k J hj e hκ.le
      (by linarith only [hspace, hκ.le, hτ]) hτ hb h₁ hΓ hM (zero_le_one.trans hB₀)
      hδ hδ₁ hsmall hzδ (hdegree.trans (by norm_num)) hBranch hActivity hP
      (C (k + 1)) (fun _ => ENNReal.ofReal_lt_top) (hOrd (k + 1) hj) (hC (k + 1) hj)

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
