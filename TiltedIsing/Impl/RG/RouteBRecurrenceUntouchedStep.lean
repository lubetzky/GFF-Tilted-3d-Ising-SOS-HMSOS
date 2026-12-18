-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedProducts
public import TiltedIsing.Impl.RG.RouteBRecurrenceUntouchedWick

import Mathlib.Tactic

/-! # The untouched branch from the unmarked subword caps -/

public section

open Classical TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Reference.Packet7R1
open Item5BranchPlacementLabel
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51

section

variable {D : KernelChart} (Y P : Item5PrescribedExpansion D) (J l j p : ℕ) (hj : j + 1 = J + l)
    (first second : CoefficientRgEdge) (rest : List CoefficientRgEdge)
    (A : Fin (rest.length + 2) → CoefficientRgEdge → ℂ) (F : Item5Cutoff)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i, Fin (d.family.words i).length)
    {κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ E ET S ST δ a₀ θ : ℝ}
    (hCommon : Item5PrescribedExpansion.Item5CommonPredecessorBounds
      D κWide ρ Cend Cz Cs c₁ cΓ M κ τ b ε B₀ 0 E ET S ST)
    (hP : P.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hY : Y.Admissible κWide (2 * b) ρ Cend Cz Cs c₁ cΓ M δ 0 (j + 1))
    (hD : P.DifferenceBudget Y κWide (2 * b) ρ c₁ cΓ M 0 a₀ (fun i => a₀ * decay (1 / 32) ^ i) (j + 1))
    (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hB₀ : 0 ≤ B₀)
    (hκ : 0 ≤ κ) (hb : 1 ≤ b) (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    {c₁' cΓ' : ℝ} (h₁ : 0 < c₁') (hΓ : 0 < cΓ')
    (hRate : (κ + τ) * Real.sqrt (Real.sqrt 2) ≤ θ * κWide)
    (hWide : 0 ≤ κWide) (hθ : 0 ≤ θ) (hθ₂ : 2 * θ ≤ 1 / 4)
    (side : ℕ → ℝ) (K L₀ C N : ℝ)
    (hK : 1 ≤ K) (hL : 0 ≤ L₀) (hC : 0 ≤ C)
    (hside : ∀ q, 0 ≤ side q) (hLower : ∀ q < rest.length + 1, side q + L₀ ≤ K)
    (hA : ∀ a, Summable (fun e => ‖A a e‖) ∧ (∑' e, ‖A a e‖) ≤ N)

include first second hj pivot hCommon hP hY hD hδ hδε hB₀ hκ hb hτ hM h₁ hΓ hRate hWide hθ hθ₂ hK hL hC hside hLower hA

/-- The untouched branch uses the incoming unmarked cap on its
full-word child. Strict source allocations use only the lower caps. -/
theorem packet9_untouchedWickBranch_le_of_subwordCaps :
    let X := match p with
      | 0 => P.toPrimitive
      | n + 1 => P.toPrimitive.replaceBefore Y.toPrimitive (min n (j + 2))
    let ζ := 1 + (X.history (j + 1)).2
    let s := infraredScale D.shell (j + 1)
    let δo := (B₀ + D.item5OrdinaryBranchLocalConstant b M) * δ
    let w q := packet9RouteBSubwordWeight D.shell θ J q (some 0) * decay (1 / 4) ^ l
    let capAt q := ENNReal.ofReal (w q * side q)
    let n := rest.length + 2
    let lam := c₁' / cΓ'
    (∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C) →
    D.item5ShellControl (j + 1) (X.paired (j + 1)) κWide c₁' cΓ' M →
    (ζ ≠ 0 ∧ ‖ζ‖ ≤ 2 ∧ 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (cΓ' / ‖ζ‖) / b) ≤ 1) →
    δo ≤ 1 → lam * δo ≤ 1 →
    2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N) ≤ L₀ * decay (1 / 4) ^ l →
    (∀ q (slots : Fin (q + 1) ↪o Fin n),
      packet9RouteBTailIncomingMass Y P (A ∘ slots) F κ b τ (j + 1) (some p) ≤ capAt q) →
    packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel D F τ (fun _ => True)
      (X.unchangedWickAddresses (j + 1) false)) A κ b (s / 2) ≤
      capAt (n - 1) * ENNReal.ofReal (lam * δo / 2) +
        ENNReal.ofReal ((2 : ℝ) ^ ((n : ℝ) - 2) * (max 1 (cΓ' / c₁')) ^ n) *
          (ENNReal.ofReal (w (n - 1) * K ^ n) *
            (ENNReal.ofReal ((max 1 lam) ^ (n + 1)) *
              ∑' r : ℕ, ENNReal.ofReal (((r : ℝ) + 2) ^ (n + 2) * (1 / 2 : ℝ) ^ r))) := by
  intro X ζ s δo w capAt n lam hΓs hpair hz hδo hlam hLocal hIn
  let H : Hist (j + 1) := fun i => X.history i.val
  let U := packet9SourcedCutoffInput (D := D) H (X.source (j + 1)) F τ (fun _ => True)
    (X.addressRemainder (j + 1))
  let T r (owner : Fin n → Fin (r + 2)) i := packet9TestedPositiveCoverMass U
    (fun a => A (item5AllocationSlotsEquiv owner i a).val) κ b s
  let O r (k i : Fin (r + 2)) := inheritedEmptyChildBudget X X j F κ τ b (M * s) (fun _ => True) k i
  let B r (owner : Fin n → Fin (r + 2)) :=
    ∏ i, if i ∈ Set.range owner then T r owner i else O r (owner 0) i
  have hb₀ : 0 ≤ b := zero_le_one.trans hb
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hθ' : θ ≤ 1 := by linarith only [hθ₂]
  have hδo₀ : 0 ≤ δo :=
    mul_nonneg (add_nonneg hB₀ (D.item5OrdinaryBranchLocalConstant_nonneg b M)) hδ
  have hw q : 0 ≤ w q := by
    unfold w packet9RouteBSubwordWeight
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, mul_one]
    have hsJ : 0 < infraredScale D.shell J := div_pos D.shell.dStar.property (by positivity)
    exact mul_nonneg (Real.rpow_nonneg hsJ.le _) (pow_nonneg (decay_pos _).le _)
  have hzh : 1 + KernelChart.z H = ζ := rfl
  have hOrd r (k i : Fin (r + 2)) (hi : i ≠ k) : O r k i ≤ ENNReal.ofReal δo :=
    packet9_untouchedOrdinaryChild_le_of_commonPredecessors k i hi hCommon P Y j p F
      hδ hδε hb hM hB₀ hP hY hD
  have hO r (k i : Fin (r + 2)) (hi : i ≠ k) : O r k i < ⊤ :=
    (hOrd r k i hi).trans_lt ENNReal.ofReal_lt_top
  have hAll r (owner : Fin n → Fin (r + 2)) i (hi : i ∈ Set.range owner) :
      T r owner i ≤ capAt ((item5AllocationSlots owner i).length - 1) +
        if (item5AllocationSlots owner i).length - 1 = 0 then
          ENNReal.ofReal (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) else 0 := by
    refine packet9_untouchedAllocatedSource_le_of_subwordCaps Y P j p F A owner i hi hκ hb₀ hC capAt
      hA hIn ?_ ?_
    · change ∀ e v w, ‖X.source (j + 1) e v w‖ ≤ C
      exact hΓs
    · change ‖1 + KernelChart.z H‖ ≤ 2
      rw [hzh]
      exact hz.2.1
  have hT r (owner : Fin n → Fin (r + 2)) i (hi : i ∈ Set.range owner) : T r owner i < ⊤ := by
    refine (hAll r owner i hi).trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ?_⟩)
    split
    · exact ENNReal.ofReal_lt_top
    · exact ENNReal.zero_lt_top
  have hO' r (k i : Fin (r + 2)) (hi : i ≠ k) :=
    packet9_inheritedOrdinaryMasses_lt_top_of_emptyBudget X X j F κ τ b M k i (hO r k i hi)
  have hW := packet9_testedUntouchedBranch_le_of_childActivities X j pivot A F first (second :: rest) rfl
    hκ (zero_lt_one.trans_le hb) hτ hRate hWide hθ hθ' h₁ hΓ hM
    hpair
    (by change 1 + KernelChart.z H ≠ 0; rw [hzh]; exact hz.1)
    (by
      change 1 / Real.sqrt (2 * ‖1 + KernelChart.z H‖) +
        4 * (Real.sqrt (cΓ' / ‖1 + KernelChart.z H‖) / b) ≤ 1
      rw [hzh]
      exact hz.2.2)
    (fun r k i hi => (hO' r k i hi).1) (fun r k i hi => (hO' r k i hi).2) hT hO
  have hn : n - 1 = rest.length + 1 := by unfold n; omega
  have hFull r (owner : Fin n → Fin (r + 2)) (hfull : (item5AllocationSlots owner (owner 0)).length = n) :
      B r owner ≤ capAt (n - 1) * ENNReal.ofReal δo ^ (r + 1) := by
    refine packet9_untouchedFullProduct_le owner (T r owner) (O r (owner 0)) _ _ hfull ?_
      (hOrd r (owner 0))
    have hh := hAll r owner (owner 0) ⟨0, rfl⟩
    rw [hfull, ite_eq_right (by omega : n - 1 ≠ 0), add_zero] at hh
    exact hh
  have hLocal' :
      ENNReal.ofReal (2 * ((Fintype.card (Fin 2 → JetLeg) : ℝ) * b ^ 2 * s * C * N)) ≤
      ENNReal.ofReal (w 0 * L₀) := by
    apply ENNReal.ofReal_le_ofReal
    have he : w 0 = decay (1 / 4) ^ l := by simp [w, packet9RouteBSubwordWeight]
    rw [he, mul_comm _ L₀]
    exact hLocal
  have hStrict r (owner : Fin n → Fin (r + 2))
      (hstrict : ∀ i, (item5AllocationSlots owner i).length < n) :
      let a := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
        i.val ∈ Set.range owner)).card
      ENNReal.ofReal (s ^ (-(2 * θ * (a : ℝ)))) * B r owner ≤
        ENNReal.ofReal (w (n - 1) * K ^ n) *
          ENNReal.ofReal (δo ^ inheritedOrdinaryCount owner (owner 0) (owner 0)) := by
    have hbound i (hi : i ∈ Set.range owner) :
        let q := (item5AllocationSlots owner i).length - 1
        T r owner i ≤ ENNReal.ofReal (w q * K) := by
      intro q
      have hq : q < rest.length + 1 := by
        have h := hstrict i
        unfold q n at *
        omega
      have ht := hAll r owner i hi
      change _ ≤ capAt q + (if q = 0 then _ else _) at ht
      change _ ≤ ENNReal.ofReal (w q * K)
      refine ht.trans ?_
      by_cases hzero : q = 0
      · rw [hzero, ite_eq_left rfl]
        refine (add_le_add le_rfl hLocal').trans ?_
        change ENNReal.ofReal (w 0 * side 0) + ENNReal.ofReal (w 0 * L₀) ≤ _
        rw [← ENNReal.ofReal_add (mul_nonneg (hw 0) (hside 0)) (mul_nonneg (hw 0) hL), ← mul_add]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hLower 0 (hzero ▸ hq)) (hw 0))
      · rw [ite_eq_right (show (item5AllocationSlots owner i).length - 1 ≠ 0 from hzero), add_zero]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right hL).trans (hLower q hq)) (hw q))
    have hp := packet9_untouchedStrictProduct_le D.shell J l owner hθ₂ hK hδo₀
      (T r owner) (O r (owner 0))
      (fun i hi => hbound i (Finset.mem_filter.mp hi).2)
      (fun i hi => hOrd r (owner 0) i (fun he => hi (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨0, he.symm⟩⟩)))
    simpa only [← hj, w, s, hn, B, n] using hp
  have hArity := packet9_untouchedAritySeries_le_of_products first (second :: rest) s c₁' cΓ' θ δo
    (capAt (n - 1)) (ENNReal.ofReal (w (n - 1) * K ^ n)) hs h₁ hΓ hθ hθ' hδo₀ hδo hlam B hFull hStrict
  refine hW.trans (le_trans (le_of_eq ?_) hArity)
  refine tsum_congr fun r => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun owner _ => ?_
  let a := (Finset.univ.filter (fun i : {i : Fin (r + 2) // i ≠ owner 0} =>
    i.val ∈ Set.range owner)).card
  let pin := (2 : ℝ) ^ ((n : ℝ) - 2) * (cΓ' / c₁') ^ ((1 - θ) * (a : ℝ)) *
    s ^ (-(2 * θ * (a : ℝ)))
  let alloc := item5InheritedAllocationFactor (first :: second :: rest) owner
  let arity := ENNReal.ofReal
    (4 / (((r + 2 : ℕ) : ℝ) * (r + 1)) * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 2))
  change (ENNReal.ofReal pin * (ENNReal.ofReal alloc * arity)) * B r owner =
    arity * (ENNReal.ofReal (pin * alloc) * B r owner)
  have hp : 0 ≤ pin := by unfold pin; positivity
  rw [ENNReal.ofReal_mul hp]
  ac_rfl

end

end TiltedIsing.Impl.RG.Weak51
end
