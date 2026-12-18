-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBVacuumPinEngineering
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInheritedArity

/-! # Wick colour counts using the tested child cover -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- The scalar colour count reads the complete field labels at each
allocated child. For a sourced child its label sum uses the cover
propagated by the Wick step and the original ordered profile list. -/
@[expose] noncomputable def packet9AllocatedCoverLabelMass {r m : ℕ}
    (owner : Fin m → Fin r) (U : Fin r → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (κ b s : ℝ) (i : Fin r) (n : ℕ) (l : Fin (n + 2) → JetLeg) : ENNReal :=
  if i ∈ Set.range owner then
    if Even n then packet9TestedCoverLabelMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s l else 0
  else ordinary i n l

/-- Summing the allocated colour arrays returns the actual ordered
tests of each source subword in the Wick cover norm. -/
theorem packet9_tsum_allocatedCoverLabelMass {r m : ℕ}
    (owner : Fin m → Fin r) (U : Fin r → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (κ b s : ℝ) (i : Fin r) :
    (∑' n, ∑ l, packet9AllocatedCoverLabelMass owner U A ordinary κ b s i n l) =
      if i ∈ Set.range owner then
        packet9TestedPositiveCoverMass (U i)
          (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s
      else ∑' n, ∑ l, ordinary i n l := by
  by_cases h : i ∈ Set.range owner
  · simpa only [packet9AllocatedCoverLabelMass, ite_eq_left h] using
      packet9_tsum_testedCoverLabelMass (U i)
        (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s
  · simp only [packet9AllocatedCoverLabelMass, ite_eq_right h]

/-- The scalar colour and degree count at a fixed inherited allocation
costs a product of its tested child budgets. All canonical masks
remain on the full label arrays. -/
theorem packet9_vacuumInheritedColor_count_of_coverMass {r m : ℕ}
    (owner : Fin m → Fin (r + 1)) (U : Fin (r + 1) → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    {κ b s θ lam : ℝ} (hθ : 0 ≤ θ) (hlam : 0 ≤ lam) (hreserve : 4 * θ ≤ 1 / 2)
    (hb : 0 < b) (hs : 0 < s) (B : Fin (r + 1) → ENNReal) (hB : ∀ i, B i < ⊤)
    (hOrd : ∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i)
    (hTest : ∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s ≤ B i) :
    let M := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    (∑' d : SourceRGVacuumColorDatum (r + 1),
      ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
        ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2)) *
        ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M i (d.degree i) l else 0) ≤
      ENNReal.ofReal (lam ^ r * (1 / 2 : ℝ) ^ r) * ∏ i, B i := by
  intro M
  have hM (i : Fin (r + 1)) : (∑' n, ∑ l, M i n l) ≤ B i := by
    rw [packet9_tsum_allocatedCoverLabelMass]
    split_ifs with hi
    · exact hTest i hi
    · exact hOrd i hi
  refine (Item5VacuumRootedLabel.vacuumColor_count_le_of_normalizedSlices hθ hlam hreserve hb hs M
    (fun i => (hM i).trans_lt (hB i))).trans ?_
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hM i) _

/-- Counting a line or cofactor mark spends the stronger degree
reserve. The tested label masses come from the same cover norm as
in the inherited colour count. -/
theorem packet9_vacuumCovarianceColor_count_of_coverMass :
    ∃ C : ℝ, 0 < C ∧
    ∀ {r m : ℕ} (owner : Fin m → Fin (r + 1)) (U : Fin (r + 1) → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin (r + 1)) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    {κ b s θ lam : ℝ}, 0 ≤ θ → 0 ≤ lam → 4 * θ ≤ 1 / 4 → 0 < b → 0 < s →
    ∀ (B : Fin (r + 1) → ENNReal), (∀ i, B i < ⊤) →
    (∀ i ∉ Set.range owner, (∑' n, ∑ l, ordinary i n l) ≤ B i) →
    (∀ i ∈ Set.range owner, packet9TestedPositiveCoverMass (U i)
      (fun j => A (item5AllocationSlotsEquiv owner i j).val) κ b s ≤ B i) →
    let M := packet9AllocatedCoverLabelMass owner U A ordinary κ b s
    (∑' d : SourceRGVacuumColorDatum (r + 1),
      ENNReal.ofReal ((↑(r + (vacuumPairs d - r) ^ 2) : ℝ) *
        ((Nat.card (JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) : ℝ) /
          ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (d.degree i + 2))) *
      ∏ i, ∑ l, if jetKernelOneStepWordColorMask (d.color i) l then M i (d.degree i) l else 0) ≤
      ENNReal.ofReal (C * (lam ^ r * (1 / 2 : ℝ) ^ r)) * ∏ i, B i := by
  obtain ⟨C, hC, hcount⟩ := Item5VacuumRootedLabel.vacuumCovariance_count_le_of_normalizedSlices
  refine ⟨C, hC, ?_⟩
  intro r m owner U A ordinary κ b s θ lam hθ hlam hreserve hb hs B hB hOrd hTest M
  have hM (i : Fin (r + 1)) : (∑' n, ∑ l, M i n l) ≤ B i := by
    rw [packet9_tsum_allocatedCoverLabelMass]
    split_ifs with hi
    · exact hTest i hi
    · exact hOrd i hi
  refine (hcount hθ hlam hreserve hb hs M (fun i => (hM i).trans_lt (hB i))).trans ?_
  exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hM i) _

/-- When an allocation has two sourced children, each of its sourced
child masses is paid for by a strict subword. A separate decay factor
can be assigned to each child, including the one selected by a mark. -/
theorem packet9_merger_allocatedCoverLabelMass_prod_le
    {r m : ℕ} (owner : Fin m → Fin r) (U : Fin r → SourceWord → Raw)
    (A : Fin m → CoefficientRgEdge → ℂ)
    (ordinary : (i : Fin r) → (n : ℕ) → (Fin (n + 2) → JetLeg) → ENNReal)
    (κ b s : ℝ) (K : ℕ → ENNReal) (D : Fin r → ENNReal)
    (hLower : ∀ (i : Fin r) (q : ℕ) (slots : Fin q ↪ Fin m), 0 < q → q < m →
      packet9TestedPositiveCoverMass (U i) (A ∘ slots) κ b s ≤ K q * D i) :
    let n i := (item5AllocationSlots owner i).length
    let sourced := Finset.univ.filter fun i => i ∈ Set.range owner
    2 ≤ sourced.card →
    (∏ i, ∑' f, ∑ l, packet9AllocatedCoverLabelMass owner U A ordinary κ b s i f l) ≤
      (∏ i, if i ∈ sourced then K (n i) else ∑' f, ∑ l, ordinary i f l) *
        ∏ i ∈ sourced, D i := by
  intro n sourced hsplit
  have hn (i : Fin r) (hi : i ∈ sourced) : 0 < n i ∧ n i < m := by
    obtain ⟨j, hj⟩ := (Finset.mem_filter.mp hi).2
    have hpos : 0 < n i :=
      (Nat.zero_le _).trans_lt ((item5AllocationSlotsEquiv owner i).symm ⟨j, hj⟩).isLt
    have hsum : (∑ t, n t) = m := Item5BranchPlacementLabel.allocationLength_sum m r owner
    have hle : n i ≤ m := (Finset.single_le_sum (f := n)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum
    refine ⟨hpos, lt_of_le_of_ne hle fun hfull => ?_⟩
    have hs : sourced ⊆ {i} := by
      intro t ht
      rw [Finset.mem_singleton]
      by_contra hti
      obtain ⟨a, ha⟩ := (Finset.mem_filter.mp ht).2
      have hpos' : 0 < n t :=
        (Nat.zero_le _).trans_lt ((item5AllocationSlotsEquiv owner t).symm ⟨a, ha⟩).isLt
      exact (Nat.ne_of_gt hpos')
        (Item5BranchPlacementLabel.allocationLength_eq_zero_of_full owner hfull hti)
    have hcard := Finset.card_le_card hs
    rw [Finset.card_singleton] at hcard
    omega
  let C i := if i ∈ sourced then K (n i) else ∑' f, ∑ l, ordinary i f l
  let E i := if i ∈ sourced then D i else 1
  have hchild (i : Fin r) :
      (∑' f, ∑ l, packet9AllocatedCoverLabelMass owner U A ordinary κ b s i f l) ≤ C i * E i := by
    rw [packet9_tsum_allocatedCoverLabelMass]
    by_cases hi : i ∈ Set.range owner
    · have hmem : i ∈ sourced := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp only [C, E, hi, hmem, ite_true]
      let slots := (item5AllocationSlotsEquiv owner i).toEmbedding.trans
        (Function.Embedding.subtype fun j => owner j = i)
      exact hLower i (n i) slots (hn i hmem).1 (hn i hmem).2
    · have hmem : i ∉ sourced := fun h => hi (Finset.mem_filter.mp h).2
      simp only [C, E, hi, hmem, ite_false, mul_one, le_rfl]
  refine (Finset.prod_le_prod fun i _ => hchild i).trans_eq ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [E, sourced, Finset.mem_filter, Finset.mem_univ, true_and, Finset.prod_filter]

end TiltedIsing.Impl.RG.Weak51
end
