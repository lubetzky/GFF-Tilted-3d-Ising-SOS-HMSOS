-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityTV
public import TiltedIsing.Impl.Sos.InteractingWitnessTailStatement

/-! # Averaging the reference-only SOS locality error
Proposition 6.18 [`prop:sos-conditional-locality`]; the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The weights are the actual
physical SOS matching-fiber partitions, and the sole conditional input
is precisely the stated interacting witness tail.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Interface.QuotientBudget Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance annealedMatchingFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _

/-- Expectation under the actual physical diagonal SOS image law.
The common rooting multiplicity cancels in this ratio. -/
def sosImageExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (f : RootingVolumeTorusTiling n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' M,physicalSosMatchingPartition β M*f M) /
    ∑' M : RootingVolumeTorusTiling n Θ₁ Θ₂,physicalSosMatchingPartition β M

/-- Physical fiber partition weights are nonnegative on their whole carrier. -/
theorem sosImageWeight_nonneg (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) : 0 ≤ physicalSosMatchingPartition β M := by
  exact tsum_nonneg fun _ => Real.exp_nonneg _

/-- A witness through a triangle is nonempty, so the size-zero event
already implies the size-one event. -/
theorem sosReferenceWitnessEvent_max_one {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} {s : ℕ} {edges}
    (h : sosReferenceWitnessEvent β n Θ₁ Θ₂ x s edges) :
    sosReferenceWitnessEvent β n Θ₁ Θ₂ x (max 1 s) edges := by
  obtain ⟨W,hW,hthrough,hs,hsub⟩ := h
  obtain ⟨e,he,hx⟩ := hthrough
  exact ⟨W,hW,⟨e,he,hx⟩,max_le (Finset.card_pos.mpr ⟨e,he⟩) hs,hsub⟩

/-- Summing the actual image probabilities gives exactly the averaged
reference-indicator term, with no independent-reference substitution. -/
theorem sosImageExpectation_referenceError (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ) :
    sosImageExpectation β (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
      sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet) =
      ∑ x ∈ A,sosInteractingWitnessProbability β n Θ₁ Θ₂ x
        ⌈historyRadius β*r/1024000⌉₊ := by
  unfold sosImageExpectation sosLocalityReferenceError sosInteractingWitnessProbability
  simp only [tsum_fintype,Finset.mul_sum,referenceIndicator,mul_ite,mul_one,mul_zero]
  rw [← Finset.sum_div]
  congr 1
  exact Finset.sum_comm

/-- The exact interacting witness tail bounds the averaged locality
reference error, uniformly in roots and all distances, including size zero. -/
theorem sosConditionalLocality_annealedReference_of_interactingWitnessTail
    (hTail : SosInteractingWitnessTailStatement) :
    ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
        ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ),
        sosImageExpectation β (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
          sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet) ≤
          C*A.card*Real.exp (-c*historyRadius β*r) := by
  intro K hK
  obtain ⟨C,c,β₀,hC,hc,hTailK⟩ := hTail K hK
  refine ⟨C,c/1024000,max β₀ 1,hC,by positivity,?_⟩
  intro β hβ
  have hβlarge : β₀ ≤ β := (le_max_left β₀ 1).trans hβ
  have hβpos : 0 < β := lt_of_lt_of_le (by norm_num) ((le_max_right β₀ 1).trans hβ)
  obtain ⟨N,hN⟩ := hTailK β hβlarge
  refine ⟨N,?_⟩
  intro n Θ₁ Θ₂ hn hslope A r
  rw [sosImageExpectation_referenceError]
  have hpoint (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
      sosInteractingWitnessProbability β n Θ₁ Θ₂ x ⌈historyRadius β*r/1024000⌉₊ ≤
        C*Real.exp (-(c/1024000)*historyRadius β*r) := by
    let s := ⌈historyRadius β*r/1024000⌉₊
    have hmono : sosInteractingWitnessProbability β n Θ₁ Θ₂ x s ≤
        sosInteractingWitnessProbability β n Θ₁ Θ₂ x (max 1 s) := by
      unfold sosInteractingWitnessProbability
      apply div_le_div_of_nonneg_right _ (sosInteractingWitnessPartition_pos β hβpos n Θ₁ Θ₂).le
      simp only [tsum_fintype]
      apply Finset.sum_le_sum
      intro M hM
      by_cases he : sosReferenceWitnessEvent β n Θ₁ Θ₂ x s M.1.subgraph.edgeSet
      · simp only [he,sosReferenceWitnessEvent_max_one he,ite_true,le_refl]
      · simp only [he,ite_false]
        split_ifs
        · exact sosImageWeight_nonneg β M
        · exact le_rfl
    apply hmono.trans
    apply (hN n Θ₁ Θ₂ hn hslope x (max 1 s) (le_max_left _ _)).trans
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hs : historyRadius β*r/1024000 ≤ (s:ℝ) := Nat.le_ceil _
    have hsmax : (s:ℝ) ≤ (max 1 s:ℕ) := by exact_mod_cast le_max_right 1 s
    have hmax := le_max_left ((max 1 s:ℕ):ℝ) (historyBudget β)
    nlinarith
  calc
    _ ≤ ∑ x ∈ A,C*Real.exp (-(c/1024000)*historyRadius β*r) := Finset.sum_le_sum fun x _ => hpoint x
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul]; ring

end
end TiltedIsing.Impl.Sos
end

/-!
## Statement

Lean statement, verbatim:

```lean
theorem sosConditionalLocality_annealedReference_of_interactingWitnessTail
    (hTail : SosInteractingWitnessTailStatement) :
    ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧
      ∀ β : ℝ, β₀ ≤ β → ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) →
        ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
        ∀ (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) (r : ℝ),
        sosImageExpectation β (fun M : RootingVolumeTorusTiling n Θ₁ Θ₂ =>
          sosLocalityReferenceError β n Θ₁ Θ₂ A r M.1.subgraph.edgeSet) ≤
          C*A.card*Real.exp (-c*historyRadius β*r)
```

See the proof of Proposition 6.18 [`prop:sos-conditional-locality`]: the reference-error average uses the actual physical matching partitions; the only condition is the exact interacting witness tail. Size zero is reduced to size one from the witness through its root. This supporting theorem does not assert the tail itself.

For the complete parent source-clause map, see `ConditionalLocalityNode.lean`.
-/
