-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasDeletion
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Two independent complete overlap-gas copies
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. The probability envelope of a prescribed pair is
derived by independent deletion, before summing labels or histories.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier} {z : G.Carrier → NNReal} {L M : Set G.Carrier}

set_option backward.isDefEq.respectTransparency false in
/-- The actual two-independent-copy probability mass function. -/
def pairLaw (π : Law z L) (ρ : Law z M) : PMF (GasAllowedPair (G := G) L M) :=
  ⟨fun p => lawPMF π p.1 * lawPMF ρ p.2,by
    apply ENNReal.summable.hasSum_iff.mpr
    rw [ENNReal.tsum_prod']
    change (∑' a : GasAllowedFamily (G := G) L,
      ∑' b : GasAllowedFamily (G := G) M, lawPMF π a * lawPMF ρ b) = 1
    simp_rw [ENNReal.tsum_mul_left]
    simp only [(lawPMF π).tsum_coe,(lawPMF ρ).tsum_coe,mul_one]⟩

set_option backward.isDefEq.respectTransparency false in
theorem pairLaw_toReal (π : Law z L) (ρ : Law z M) (p : GasAllowedPair (G := G) L M) :
    (pairLaw π ρ p).toReal = pairProbability π ρ p := by
  change (lawPMF π p.1 * lawPMF ρ p.2).toReal =
    (lawPMF π p.1).toReal * (lawPMF ρ p.2).toReal
  exact ENNReal.toReal_mul

abbrev PairCollectionOccurrence (J K : Finset G.Carrier) :=
  {p : GasAllowedPair (G := G) L M // J ⊆ p.1.1.1 ∧ K ⊆ p.2.1.1}

/-- Separate the two prescribed-copy occurrences without losing labels. -/
def pairCollectionOccurrenceEquiv (J K : Finset G.Carrier) :
    PairCollectionOccurrence (G := G) (L := L) (M := M) J K ≃
      CollectionOccurrence (G := G) (L := L) J × CollectionOccurrence (G := G) (L := M) K where
  toFun p := (⟨p.1.1,p.2.1⟩,⟨p.1.2,p.2.2⟩)
  invFun p := ⟨(p.1.1,p.2.1),p.1.2,p.2.2⟩
  left_inv p := rfl
  right_inv p := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Independent deletion gives the full probability envelope of any
specified pair of finite complete component collections. -/
theorem pairDeletion_collection (π : Law z L) (ρ : Law z M) (J K : Finset G.Carrier) :
    (∑' p : PairCollectionOccurrence (G := G) (L := L) (M := M) J K, pairLaw π ρ p.1) ≤
      (∏ d ∈ J, (z d : ENNReal)) * ∏ d ∈ K, (z d : ENNReal) := by
  have he := (pairCollectionOccurrenceEquiv (G := G) (L := L) (M := M) J K).symm.tsum_eq
    (fun p => pairLaw π ρ p.1)
  rw [← he]
  change (∑' p : CollectionOccurrence (G := G) (L := L) J ×
      CollectionOccurrence (G := G) (L := M) K,
      lawPMF π p.1.1 * lawPMF ρ p.2.1) ≤ _
  rw [ENNReal.tsum_prod']
  change (∑' a : CollectionOccurrence (G := G) (L := L) J,
    ∑' b : CollectionOccurrence (G := G) (L := M) K, lawPMF π a.1 * lawPMF ρ b.1) ≤ _
  simp_rw [ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  exact mul_le_mul' (deletion_collection π J) (deletion_collection ρ K)

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
end
