-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.OverlapGasLaws

/-! # Deletion envelopes for complete overlap-gas collections
the proof of Proposition 6.18 [`prop:sos-conditional-locality`]. Delete a prescribed finite set of full component types
inside the same allowed family; this retains every internal decoration.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos.Overlap.TypeGas
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : GasTypeCarrier} {z : G.Carrier → NNReal} {L : Set G.Carrier}

abbrev CollectionOccurrence (J : Finset G.Carrier) :=
  {F : GasAllowedFamily (G := G) L // J ⊆ F.1.1}

/-- Delete the prescribed full component types in the same allowed gas. -/
def deleteCollection (J : Finset G.Carrier)
    (F : CollectionOccurrence (G := G) (L := L) J) : GasAllowedFamily (G := G) L :=
  ⟨⟨F.1.1.1 \ J,F.1.1.2.mono (by intro E hE; exact (Finset.mem_sdiff.mp hE).1)⟩,
    fun E hE => F.1.2 (Finset.mem_sdiff.mp hE).1⟩

theorem deleteCollection_injective (J : Finset G.Carrier) :
    Function.Injective (deleteCollection (G := G) (L := L) J) := by
  intro F H he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have hd := congrArg (fun F : GasAllowedFamily (G := G) L => F.1.1) he
  change F.1.1.1 \ J = H.1.1.1 \ J at hd
  calc
    F.1.1.1 = J ∪ (F.1.1.1 \ J) := (Finset.union_sdiff_of_subset F.2).symm
    _ = J ∪ (H.1.1.1 \ J) := congrArg (J ∪ ·) hd
    _ = H.1.1.1 := Finset.union_sdiff_of_subset H.2

theorem deleteCollection_weight (J : Finset G.Carrier)
    (F : CollectionOccurrence (G := G) (L := L) J) :
    familyWeight G z F.1.1 = (∏ d ∈ J, (z d : ENNReal)) *
      familyWeight G z (deleteCollection J F).1 := by
  unfold familyWeight deleteCollection
  exact (Finset.prod_sdiff F.2).symm.trans (mul_comm _ _)

/-- The actual probability that every full prescribed component occurs
is bounded by the product of its physical activities. -/
theorem deletion_collection (π : Law z L) (J : Finset G.Carrier) :
    (∑' F : CollectionOccurrence (G := G) (L := L) J, lawPMF π F.1) ≤
      ∏ d ∈ J, (z d : ENNReal) := by
  have hw : (∑' F : CollectionOccurrence (G := G) (L := L) J,
      familyWeight G z F.1.1) ≤ (∏ d ∈ J, (z d : ENNReal)) * partition z L := by
    calc
      _ = (∏ d ∈ J, (z d : ENNReal)) *
          ∑' F : CollectionOccurrence (G := G) (L := L) J,
            familyWeight G z (deleteCollection J F).1 := by
        simp only [deleteCollection_weight J,ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective
        (deleteCollection_injective J) (fun F => familyWeight G z F.1))
  calc
    _ = (∑' F : CollectionOccurrence (G := G) (L := L) J,
        familyWeight G z F.1.1) * (partition z L)⁻¹ := by
      simp only [lawPMF_apply,ENNReal.tsum_mul_right]
    _ ≤ ((∏ d ∈ J, (z d : ENNReal)) * partition z L) * (partition z L)⁻¹ :=
      mul_le_mul' hw le_rfl
    _ = _ := by
      rw [mul_assoc,ENNReal.mul_inv_cancel (partition_ne_zero z L) π.partition_ne_top,mul_one]

end
end TiltedIsing.Impl.Sos.Overlap.TypeGas
end
