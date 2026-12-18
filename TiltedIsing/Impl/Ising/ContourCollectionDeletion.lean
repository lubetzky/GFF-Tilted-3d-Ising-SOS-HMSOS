-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourSwitchLaws
import Mathlib.Tactic

/-! # Deletion of a prescribed contour collection

The collection version of the state-deletion injection, for the
relation-parametric Ising carrier. The proof of Proposition 6.25 [`prop:ising-contour-kernel`] applies it separately
to the two colors of a specified simple alternating path.
-/

@[expose] public section
namespace TiltedIsing.Impl.Ising.ContourGas
noncomputable section
attribute [local instance] Classical.propDecidable
variable {G : ContourGasCarrier} {z : G.Carrier → NNReal} {L : Set G.Carrier}

/-- Compatible gas samples containing every prescribed contour type. -/
abbrev CollectionOccurrence (J : Finset G.Carrier) :=
  {F : GasAllowedFamily (G := G) L // J ⊆ F.val.val}

/-- Remove the entire prescribed contour collection. -/
def deleteCollection (J : Finset G.Carrier)
    (F : CollectionOccurrence (G := G) (L := L) J) : GasAllowedFamily (G := G) L :=
  ⟨⟨F.val.val.val \ J, F.val.val.property.mono (by
    intro E hE; exact (Finset.mem_sdiff.mp hE).1)⟩,
    fun E hE => F.val.property (Finset.mem_sdiff.mp hE).1⟩

/-- Reinserting the prescribed collection recovers the sample. -/
theorem deleteCollection_injective (J : Finset G.Carrier) :
    Function.Injective (deleteCollection (G := G) (L := L) J) := by
  intro F H he
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  have hd := congrArg (fun X : GasAllowedFamily (G := G) L => X.val.val) he
  change F.val.val.val \ J = H.val.val.val \ J at hd
  calc
    F.val.val.val = J ∪ F.val.val.val \ J := (Finset.union_sdiff_of_subset F.property).symm
    _ = J ∪ H.val.val.val \ J := congrArg (J ∪ ·) hd
    _ = H.val.val.val := Finset.union_sdiff_of_subset H.property

/-- Product activities factor exactly under collection deletion. -/
theorem deleteCollection_weight (J : Finset G.Carrier)
    (F : CollectionOccurrence (G := G) (L := L) J) :
    familyWeight G z F.val.val = (∏ γ ∈ J, (z γ : ENNReal)) *
      familyWeight G z (deleteCollection J F).val := by
  exact (Finset.prod_sdiff F.property).symm.trans (mul_comm _ _)

/-- A prescribed contour collection costs at most the product of its
activities, before combining the two independent colors (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem collectionDeletion (π : Law z L) (J : Finset G.Carrier) :
    (∑' F : CollectionOccurrence (G := G) (L := L) J, lawPMF π F.val) ≤
      ∏ γ ∈ J, (z γ : ENNReal) := by
  have hw : (∑' F : CollectionOccurrence (G := G) (L := L) J,
      familyWeight G z F.val.val) ≤ (∏ γ ∈ J, (z γ : ENNReal)) * partition z L := by
    calc
      _ = (∏ γ ∈ J, (z γ : ENNReal)) *
          ∑' F : CollectionOccurrence (G := G) (L := L) J,
            familyWeight G z (deleteCollection J F).val := by
        simp only [deleteCollection_weight J, ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.tsum_comp_le_tsum_of_injective
        (deleteCollection_injective J) (fun F => familyWeight G z F.val))
  calc
    _ = (∑' F : CollectionOccurrence (G := G) (L := L) J,
        familyWeight G z F.val.val) * (partition z L)⁻¹ := by
      simp only [lawPMF_apply, ENNReal.tsum_mul_right]
    _ ≤ ((∏ γ ∈ J, (z γ : ENNReal)) * partition z L) * (partition z L)⁻¹ :=
      mul_le_mul' hw le_rfl
    _ = _ := by
      rw [mul_assoc, ENNReal.mul_inv_cancel (partition_ne_zero z L) π.partition_ne_top, mul_one]

/-- Independence and deletion bound a specified two-color prescription by
its full product activity (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem coloredCollectionDeletion {M : Set G.Carrier} (π : Law z L) (ρ : Law z M)
    (J K : Finset G.Carrier) :
    (∑' F : CollectionOccurrence (G := G) (L := L) J,
      ∑' H : CollectionOccurrence (G := G) (L := M) K,
        lawPMF π F.val * lawPMF ρ H.val) ≤
      (∏ γ ∈ J, (z γ : ENNReal)) * (∏ γ ∈ K, (z γ : ENNReal)) := by
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  exact mul_le_mul' (collectionDeletion π J) (collectionDeletion ρ K)

/-- Finite allowed contour families have a finite normalizer automatically. -/
theorem finitePartition_ne_top (z : G.Carrier → NNReal) (C : Finset G.Carrier) :
    partition z (C : Set G.Carrier) ≠ ⊤ := by
  let f : GasAllowedFamily (G := G) (C : Set G.Carrier) → C.powerset := fun F =>
    ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have hf : Function.Injective f := by
    intro F H he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun X : C.powerset => X.val) he
  haveI : Finite (GasAllowedFamily (G := G) (C : Set G.Carrier)) := Finite.of_injective f hf
  letI : Fintype (GasAllowedFamily (G := G) (C : Set G.Carrier)) := Fintype.ofFinite _
  unfold partition
  rw [tsum_fintype]
  apply ENNReal.sum_ne_top.mpr
  intro F hF
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.coe_ne_top

/-- The actual normalized finite contour gas, with no normalizer premise. -/
theorem finiteLaw (z : G.Carrier → NNReal) (C : Finset G.Carrier) :
    Law z (C : Set G.Carrier) := ⟨finitePartition_ne_top z C⟩

end
end TiltedIsing.Impl.Ising.ContourGas
end
