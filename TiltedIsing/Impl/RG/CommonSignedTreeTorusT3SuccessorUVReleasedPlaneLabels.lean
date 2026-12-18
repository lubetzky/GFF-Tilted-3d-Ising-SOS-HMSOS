-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesOutputWindows
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
public import TiltedIsing.Impl.RG.TorusFirstStepImageLabelReduction
import Mathlib.Tactic

/-! # The original plane support and assignment of a released patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

/-- The absolute positions and the two physical colours determine a
unique ordered assignment in the native window, exactly when every
position is in its enumeration prefix. The window retains repeated
positions and distinguishes the two colours at a common position. -/
theorem physicalT3_planePatchLabels_existsUnique_iff {n d : ℕ}
    (sites : ℕ ≃ HexCoord) (a : Fin n → Fin 4) (x : Fin n → HexCoord) :
    (∃! label : Fin n → Fin (2 * d),
      firstTreeWindowOutput sites d ∘ label = initialEndpoint_originalTuple a (fun i => -x i)) ↔
    ∀ i, sites.symm (-x i) < d := by
  constructor
  · rintro ⟨label, hl, -⟩ i
    have hs := congrArg Prod.snd (congrFun hl i)
    by_cases h : (label i).val < d
    · have hi : sites (label i).val = -x i := by
        simpa only [Function.comp_apply, firstTreeWindowOutput, dite_eq_left h,
          initialEndpoint_originalTuple] using hs
      rwa [← hi, Equiv.symm_apply_apply]
    · have hi : sites ((label i).val - d) = -x i := by
        simpa only [Function.comp_apply, firstTreeWindowOutput, dite_eq_right h,
          initialEndpoint_originalTuple] using hs
      rw [← hi, Equiv.symm_apply_apply]
      have ht := (label i).isLt
      omega
  · intro hx
    let v := initialEndpoint_originalTuple a (fun i => -x i)
    let I := Finset.univ.image v
    have hp : FirstTreePhysicalSupport I := by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      change initialEndpoint_originalColor (a i) = 0 ∨ initialEndpoint_originalColor (a i) = 1
      have h : (a i).val % 2 < 2 := Nat.mod_lt _ (by decide)
      rcases (show (a i).val % 2 = 0 ∨ (a i).val % 2 = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    have hd : firstTreeSupportWindowSize sites I ≤ d := by
      apply Finset.sup_le
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact hx i
    have hv (i : Fin n) : v i ∈ firstTreeWindowSupport sites d := by
      have h := firstTreePhysicalSupport_subset_window sites I hp
        (Finset.mem_image_of_mem v (Finset.mem_univ i))
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      exact Finset.mem_image.mpr
        ⟨firstTreeOutputIndex (Fin.castLE hd) j, Finset.mem_univ _,
          (firstTreeWindowOutput_extend sites hd j).trans hj⟩
    choose label hlabel using fun i => Finset.mem_image.mp (hv i)
    refine ⟨label, funext fun i => (hlabel i).2, ?_⟩
    intro other ho
    funext i
    exact firstTreeWindowOutput_injective sites d ((congrFun ho i).trans (hlabel i).2.symm)

/-- On the original support fibre, all nonzero exterior assignments
are the bijections with the ordered query. This retains their
multiplicity even when the two slots released from the fast block
are permuted past the original four outputs. -/
theorem physicalT3_planePatchLabelSum_eq_bijections {n d t : ℕ}
    (sites : ℕ ≃ HexCoord) (v : Fin n → FieldOccurrence) (hv : Function.Injective v)
    (label : Fin n → Fin (2 * d)) (hl : firstTreeWindowOutput sites d ∘ label = v)
    (U : {U : Finset (Fin (2 * d)) //
      U.image (firstTreeWindowOutput sites d) = Finset.univ.image v})
    (G : (Fin t → Fin (2 * d)) → ℂ)
    (hG : ∀ z, (Grassmann.monomialBasis d).coord U.val
      (ExteriorAlgebra.ιMulti ℂ t (fun j => Pi.single (z j) 1)) = 0 → G z = 0) :
    U.val = Finset.univ.image label ∧
      (∑ z, G z) = ∑ σ : Fin t ≃ Fin n, G (label ∘ σ) := by
  have hlift : Function.Injective label := by
    apply Function.Injective.of_comp (f := firstTreeWindowOutput sites d)
    rw [hl]
    exact hv
  have hU : U.val = Finset.univ.image label := by
    apply Finset.image_injective (firstTreeWindowOutput_injective sites d)
    rw [U.property, Finset.image_image, hl]
  refine ⟨hU, sum_labels_eq_sum_perm label hlift G ?_⟩
  simpa only [hU] using hG

/-- Expose the native label multiplicities of a fixed compatible
plane BBF history. The receiving test may depend on the labelled
assignment, so the reindexing preserves any independent sample mask
and its signed complement at that address. -/
theorem physicalT3_planePatchBBFLabelSum_eq_bijections
    {V : Type*} [Fintype V] [LinearOrder V] {q n d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t)) (C : Matrix (Fin q) (Fin q) ℂ)
    (emit : Fin t → Grassmann.GeneratorSpace d)
    (S : Finset (ForestPair V)) (h : ContractionHistory q S.toList.length)
    (sites : ℕ ≃ HexCoord) (v : Fin n → FieldOccurrence) (hv : Function.Injective v)
    (label : Fin n → Fin (2 * d)) (hl : firstTreeWindowOutput sites d ∘ label = v)
    (U : {U : Finset (Fin (2 * d)) //
      U.image (firstTreeWindowOutput sites d) = Finset.univ.image v})
    (test : (Fin t → Fin (2 * d)) → ℂ) :
    let row (assignment : Fin t → Fin (2 * d)) :=
      test assignment * torusFirstStepBBFCoordinateSummand a C emit U.val S h assignment
    (∑ z, row z) = ∑ σ : Fin t ≃ Fin n, row (label ∘ σ) := by
  intro row
  refine (physicalT3_planePatchLabelSum_eq_bijections sites v hv label hl U row ?_).2
  intro assignment hcoord
  change test assignment * torusFirstStepBBFCoordinateSummand a C emit U.val S h assignment = 0
  rw [torusFirstStepBBFCoordinateSummand_eq_zero_of_coord a C emit U.val S h assignment hcoord,
    mul_zero]

end TiltedIsing.Impl.RG.Packet3
