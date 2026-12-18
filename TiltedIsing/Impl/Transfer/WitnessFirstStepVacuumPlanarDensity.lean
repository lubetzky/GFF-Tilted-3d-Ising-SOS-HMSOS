-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumProjection
public import TiltedIsing.Impl.RG.BulkFirstStepKernelTranslation
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSignedNorm
import TiltedIsing.Impl.RG.BulkFirstStepZeroSource
import Mathlib.Tactic

/-! # Translation of the rooted planar ultraviolet vacuum terms -/

public section

namespace TiltedIsing.Impl.Transfer

open Classical RG Lozenge

private theorem vacuumOrderingSign_empty [LinearOrder FieldOccurrence]
    (v : Fin 0 → FieldOccurrence) : initialEndpoint_orderingSign v = 1 := by
  have hb : initialEndpoint_exteriorBasis (∅ : Finset FieldOccurrence) = 1 := by
    rw [initialEndpoint_exteriorBasis,
      ExteriorAlgebra.basis_apply_ofCard _ (rfl : (∅ : Finset FieldOccurrence).card = 0),
      ExteriorAlgebra.ιMulti_family]
    exact ExteriorAlgebra.ιMulti_zero_apply _
  simp [initialEndpoint_orderingSign, initialEndpoint_word, ExteriorAlgebra.ιMulti_zero_apply, ← hb]

private theorem vacuumSupportSign_empty [LinearOrder FieldOccurrence]
    (sites : ℕ ≃ HexCoord) : initialEndpoint_supportSign sites ∅ = 1 := by
  have h (n : ℕ) : firstTreeWindowLabels sites n (∅ : Finset FieldOccurrence) = ∅ := by
    simp [firstTreeWindowLabels]
  unfold initialEndpoint_supportSign
  rw [h]
  exact vacuumOrderingSign_empty _

/-- The fully contracted planar term is the empty coordinate of the
canonical connected expansion, including its logarithmic factorial.
Both exterior ordering signs are 1 at degree zero (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepBulkOrderedTuple_empty_eq
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    torusFirstStepBulkOrderedTuple Q D L M sites (Fin.elim0 : Fin 0 → FieldOccurrence) i =
      firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
        D.profile.toFun D.cutoff.d.1 1 sites i ∅ := by
  have hv : Finset.univ.image (Fin.elim0 : Fin 0 → FieldOccurrence) = ∅ := by simp
  simp only [torusFirstStepBulkOrderedTuple, hv, vacuumOrderingSign_empty, one_mul,
    initialEndpoint_signedGlobalCoefficient_eq, vacuumSupportSign_empty, mul_one]
  exact firstBulkZeroSourceGlobalCoefficient_eq Q L M D.cutoff (fun _ => 1)
    D.profile.toFun D.cutoff.d.1 1 sites i ∅

/-- One summand of the planar ultraviolet vacuum density at a specified
cell. It is divided by the number of distinct cells in the input
footprint, with the same weighting as on the quotient torus. -/
@[expose] noncomputable def witnessFirstStepPlanarVacuumRootTerm
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (x : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : ℂ :=
  if x ∈ witnessFirstStepPlanarVacuumCells i then
    torusFirstStepBulkOrderedTuple Q D L M sites (Fin.elim0 : Fin 0 → FieldOccurrence) i /
      ((witnessFirstStepPlanarVacuumCells i).card : ℂ) else 0

/-- Translating the full repeated input tuple translates its set of
physical vacuum roots. The thin/fat labels play no part in the weight. -/
theorem witnessFirstStepPlanarVacuumCells_translate
    (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (z : HexCoord) :
    witnessFirstStepPlanarVacuumCells (firstBulkTupleTranslation z i) =
      (witnessFirstStepPlanarVacuumCells i).image (fun x => x + z) := by
  have ht (j : Fin (i.1 + 1)) :
      rgPlanarPatternSupportFinset (((firstBulkTupleTranslation z i).2 j).1) =
        (rgPlanarPatternSupportFinset (i.2 j).1).image (translateHex z) := by
    exact firstBulkPlanarSupport_translate (i.2 j).1 (firstBulkTranslatePattern z (i.2 j).1)
      z (firstBulkTranslatePattern_set z (i.2 j).1)
  unfold witnessFirstStepPlanarVacuumCells
  rw [show (Finset.univ.biUnion fun j => rgPlanarPatternSupportFinset
      ((firstBulkTupleTranslation z i).2 j).1) =
      Finset.univ.biUnion (fun j : Fin (i.1 + 1) =>
        (rgPlanarPatternSupportFinset (i.2 j).1).image (translateHex z)) from
    Finset.biUnion_congr rfl fun j _ => ht j]
  ext x
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, hv⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨u.1, Finset.mem_image.mpr
      ⟨u, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hu⟩, rfl⟩, rfl⟩
  · intro hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j, _, hu⟩ := Finset.mem_biUnion.mp hu
    exact Finset.mem_image.mpr ⟨translateHex z u, Finset.mem_biUnion.mpr
      ⟨j, Finset.mem_univ _, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩, rfl⟩

/-- Exact translation of the apportioned, signed planar vacuum summands.
Moving the root, input tuple and site enumeration preserves the
coefficient even before summing over all tuples (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem witnessFirstStepPlanarVacuumRootTerm_translate
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (x z : HexCoord) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    witnessFirstStepPlanarVacuumRootTerm Q D L M (firstBulkSitesTranslation z sites) (x + z)
        (firstBulkTupleTranslation z i) =
      witnessFirstStepPlanarVacuumRootTerm Q D L M sites x i := by
  have hi : Function.Injective (· + z) := fun _ _ => add_right_cancel
  have hterm := firstBulkSourceGlobalCoefficient_translate Q L L M M D.cutoff (fun _ => 1)
    D.profile.toFun D.cutoff.d.1 1 sites z i ∅
  simp only [Finset.image_empty] at hterm
  have hmem : x + z ∈ (witnessFirstStepPlanarVacuumCells i).image (· + z) ↔
      x ∈ witnessFirstStepPlanarVacuumCells i := by
    constructor
    · intro h
      obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h
      exact (hi he) ▸ hv
    · intro h
      exact Finset.mem_image.mpr ⟨x, h, rfl⟩
  simp only [witnessFirstStepPlanarVacuumRootTerm, witnessFirstStepPlanarVacuumCells_translate,
    hmem, Finset.card_image_of_injective _ hi, witnessFirstStepBulkOrderedTuple_empty_eq, hterm]

end TiltedIsing.Impl.Transfer
