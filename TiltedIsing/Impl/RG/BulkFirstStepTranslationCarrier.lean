-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalTranslation
public import TiltedIsing.Impl.RG.HmsosRgLiftCarrier
import TiltedIsing.Impl.RG.HmsosRgPlanarCounts
import Mathlib.Tactic

/-! # Translation on the complete planar input carrier

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. The bijections here act on the actual connected partial
matchings and all their repeated input tuples, not on a majorant family.
-/

@[expose] public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Translation of an actual finite connected partial matching. -/
noncomputable def firstBulkTranslatePattern (z : HexCoord) (P : RGPlanarPattern) :
    RGPlanarPattern := by
  let E := (hmsosRgPlanarEdges P).image (rgTranslatePlanarEdge z)
  have ha : ∀ e ∈ E, honeycomb.Adj e.1 e.2 := by
    intro x hx
    change x ∈ (hmsosRgPlanarEdges P).image (rgTranslatePlanarEdge z) at hx
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    exact honeycomb_translate_adj z (P.1.2.1 e (P.2.1.mem_toFinset.mp he))
  have hm : ∀ e ∈ E, ∀ f ∈ E,
      e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 → e = f := by
    intro x hx y hy hh
    change x ∈ (hmsosRgPlanarEdges P).image (rgTranslatePlanarEdge z) at hx
    change y ∈ (hmsosRgPlanarEdges P).image (rgTranslatePlanarEdge z) at hy
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hy
    change translateHex z e.1 = translateHex z f.1 ∨
      translateHex z e.1 = translateHex z f.2 ∨
      translateHex z e.2 = translateHex z f.1 ∨
      translateHex z e.2 = translateHex z f.2 at hh
    apply congrArg (rgTranslatePlanarEdge z)
    apply P.1.2.2 e (P.2.1.mem_toFinset.mp he) f (P.2.1.mem_toFinset.mp hf)
    exact hh.imp (fun h => translateHex_injective z h) (fun hh =>
      hh.imp (fun h => translateHex_injective z h) (fun hh =>
        hh.imp (fun h => translateHex_injective z h) (fun h => translateHex_injective z h)))
  have hc : (honeycomb.induce (triangleSupport E : Set HexVertex)).Connected := by
    rw [show E = (hmsosRgPlanarEdges P).image
      (fun e => (translateHex z e.1,translateHex z e.2)) from rfl,
      triangleSupport_image_endpoints]
    exact connected_support_image _ (hmsosRgPlanarEdges_connected P) (translateHex z)
      (fun _ _ h => honeycomb_translate_adj z h)
  refine hmsosRgPatternOfEdges E ha hm hc ?_
  intro e he
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he
  exact P.blackFirst f (P.2.1.mem_toFinset.mp hf)

theorem firstBulkTranslatePattern_edges (z : HexCoord) (P : RGPlanarPattern) :
    hmsosRgPlanarEdges (firstBulkTranslatePattern z P) =
      (hmsosRgPlanarEdges P).image (rgTranslatePlanarEdge z) := by
  unfold firstBulkTranslatePattern
  rw [hmsosRgPatternOfEdges_edges]

theorem firstBulkTranslatePattern_set (z : HexCoord) (P : RGPlanarPattern) :
    (firstBulkTranslatePattern z P).1.1 = rgTranslatePlanarEdge z '' P.1.1 := by
  rw [← hmsosRgPlanarEdges_coe,firstBulkTranslatePattern_edges,Finset.coe_image,
    hmsosRgPlanarEdges_coe]

theorem firstBulkTranslatePattern_inverse (z : HexCoord) (P : RGPlanarPattern) :
    firstBulkTranslatePattern (-z) (firstBulkTranslatePattern z P) = P := by
  apply hmsosRgPlanarEdges_injective
  rw [firstBulkTranslatePattern_edges,firstBulkTranslatePattern_edges,Finset.image_image]
  simpa only [Function.comp_def,show (fun e => rgTranslatePlanarEdge (-z) (rgTranslatePlanarEdge z e)) = id from
    funext (fun e => translatedEdge_inverse z e)] using (Finset.image_id : (hmsosRgPlanarEdges P).image id = hmsosRgPlanarEdges P)

/-- Translation is a bijection on the entire actual pattern carrier. -/
noncomputable def firstBulkPatternTranslation (z : HexCoord) : RGPlanarPattern ≃ RGPlanarPattern where
  toFun := firstBulkTranslatePattern z
  invFun := firstBulkTranslatePattern (-z)
  left_inv := firstBulkTranslatePattern_inverse z
  right_inv := by intro P; simpa using firstBulkTranslatePattern_inverse (-z) P

/-- Translation preserves the thin/fat label of every complete vertex. -/
noncomputable def firstBulkInputTranslation (z : HexCoord) :
    FirstTreeCanonicalInput ≃ FirstTreeCanonicalInput :=
  (firstBulkPatternTranslation z).prodCongr (Equiv.refl Bool)

/-- All repeated input tuples are transported, with their length and
factorial unchanged. -/
noncomputable def firstBulkTupleTranslation (z : HexCoord) :
    FirstTreeInputTupleIndex FirstTreeCanonicalInput ≃
      FirstTreeInputTupleIndex FirstTreeCanonicalInput :=
  Equiv.sigmaCongrRight (fun _ => Equiv.piCongrRight (fun _ => firstBulkInputTranslation z))

/-- Transporting the output enumeration preserves its order, so no
unmentioned fermionic permutation sign is introduced in the kernel. -/
def firstBulkSitesTranslation (z : HexCoord) (sites : ℕ ≃ HexCoord) : ℕ ≃ HexCoord :=
  sites.trans (Equiv.addRight (firstBulkFourierShift z))

/-- Translation of physical external occurrences preserves the field
label. -/
def firstBulkFieldTranslation (z : HexCoord) : FieldOccurrence ≃ FieldOccurrence :=
  (Equiv.refl (Fin 4)).prodCongr (Equiv.addRight (firstBulkFourierShift z))

end TiltedIsing.Impl.RG
