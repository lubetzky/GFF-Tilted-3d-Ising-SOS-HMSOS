-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitness
public import TiltedIsing.Impl.Interface.InterfaceTranslateTriangles

/-! # Translation of face-carrying patterns -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Carrying a quotient face is invariant when all triangle endpoints are translated. -/
theorem interfaceFaceCarriedBy_translate
    {n Θ₁ Θ₂ : ℕ+} (u : Cube)
    (E : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))
    (q : InterfaceFaceOf n Θ₁ Θ₂) :
    InterfaceFaceCarriedBy
      (E.image (Sym2.map (quotientHexShift (diagonalLattice n Θ₁ Θ₂) (diagProj u))))
      (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u q) ↔
    InterfaceFaceCarriedBy E q := by
  let e := quotientHexShift (diagonalLattice n Θ₁ Θ₂) (diagProj u)
  have hm (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
      e v ∈ interfaceQuotientPlaquetteTriangles (quotientOrientedFaceShift _ u q).1 ↔
      v ∈ interfaceQuotientPlaquetteTriangles q.1 := by
    rw [interfaceQuotientPlaquetteTriangles_translate_finset]
    simp [e]
  unfold InterfaceFaceCarriedBy
  constructor
  · rintro ⟨s, hs, h⟩
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨t, ht, ?_⟩
    intro v hv
    apply (hm v).mp
    apply h
    exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩
  · rintro ⟨t, ht, h⟩
    refine ⟨Sym2.map e t, Finset.mem_image.mpr ⟨t, ht, rfl⟩, ?_⟩
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.mp hv
    exact (hm w).mpr (h w hw)

/-- The finite reference patch commutes with translation of the physical surface. -/
theorem interfacePositiveBudgetReferencePatch_translate
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂) (u : Cube)
    (h : ψ.1 = physicalInterfaceCubeTranslate u φ.1) :
    interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ ψ =
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ).map
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding := by
  apply Finset.coe_injective
  rw [interfacePositiveBudgetReferencePatch_coe, Finset.coe_map,
    interfacePositiveBudgetReferencePatch_coe, h]
  change interfaceQuotientFaces n Θ₁ Θ₂ (physicalInterfaceCubeTranslate u φ.1) = _
  unfold interfaceQuotientFaces
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨quotientOrientedFace _ ((orientedFaceShift u).symm r), ⟨_, ?_, rfl⟩, ?_⟩
    · rw [mem_orientedReferenceFaces_interfaceTranslate] at hr
      simpa [orientedFaceShift_neg_apply, orientedFaceShift, sub_eq_add_neg] using hr
    · change quotientOrientedFaceShift _ u (quotientOrientedFace _ ((orientedFaceShift u).symm r)) = _
      rw [← quotientOrientedFace_shift]
      simp
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    refine ⟨orientedFaceShift u r, ?_, quotientOrientedFace_shift _ u r⟩
    rw [mem_orientedReferenceFaces_interfaceTranslate]
    simpa [orientedFaceShift_neg_apply, orientedFaceShift, sub_eq_add_neg] using hr

/-- Reference-patch membership and carrying transport together when the tile pattern does. -/
theorem interfaceWitnessCarried_translate_of_pattern
    {n Θ₁ Θ₂ : ℕ+} (M M' : RootingVolumeTorusTiling n Θ₁ Θ₂) (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 =
      physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (W W' : Finset (PeriodicTile n Θ₁ Θ₂))
    (hW : periodicTilePattern n Θ₁ Θ₂ W' =
      (periodicTilePattern n Θ₁ Θ₂ W).image
        (Sym2.map (quotientHexShift (diagonalLattice n Θ₁ Θ₂) (diagProj u))))
    (q : InterfaceFaceOf n Θ₁ Θ₂) :
    (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u q ∈
        interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M') ∧
      InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W')
        (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u q)) ↔
    (q ∈ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ (interfaceReferenceSurface M) ∧
      InterfaceFaceCarriedBy (periodicTilePattern n Θ₁ Θ₂ W) q) := by
  rw [interfacePositiveBudgetReferencePatch_translate _ _ u hφ, hW,
    interfaceFaceCarriedBy_translate]
  simp

end
end TiltedIsing.Impl.Transfer
