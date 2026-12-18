-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderData
public import TiltedIsing.Impl.Interface.InterfaceTranslateTriangles

/-! # Translation of group triangle footprints -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical
noncomputable section

/-- Triangle footprints commute with a translation of every enlarged component. -/
theorem interfaceGroupTriangles_translate_of_enlargement
    {n Θ₁ Θ₂ : ℕ+} {M M' : RootingVolumeTorusTiling n Θ₁ Θ₂}
    (u : Cube) (e : InterfaceAtomOf M ↪ InterfaceAtomOf M')
    (enl : Finset (InterfaceAtomOf M) → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (enl' : Finset (InterfaceAtomOf M') → Finset (InterfaceFaceOf n Θ₁ Θ₂))
    (G : InterfaceGroupOf M)
    (h : ∀ B ∈ G, enl' (B.map e) = (enl B).map
      (quotientOrientedFaceShift (tiltedTorusQuotientCarrier n Θ₁ Θ₂) u).toEmbedding) :
    interfaceGroupTriangles enl' (G.map (Finset.mapEmbedding e).toEmbedding) =
      qHexTranslate (diagonalLattice n Θ₁ Θ₂) (diagProj u) (interfaceGroupTriangles enl G) := by
  unfold interfaceGroupTriangles
  rw [← coe_quotientHexShift_map]
  ext t
  simp only [TiltedIsing.Impl.Sos.EnlargedGas.mixedFamilyPattern, Finset.mem_biUnion,
    Finset.mem_map, Finset.mem_coe]
  constructor
  · rintro ⟨q, ⟨_, ⟨B, hB, rfl⟩, hq⟩, ht⟩
    change q ∈ enl' (B.map e) at hq
    rw [h B hB] at hq
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hq
    change t ∈ interfaceQuotientPlaquetteTriangles (quotientOrientedFaceShift _ u r).1 at ht
    rw [interfaceQuotientPlaquetteTriangles_translate_finset] at ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact ⟨s, ⟨r, ⟨B, hB, hr⟩, hs⟩, rfl⟩
  · rintro ⟨s, ⟨r, ⟨B, hB, hr⟩, hs⟩, rfl⟩
    refine ⟨quotientOrientedFaceShift _ u r, ⟨_, ⟨B, hB, rfl⟩, ?_⟩, ?_⟩
    · change _ ∈ enl' (B.map e)
      rw [h B hB]
      exact Finset.mem_map.mpr ⟨r, hr, rfl⟩
    · change _ ∈ interfaceQuotientPlaquetteTriangles (quotientOrientedFaceShift _ u r).1
      rw [interfaceQuotientPlaquetteTriangles_translate_finset]
      exact Finset.mem_map.mpr ⟨s, hs, rfl⟩

end
end TiltedIsing.Impl.Transfer
