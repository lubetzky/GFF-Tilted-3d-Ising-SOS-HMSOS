-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateGroupDatum

/-! # Translation of the surface datum -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The surface datum is unchanged when all groups and the observation site translate together. -/
theorem interfaceSurfaceDatum_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (O : Finset (InterfaceGroupOf M)) (x : ℤ × ℤ) :
    interfaceSurfaceDatum (interfaceWitnessEnlargement U β M')
      (O.map (Finset.mapEmbedding (Finset.mapEmbedding
        ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding).toEmbedding)
      (x + diagProj u) = interfaceSurfaceDatum (interfaceWitnessEnlargement U β M) O x := by
  let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' := ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
  let f : InterfaceGroupOf M ↪ InterfaceGroupOf M' :=
    (Finset.mapEmbedding (Finset.mapEmbedding e).toEmbedding).toEmbedding
  change interfaceSurfaceDatum _ (O.map f) _ = _
  have hm : ∀ G, InterfaceGroupMeets (interfaceWitnessEnlargement U β M') (f G) (x + diagProj u) ↔
      InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x :=
    fun G => interfaceGroupMeets_translate U β u hφ G x
  have hp : ∀ G, PlanarAt (diagonalLattice n a b)
      (interfaceGroupTriangles (interfaceWitnessEnlargement U β M') (f G)) (x + diagProj u) ↔
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G) x :=
    fun G => interfaceGroupPlanarAt_translate U β u hφ G x
  have hd : ∀ G, interfaceGroupDatum (interfaceWitnessEnlargement U β M') (f G) (x + diagProj u) =
      interfaceGroupDatum (interfaceWitnessEnlargement U β M) G x :=
    fun G => interfaceGroupDatum_translate U β u hφ G x
  have hs : (O.map f).filter (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M') G
      (x + diagProj u)) = (O.filter (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x)).map f := by
    ext G'
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨G, hG, rfl⟩, h⟩
      exact ⟨G, ⟨hG, (hm G).mp h⟩, rfl⟩
    · rintro ⟨G, ⟨hG, h⟩, rfl⟩
      exact ⟨⟨G, hG, rfl⟩, (hm G).mpr h⟩
  unfold interfaceSurfaceDatum
  rw [hs]
  have hc : (∀ G ∈ (O.filter fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x).map f,
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M') G)
        (x + diagProj u)) ↔
      (∀ G ∈ O.filter (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x),
        PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G) x) := by
    constructor
    · intro h G hG
      exact (hp G).mp (h (f G) (Finset.mem_map.mpr ⟨G, hG, rfl⟩))
    · intro h G' hG'
      obtain ⟨G, hG, rfl⟩ := Finset.mem_map.mp hG'
      exact (hp G).mpr (h G hG)
  by_cases h : ∀ G ∈ O.filter (fun G => InterfaceGroupMeets (interfaceWitnessEnlargement U β M) G x),
      PlanarAt (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G) x
  · rw [if_pos (hc.mpr h), if_pos h, Option.some.injEq]
    ext d
    simp only [Finset.mem_image, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨G, hG, rfl⟩, hGd⟩
      exact ⟨G, hG, (hd G).symm.trans hGd⟩
    · rintro ⟨G, hG, hGd⟩
      exact ⟨f G, ⟨G, hG, rfl⟩, (hd G).trans hGd⟩
  · rw [if_neg (mt hc.mp h), if_neg h]

end
end TiltedIsing.Impl.Transfer
