-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateGroupRecords

/-! # Translation of third-stage column locations -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A translated column anchor belongs to the translated group component exactly when the
original anchor belongs to the original component. -/
theorem interfaceGroupColumnAnchor_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x v : ℤ × ℤ) :
    blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceReferenceSurface M').1)
      (v + (u.1, u.2.1))) ∈
      planarComponent (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M')
        (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding))
        (blackVertex (x + diagProj u)) ↔
    blackVertex (interfaceColumnAnchorSite (TiltedIsing.columnHeight (interfaceReferenceSurface M).1) v) ∈
      planarComponent (diagonalLattice n a b) (interfaceGroupTriangles (interfaceWitnessEnlargement U β M) G)
        (blackVertex x) := by
  have he : HasFiberEnds 2 (interfaceReferenceSurface M).1 :=
    (physicalFootprintReference (interfaceReferenceSurface M) (sosPhysicalImageReference_monotone M)).ends 2
  rw [hφ, interfaceColumnAnchorSite_translate _ he,
    interfaceGroupTriangles_translate U β u hφ G, blackVertex_add_eq_translateHex,
    blackVertex_add_eq_translateHex]
  exact translateHex_mem_planarComponent_iff _ _ _ _

/-- Translating a vertical defect translates its lifted column support. -/
theorem interfaceVerticalSupport_translate {n a b : ℕ+} {φ φ' : Cube → Bool}
    (u : Cube) (hφ : φ' = physicalInterfaceCubeTranslate u φ)
    (d : AxisTorusDefect n a b 2 φ) (v : ℤ × ℤ) :
    v + (u.1, u.2.1) ∈ axisSupportLift 2 (interfaceTranslateAxisDefect u hφ d).support ↔
      v ∈ axisSupportLift 2 d.support := by
  change v + (u.1, u.2.1) ∈ axisSupportLift 2 (interfaceAxisSupportTranslate 2 u d.support) ↔ _
  rw [mem_axisSupportLift_interfaceTranslate]
  simp [axisPlanePoint]

/-- The relative coordinates and transition data of a vertical defect column are unchanged. -/
theorem interfaceVerticalColumnRecord_translate {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b}
    (u : Cube) (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    {φ φ' : Cube → Bool} (h : φ' = physicalInterfaceCubeTranslate u φ)
    (d : AxisTorusDefect n a b 2 φ) (x v : ℤ × ℤ) :
    (v + (u.1, u.2.1) - ((referenceCube (interfaceReferenceSurface M').1 (x + diagProj u)).1,
        (referenceCube (interfaceReferenceSurface M').1 (x + diagProj u)).2.1),
      interfaceColumnTransitionDataOf (fun k => (interfaceTranslateAxisDefect u h d).configuration
        ((v + (u.1, u.2.1)).1, (v + (u.1, u.2.1)).2, k))
        (referenceCube (interfaceReferenceSurface M').1 (x + diagProj u)).2.2) =
    (v - ((referenceCube (interfaceReferenceSurface M).1 x).1,
        (referenceCube (interfaceReferenceSurface M).1 x).2.1),
      interfaceColumnTransitionDataOf (fun k => d.configuration (v.1, v.2, k))
        (referenceCube (interfaceReferenceSurface M).1 x).2.2) := by
  rw [interfaceGroupReferenceCube_translate M M' u hφ x]
  simp only [Prod.fst_add, Prod.snd_add, interfaceTranslateAxisDefect_configuration]
  have ht := interfaceColumnTransitionData_translate d.configuration u v
    (referenceCube (interfaceReferenceSurface M).1 x).2.2
  simp only [Prod.fst_add, Prod.snd_add] at ht
  rw [ht]
  congr 1
  ext <;> simp <;> ring

/-- Third-stage column sets in relative group records are invariant under translation. -/
theorem interfaceGroupThirdStageSet_translate {C₀ : ℕ} (U : InterfacePerturbation C₀) (β : ℝ)
    {n a b : ℕ+} {M M' : RootingVolumeTorusTiling n a b} (u : Cube)
    (hφ : (interfaceReferenceSurface M').1 = physicalInterfaceCubeTranslate u (interfaceReferenceSurface M).1)
    (G : InterfaceGroupOf M) (x : ℤ × ℤ) :
    interfaceGroupThirdStageSet (interfaceWitnessEnlargement U β M')
      (G.map (Finset.mapEmbedding ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩).toEmbedding)
      (x + diagProj u) = interfaceGroupThirdStageSet (interfaceWitnessEnlargement U β M) G x := by
  let e : InterfaceAtomOf M ↪ InterfaceAtomOf M' := ⟨interfaceAtomTr u hφ, interfaceAtomTr_injective u hφ⟩
  change interfaceGroupThirdStageSet _ (G.map (Finset.mapEmbedding e).toEmbedding) _ = _
  ext p
  simp only [interfaceGroupThirdStageSet, Set.mem_setOf_eq, interfaceGroupAtoms_map, Finset.mem_map]
  constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, d', hd', v', hv', hc', hp⟩
    change d' ∈ interfaceTranslateDefectFamily u rfl A.history.verticalDefects at hd'
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hd'
    obtain ⟨v, rfl⟩ : ∃ v : ℤ × ℤ, v' = v + (u.1, u.2.1) :=
      ⟨v' - (u.1, u.2.1), (sub_add_cancel _ _).symm⟩
    refine ⟨A, hA, d, hd, v, ?_, ?_, ?_⟩
    · exact (interfaceVerticalSupport_translate u rfl d v).mp hv'
    · exact (interfaceGroupColumnAnchor_translate U β u hφ G x v).mp hc'
    · rw [interfaceVerticalColumnRecord_translate u hφ rfl d x v] at hp
      exact hp
  · rintro ⟨A, hA, d, hd, v, hv, hc, hp⟩
    refine ⟨e A, ⟨A, hA, rfl⟩, interfaceTranslateAxisDefect u rfl d, ?_,
      v + (u.1, u.2.1), ?_, ?_, ?_⟩
    · change interfaceTranslateAxisDefect u rfl d ∈ interfaceTranslateDefectFamily u rfl A.history.verticalDefects
      exact Finset.mem_image.mpr ⟨d, hd, rfl⟩
    · exact (interfaceVerticalSupport_translate u rfl d v).mpr hv
    · exact (interfaceGroupColumnAnchor_translate U β u hφ G x v).mpr hc
    · exact hp.trans (interfaceVerticalColumnRecord_translate u hφ rfl d x v).symm

end
end TiltedIsing.Impl.Transfer
