-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryActualColumn
public import TiltedIsing.Impl.Transfer.SosPhysicalMarkedReadoutHistory
public import TiltedIsing.Impl.Transfer.SosPhysicalPalmReferenceReadout
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryColumnFrame
public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryReference
import TiltedIsing.Impl.Sos.PlanarHistoryShiftSlices
import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTiles

/-! # The physical Palm atom and its successful normalized history chart -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- On a successful chart containing the reference tile, the normalized
code agrees with the physical Palm column readout. The same diagonal
change of lift is used on both sorting stages and on every column. -/
theorem sosPhysicalChartCompleteObservation_palmFlags
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (S : PhysicalSosRoot n a b) (B : SosEnlargedCoefficientScales n a b β) :
    let q : PhysicalSosDiagonalOrbit n a b :=
      Quotient.mk _ (physicalSosPalmCommonRoot S).1
    let p := (sosPhysicalDiagonalHistoryEquiv n a b).symm q
    let φ := sosPhysicalImageReference p.1
    let hφ := sosPhysicalImageReference_monotone p.1
    ∃ d : ℤ, ∀ (z : Square) (k : ℤ)
      (C : SosPhysicalRadiusHistoryChart φ β r o)
      (W : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
      let y : Square := (z.1-d, z.2-d)
      let c : Cube := (y.1,y.2,k-d)
      let t := SosFinitePlanarHistory.faceTile (columnReferenceFace φ.1 y)
      C.completeObservation hφ B W p.2 = SosPlanarHistoryObservation.ofCodes F →
        c ∈ C.geometry.neighborWindow → t ∈ C.tiles → t.1 ∈ W →
        sosNormalizedHistoryColumnFlags (planarHistory_reference φ hφ) F t c =
          (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S).2.2 (z.1,z.2,k) := by
  intro q p φ hφ
  obtain ⟨d, hd⟩ := sosMarkedColumnObservation_eq_periodicHistory S B
  refine ⟨d, ?_⟩
  intro z k C W F y c t hF hc ht hW
  let P := sosLocalityFacePeriodicTile n a b (columnReferenceFace φ.1 y)
  rw [hd z k {P.1} (Finset.mem_singleton_self _),
    sosPeriodicMarkedColumnFlags_eq B p.2 y {P.1} (Finset.mem_singleton_self _) (k-d)]
  exact sosPhysicalChartCompleteObservation_columnFlags hφ B C p.2 W F hF y (k-d) hc ht hW

/-- The periodic history representative and the matching reference at
the physical Palm origin differ by one common diagonal offset. This
offset also transports the two actual stage flags on every cube. -/
theorem sosPhysicalPalmHistory_commonLift
    {n a b : ℕ+} (S : PhysicalSosRoot n a b) :
    let q : PhysicalSosDiagonalOrbit n a b := Quotient.mk _ (physicalSosPalmCommonRoot S).1
    let p := (sosPhysicalDiagonalHistoryEquiv n a b).symm q
    let M := sosPhysicalPalmAtomMatching S
    ∃ d : ℤ,
      sosPalmNativeSpin M = sosLocalitySpinShift (-d,-d,-d) (sosPhysicalImageReference p.1).1 ∧
      ∀ c : Cube,
        (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S).2.2 c =
          (decide (p.2.intermediate (c - (d,d,d)) ≠ (sosPhysicalImageReference p.1).1 (c - (d,d,d))),
            decide (p.2.finalSurface (c - (d,d,d)) ≠ p.2.intermediate (c - (d,d,d)))) := by
  intro q p M
  let K := (physicalSosPalmCommonRoot S).1
  let H := (sosPhysicalMatchingFiberOfHistory p.1 p.2).1
  have he : (Quotient.mk _ H : PhysicalSosDiagonalOrbit n a b) = Quotient.mk _ K :=
    (sosPhysicalDiagonalHistoryEquiv n a b).apply_symm_apply q
  obtain ⟨d, hd⟩ := Quotient.exact he
  have hh : K.1 = physicalHmsosTranslate (d,d,d) H.1 :=
    congrArg (fun x : PhysicalSosHeightClass n a b => x.1) hd
  have hφ : occupiedCubeConfiguration (physicalSosFinalHeight H.1) =
      (sosPhysicalImageReference p.1).1 := by
    change occupiedCubeConfiguration (physicalSosFinalHeight (sosPhysicalMatchingFiberOfHistory p.1 p.2).1.1) = _
    rw [(sosPhysicalMatchingFiberOfHistory p.1 p.2).2]
    exact (diagonalTilingVolumeLift_t1_fixed n a b p.1.1 p.1.2).symm
  refine ⟨d, ?_, fun c => ?_⟩
  · have href : rootingT1Config (physicalSosFinalHeight K.1) = sosPalmNativeSpin M :=
      hmsosPalmSectionMatching_reference (sosPhysicalPalmAtomSection S)
    rw [← href, physicalSosFinal_fixed K, hh, physicalSosFinal_translate H, ← hφ]
    funext c
    rcases c with ⟨x,y,k⟩
    simp only [occupiedCubeConfiguration, physicalHmsosTranslate, sosLocalitySpinShift, Prod.add_def]
    apply Bool.decide_congr
    simp only [sub_eq_add_neg]
    omega
  · rw [sosMarkedColumnObservation_on_atom]
    change (sosMarkedColumnReadoutOfTriple (physicalSosHistoryHeights K.1)).2 c = _
    rw [hh, sosMarkedColumnHistoryReadout_translate H (d,d,d)]
    let e := c - (d,d,d)
    have hsp := sosPhysicalMatchingFiberOfHistory_spins p.1 p.2
    change (decide (occupiedCubeConfiguration (physicalSosHistoryHeights H.1 1) e ≠
          occupiedCubeConfiguration (physicalSosFinalHeight H.1) e),
        decide (occupiedCubeConfiguration (physicalSosHistoryHeights H.1 0) e ≠
          occupiedCubeConfiguration (physicalSosHistoryHeights H.1 1) e)) = _
    have hS : occupiedCubeConfiguration (physicalSosHistoryHeights H.1 0) = p.2.finalSurface := hsp.1
    have hH : occupiedCubeConfiguration (physicalSosHistoryHeights H.1 1) = p.2.intermediate := hsp.2
    rw [hS, hH, hφ]

/-- Fixed-volume Palm references have the proper sorting ends in their
native matching lift. The common offset changes only the witnesses. -/
theorem sosPhysicalPalmAtomMatching_hasEnds {n a b : ℕ+} (S : PhysicalSosRoot n a b) :
    ∀ i : Fin 3, HasFiberEnds i (matchingSurface (sosPhysicalPalmAtomMatching S)) := by
  let q : PhysicalSosDiagonalOrbit n a b := Quotient.mk _ (physicalSosPalmCommonRoot S).1
  let p := (sosPhysicalDiagonalHistoryEquiv n a b).symm q
  let φ := planarHistory_reference (sosPhysicalImageReference p.1)
    (sosPhysicalImageReference_monotone p.1)
  let M := sosPhysicalPalmAtomMatching S
  obtain ⟨d,hspin,_⟩ := sosPhysicalPalmHistory_commonLift S
  intro i
  have h := planarHistory_shift_ends (-d,-d,-d) i φ.spin (φ.ends i)
  change HasFiberEnds i (sosLocalitySpinShift (-d,-d,-d) (sosPhysicalImageReference p.1).1) at h
  rw [← hspin] at h
  have he : sosLocalitySpinShift (-1,-1,-1) (sosPalmNativeSpin M) = matchingSurface M := by
    funext x
    change matchingSurface M ((x + (-1,-1,-1)) + (1,1,1)) = matchingSurface M x
    have hx : ((x + (-1,-1,-1)) + (1,1,1)) = x := by
      rcases x with ⟨x,y,k⟩
      simp [Prod.add_def]
    rw [hx]
  rw [← he]
  exact planarHistory_shift_ends (-1,-1,-1) i _ h

private theorem footprintReference_eq_of_spin
    {φ ψ : PlanarFootprintReference} (h : φ.spin = ψ.spin) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

private theorem shiftedColumnTile_eq (φ : PlanarFootprintReference) (d : ℤ) (c : Cube) :
    SosFinitePlanarHistory.faceTile
      (columnReferenceFace (planarHistory_referenceShift (d,d,d) φ).spin (c.1-d,c.2.1-d)) =
    SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin (squareOfCube c)) := by
  let v : Cube := (d,d,d)
  let q := columnReferenceFace φ.spin (squareOfCube c)
  have hh := latticeShiftReference_column v φ (c.1-d,c.2.1-d)
  have hxy : ((c.1-d,c.2.1-d) : Square) + (v.1,v.2.1) = squareOfCube c := by
    rcases c with ⟨x,y,k⟩
    simp [v, squareOfCube, Prod.add_def]
  rw [hxy] at hh
  have he : columnReferenceFace (planarHistory_referenceShift v φ).spin (c.1-d,c.2.1-d) =
      (sosLocalityFaceShift v).symm q := by
    change TiltedIsing.columnHeight (planarHistory_referenceShift v φ).spin (c.1-d,c.2.1-d) = _ at hh
    simp [columnReferenceFace, q, sosLocalityFaceShift, hh, squareOfCube, Prod.sub_def, v]
    omega
  rw [he, planarHistory_faceTile_shift_diagram, Equiv.apply_symm_apply]
  have hz : -(diagProj v) = 0 := by simp [v, diagProj, ← Prod.zero_eq_mk]
  change translatedEdge (-diagProj v) (SosFinitePlanarHistory.faceTile q) =
    SosFinitePlanarHistory.faceTile q
  rw [hz]
  rcases SosFinitePlanarHistory.faceTile q with ⟨⟨u,b⟩,w,b'⟩
  simp [translatedEdge, translateHex]

/-- In an actual finite Palm atom the normalized flags can be read
directly in the Palm matching's physical lift. A single successful
chart and finite coordinate-face tests suffice for every requested cube. -/
theorem sosPhysicalChartCompleteObservation_palmMatchingFlags
    {n a b : ℕ+} {β r : ℝ} {o : DiagonalPoint}
    (S : PhysicalSosRoot n a b) (B : SosEnlargedCoefficientScales n a b β)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface (sosPhysicalPalmAtomMatching S))) :
    let q : PhysicalSosDiagonalOrbit n a b := Quotient.mk _ (physicalSosPalmCommonRoot S).1
    let p := (sosPhysicalDiagonalHistoryEquiv n a b).symm q
    let φ := sosPhysicalImageReference p.1
    let hφ := sosPhysicalImageReference_monotone p.1
    let ψ := sosPalmPlanarReference (sosPhysicalPalmAtomMatching S) hM
    ∀ (C : SosPhysicalRadiusHistoryChart φ β r o)
      (W : Finset HexVertex) (F : Finset SosPlanarHistoryCode),
      C.completeObservation hφ B W p.2 = SosPlanarHistoryObservation.ofCodes F →
      ∀ (c : Cube),
        (∀ i : Fin 3, ∃ f ∈ orientedReferenceFaces ψ.spin,
          SosFinitePlanarHistory.faceTile f ∈ C.tiles ∧ cubeCoord f.1.1 i = cubeCoord c i) →
        let t := SosFinitePlanarHistory.faceTile (columnReferenceFace ψ.spin (squareOfCube c))
        t ∈ C.tiles → t.1 ∈ W →
        sosNormalizedHistoryColumnFlags ψ F t c =
          (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S).2.2 c := by
  intro q p φ hφ ψ C W F hF c hc t ht htW
  obtain ⟨d, hspin, hflags⟩ := sosPhysicalPalmHistory_commonLift S
  let v : Cube := (d,d,d)
  let χ := planarHistory_reference φ hφ
  have hχ : planarHistory_referenceShift v ψ = χ := by
    apply footprintReference_eq_of_spin
    funext x
    change sosPalmNativeSpin (sosPhysicalPalmAtomMatching S) (x + v) = φ.1 x
    rw [hspin]
    change φ.1 ((x + v) + (-d,-d,-d)) = φ.1 x
    have he : ((x + v) + (-d,-d,-d)) = x := by
      rcases x with ⟨x,y,k⟩
      simp [v, Prod.add_def]
    rw [he]
  have hpattern (a : SosPlanarHistoryCode) (ha : a ∈ F) : (a.pattern : Set _) ⊆ χ.tiling := by
    obtain ⟨V, _, hv⟩ := C.exists_liftedFamily_of_completeObservation hφ B p.2 W F hF
    rw [hv] at ha
    obtain ⟨P,_,rfl⟩ := Finset.mem_image.mp ha
    intro t ht
    have he := (sosPlanarWindowCollection_member C.tiles V.1 P).1
    rw [show (C.componentCode hφ B V P).pattern = P.val from
      SosPlanarHistoryCode.normalize_pattern _ _] at ht
    exact C.inReference (he ht)
  have hψ (a : SosPlanarHistoryCode) (ha : a ∈ F) : (a.pattern : Set _) ⊆ ψ.tiling := by
    have he := hpattern a ha
    rw [← hχ, planarHistory_referenceShift_tiling_diagonal] at he
    exact he
  let y : Cube := c - v
  have hy : y ∈ C.geometry.neighborWindow := by
    apply sosPhysicalRadiusHistoryChart_cube_mem_of_coordinate_faces C y
    intro i
    obtain ⟨f,hf,htile,hcoord⟩ := hc i
    let g := (sosLocalityFaceShift v).symm f
    have hg : g ∈ orientedReferenceFaces φ.1 := by
      change g ∈ orientedReferenceFaces χ.spin
      rw [← hχ]
      change g ∈ orientedReferenceFaces (sosLocalitySpinShift v ψ.spin)
      rw [planarHistory_shift_referenceFaces]
      change sosLocalityFaceShift v g ∈ orientedReferenceFaces ψ.spin
      rwa [Equiv.apply_symm_apply]
    have hproj : SosFinitePlanarHistory.faceTile g = SosFinitePlanarHistory.faceTile f := by
      rw [planarHistory_faceTile_shift_diagram, show sosLocalityFaceShift v g = f from
        (sosLocalityFaceShift v).apply_symm_apply f]
      have hz : -(diagProj v) = 0 := by simp [v, diagProj, ← Prod.zero_eq_mk]
      change translatedEdge (-diagProj v) (SosFinitePlanarHistory.faceTile f) = _
      rw [hz]
      rcases SosFinitePlanarHistory.faceTile f with ⟨⟨a,b⟩,c,e⟩
      simp [translatedEdge, translateHex]
    refine ⟨g, hg, hproj.symm ▸ htile, ?_⟩
    change cubeCoord (f.1.1 - v) i = cubeCoord (c - v) i
    have he := congrArg (fun a : ℤ => a - cubeCoord v i) hcoord
    fin_cases i <;> exact he
  have ht' : SosFinitePlanarHistory.faceTile (columnReferenceFace φ.1 (squareOfCube y)) = t := by
    have hh := shiftedColumnTile_eq ψ d c
    change SosFinitePlanarHistory.faceTile
      (columnReferenceFace (planarHistory_referenceShift v ψ).spin (squareOfCube y)) = t at hh
    rwa [hχ] at hh
  rw [← sosNormalizedHistoryColumnFlags_diagonalShift ψ F hψ t d c, hχ, ← ht']
  have hh := sosPhysicalChartCompleteObservation_columnFlags hφ B C p.2 W F hF
    (squareOfCube y) y.2.2 (show (y.1,y.2.1,y.2.2) ∈ C.geometry.neighborWindow from hy)
    (ht'.symm ▸ ht) (by rwa [ht'])
  exact hh.trans (hflags c).symm

end
end TiltedIsing.Impl.Transfer
end
