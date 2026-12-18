-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryColumnLists
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmColumn
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRawPatchCylinders
import TiltedIsing.Impl.Interface.ColumnComponent
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryFinitePatch
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea
import TiltedIsing.Impl.Sos.PlanarHistoryLiftAlignment
import TiltedIsing.Impl.Sos.ColumnCarrierConfinement

/-! # Finite matching certificates for the physical SOS cube readout -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A fixed physical cube tests a finite tiling patch and one whole
normalized history query. The matching witness is auxiliary. -/
abbrev SosPalmCubeCode :=
  HmsosRawMatchingPatch × Finset HexVertex × Finset SosPlanarHistoryCode

/-- Evidence that the finite code fixes the reference height, its chart
neighbors, and the anchors of all its complete components. -/
structure SosPalmCubeCertificate (c : Cube) (p : SosPalmCubeCode) where
  matching : PlaneHoneycombMatching
  ends : ∀ i : Fin 3, HasFiberEnds i (matchingSurface matching)
  patch : matching ∈ hmsosRawMatchingPatchCylinder p.1
  faces : Finset OrientedReferenceFace
  fixesFaces : ∀ N ∈ hmsosRawMatchingPatchCylinder p.1,
    ∀ q ∈ faces, q ∈ orientedReferenceFaces (sosPalmNativeSpin N)
  coordinates : ∀ i : Fin 3, ∃ q ∈ faces, cubeCoord q.1.1 i = cubeCoord c i
  column : columnReferenceFace (sosPalmNativeSpin matching) (squareOfCube c) ∈ faces
  query : p.2.1 = sosCommonLiftColumnWindow (sosPalmPlanarReference matching ends) (squareOfCube c)
  anchors : ∀ d ∈ p.2.2, ∀ e ∈ d.pattern,
    ∃ q ∈ faces, SosFinitePlanarHistory.faceTile q = e

/-- The raw cylinder agrees with the finite code on every matching
realization, including the complete list value. -/
def sosPalmCubeCylinder (p : SosPalmCubeCode) : Set SosHistoryJointRecord :=
  {x | (fun e => x (Sum.inl e)) ∈ hmsosRawReferencePatchCylinder p.1 ∧
    x (Sum.inr p.2.1) = SosPlanarHistoryObservation.ofCodes p.2.2}

theorem sosPalmCubeCylinder_isClopen (p : SosPalmCubeCode) : IsClopen (sosPalmCubeCylinder p) := by
  change IsClopen ((fun x : SosHistoryJointRecord => fun e => x (Sum.inl e)) ⁻¹'
    hmsosRawReferencePatchCylinder p.1 ∩
    (fun x : SosHistoryJointRecord => x (Sum.inr p.2.1)) ⁻¹'
      {SosPlanarHistoryObservation.ofCodes p.2.2})
  exact ((hmsosRawReferencePatchCylinder_isClopen _).preimage
    (continuous_pi fun _ => continuous_apply _)).inter
      ((isClopen_discrete _).preimage (continuous_apply (Sum.inr p.2.1)))

/-- The physical mark includes the reference height and both actual
successive spin changes at the specified cube. -/
def sosPalmCubeValue (φ : PlanarFootprintReference) (c : Cube) (F : Finset SosPlanarHistoryCode) :
    ℤ × (Bool × Bool) :=
  let z := squareOfCube c
  (TiltedIsing.columnHeight φ.spin z,
    sosNormalizedHistoryColumnFlags φ F
      (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z)) c)

private theorem face_mem_of_fixed_spins {σ τ : Cube → Bool} {q : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces σ)
    (h₀ : τ q.1.1 = σ q.1.1)
    (h₁ : τ (q.1.1 + TiltedIsing.unitVec q.1.2) = σ (q.1.1 + TiltedIsing.unitVec q.1.2)) :
    q ∈ orientedReferenceFaces τ := by
  change σ q.1.1 ≠ σ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ σ q.1.1 = q.2 at hq
  change τ q.1.1 ≠ τ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ τ q.1.1 = q.2
  rw [h₀,h₁]
  exact hq

/-- The coordinate faces, column face, and component anchors are a finite
certificate. The existing finite matching patch determines their spins. -/
theorem sosPalmCubeCertificate_exists (c : Cube) (M : PlaneHoneycombMatching)
    (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (F : Finset SosPlanarHistoryCode)
    (hF : ∀ d ∈ F, (d.pattern : Set _) ⊆ (sosPalmPlanarReference M hM).tiling) :
    ∃ p : SosPalmCubeCode, ∃ C : SosPalmCubeCertificate c p,
      C.matching = M ∧ p.2.1 = sosCommonLiftColumnWindow (sosPalmPlanarReference M hM) (squareOfCube c) ∧
        p.2.2 = F := by
  let φ := sosPalmPlanarReference M hM
  let z := squareOfCube c
  let W := sosCommonLiftColumnWindow φ z
  let t := columnReferenceFace φ.spin z
  have hOrders := planarHistory_reference_orders φ
  have hg := sosColumnCarrier_verticalGraph φ.spin (φ.ends 2) hOrders.2.2
  choose q hq hcoord using sosPlanarReference_cubeCoordinate_faces φ.spin hOrders φ.ends c
  let Ω := F.biUnion SosPlanarHistoryCode.pattern
  have hΩ : (Ω : Set _) ⊆ φ.tiling := by
    intro e he
    obtain ⟨d,hd,hde⟩ := Finset.mem_biUnion.mp he
    exact hF d hd hde
  let anchor (e : ↥Ω) : OrientedReferenceFace :=
    ((φ.face ⟨e.val,hΩ e.property⟩).val,true)
  let faces : Finset OrientedReferenceFace :=
    insert t ((Finset.univ.image q) ∪ (Ω.attach.image anchor))
  have hfaces : ∀ f ∈ faces, f ∈ orientedReferenceFaces φ.spin := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact columnReferenceFace_mem _ hg z
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact hq i
    · obtain ⟨e,_,rfl⟩ := Finset.mem_image.mp hf
      exact planarHistory_canonicalFace_mem φ ⟨e.val,hΩ e.property⟩
  let cubes := faces.biUnion fun f => {f.1.1,f.1.1 + TiltedIsing.unitVec f.1.2}
  obtain ⟨V,hV⟩ := sosPalmNativeSpin_finitePatch cubes
  let p : SosPalmCubeCode := (⟨V, fun v => M.val v.val⟩,W,F)
  refine ⟨p, ⟨M,hM,fun _ => rfl,faces,?_,?_,Finset.mem_insert_self _ _,rfl,?_⟩,rfl,rfl,rfl⟩
  · intro N hN f hf
    have he : ∀ v ∈ V, N.val v = M.val v := fun v hv => hN ⟨v,hv⟩
    exact face_mem_of_fixed_spins (hfaces f hf)
      (hV N M he _ (Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_insert_self _ _⟩))
      (hV N M he _ (Finset.mem_biUnion.mpr ⟨f,hf,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · exact fun i => ⟨q i, Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hcoord i⟩
  · intro d hd e ht
    let a : ↥Ω := ⟨e,Finset.mem_biUnion.mpr ⟨d,hd,ht⟩⟩
    exact ⟨anchor a, Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))), φ.face_edge ⟨e,hΩ a.property⟩⟩

private theorem faceTile_mem {φ : PlanarFootprintReference} {q : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces φ.spin) :
    SosFinitePlanarHistory.faceTile q ∈ φ.tiling :=
  ⟨⟨q.1, (orientedReferenceFace_positive_of_monotone _ (planarHistory_reference_orders φ) q hq).2⟩, rfl⟩

private theorem faceAnchor_eq {φ ψ : PlanarFootprintReference}
    {q : OrientedReferenceFace}
    (hφ : q ∈ orientedReferenceFaces φ.spin) (hψ : q ∈ orientedReferenceFaces ψ.spin)
    (t : HexVertex × HexVertex) (ht : SosFinitePlanarHistory.faceTile q = t)
    (h₁ : t ∈ φ.tiling) (h₂ : t ∈ ψ.tiling) :
    (φ.face ⟨t,h₁⟩).val.1.2.2 = (ψ.face ⟨t,h₂⟩).val.1.2.2 := by
  have hφq := planarHistory_faceTile_injective φ
    (planarHistory_canonicalFace_mem φ ⟨t,h₁⟩) hφ ((φ.face_edge ⟨t,h₁⟩).trans ht.symm)
  have hψq := planarHistory_faceTile_injective ψ
    (planarHistory_canonicalFace_mem ψ ⟨t,h₂⟩) hψ ((ψ.face_edge ⟨t,h₂⟩).trans ht.symm)
  exact congrArg (fun f : OrientedReferenceFace => f.1.1.2.2) (hφq.trans hψq.symm)

/-- The certified reference column is the same on every matching that
realizes the finite orientation patch. -/
theorem SosPalmCubeCertificate.columnHeight_eq {c : Cube} {p : SosPalmCubeCode}
    (C : SosPalmCubeCertificate c p) (N : PlaneHoneycombMatching)
    (hN : N ∈ hmsosRawMatchingPatchCylinder p.1)
    (hpe : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)) :
    TiltedIsing.columnHeight (sosPalmPlanarReference C.matching C.ends).spin (squareOfCube c) =
      TiltedIsing.columnHeight (sosPalmPlanarReference N hpe).spin (squareOfCube c) := by
  let φ := sosPalmPlanarReference C.matching C.ends
  let ψ := sosPalmPlanarReference N hpe
  let z := squareOfCube c
  have hg := sosColumnCarrier_verticalGraph ψ.spin (ψ.ends 2) (planarHistory_reference_orders ψ).2.2
  exact (columnReferenceFace_mem_iff φ.spin ψ.spin hg z).mp
    (C.fixesFaces N hN (columnReferenceFace φ.spin z) C.column)

/-- The certificate determines the entire physical cube readout on any
realization of its matching patch and normalized code list. -/
theorem SosPalmCubeCertificate.value_eq {c : Cube} {p : SosPalmCubeCode}
    (C : SosPalmCubeCertificate c p) (N : PlaneHoneycombMatching)
    (hN : N ∈ hmsosRawMatchingPatchCylinder p.1)
    (hpe : ∀ i : Fin 3, HasFiberEnds i (matchingSurface N)) :
    sosPalmCubeValue (sosPalmPlanarReference C.matching C.ends) c p.2.2 =
      sosPalmCubeValue (sosPalmPlanarReference N hpe) c p.2.2 := by
  let φ := sosPalmPlanarReference C.matching C.ends
  let ψ := sosPalmPlanarReference N hpe
  let F := p.2.2
  let z := squareOfCube c
  have hcol := C.columnHeight_eq N hN hpe
  have htile : columnReferenceFace φ.spin z = columnReferenceFace ψ.spin z := by
    unfold columnReferenceFace
    rw [hcol]
  have hanchor (d : SosPlanarHistoryCode) (hd : d ∈ F) :
      sosPlanarHistoryAnchorHeight φ d.pattern = sosPlanarHistoryAnchorHeight ψ d.pattern := by
    by_cases h : ∃ t ∈ d.pattern, True
    · obtain ⟨q,hq,hqt⟩ := C.anchors d hd h.choose h.choose_spec.1
      have hφ := C.fixesFaces C.matching C.patch q hq
      have hψ := C.fixesFaces N hN q hq
      have h₁ : h.choose ∈ φ.tiling := hqt ▸ faceTile_mem (φ := φ) hφ
      have h₂ : h.choose ∈ ψ.tiling := hqt ▸ faceTile_mem (φ := ψ) hψ
      unfold sosPlanarHistoryAnchorHeight
      simp only [dite_eq_left h, dite_eq_left h₁, dite_eq_left h₂]
      exact faceAnchor_eq hφ hψ h.choose hqt h₁ h₂
    · simp only [sosPlanarHistoryAnchorHeight, dite_eq_right h]
  have hf (d : SosPlanarHistoryCode) (hd : d ∈ F) : d.stageFlags φ c = d.stageFlags ψ c := by
    unfold SosPlanarHistoryCode.stageFlags SosPlanarHistoryCode.denormalize
    rw [hanchor d hd]
  refine Prod.ext hcol ?_
  change sosNormalizedHistoryColumnFlags φ F
      (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z)) c =
    sosNormalizedHistoryColumnFlags ψ F
      (SosFinitePlanarHistory.faceTile (columnReferenceFace ψ.spin z)) c
  rw [htile]
  unfold sosNormalizedHistoryColumnFlags
  have he (b : Bool × Bool → Bool) :
      (∃ d ∈ F, SosFinitePlanarHistory.faceTile (columnReferenceFace ψ.spin z) ∈ d.pattern ∧
        b (d.stageFlags φ c) = true) ↔
      ∃ d ∈ F, SosFinitePlanarHistory.faceTile (columnReferenceFace ψ.spin z) ∈ d.pattern ∧
        b (d.stageFlags ψ c) = true := by
    constructor
    · rintro ⟨d,hd,ht,he⟩
      exact ⟨d,hd,ht,hf d hd ▸ he⟩
    · rintro ⟨d,hd,ht,he⟩
      exact ⟨d,hd,ht,(hf d hd).symm ▸ he⟩
  exact Prod.ext (Bool.decide_congr (he Prod.fst)) (Bool.decide_congr (he Prod.snd))

/-- The chart certificate is present at every cube of a coherent Palm
record with the proper native reference. -/
theorem sosHistoryJointRecord_cubeCertificate
    {β : ℝ} (x : SosHistoryJointRecord)
    (M : PlaneHoneycombMatching) (hM : ∀ i : Fin 3, HasFiberEnds i (matchingSurface M))
    (hx : hmsosRawMatchingObservation M = fun e => x (Sum.inl e))
    (hcoh : x.HasCoherentLists β)
    (hcompat : ∀ (A : Finset HexVertex) (e : HexVertex × HexVertex),
      e ∈ (x (Sum.inr A)).tiles → x (Sum.inl e) = true)
    (c : Cube) : ∃ p : SosPalmCubeCode, Nonempty (SosPalmCubeCertificate c p) ∧
      x ∈ sosPalmCubeCylinder p := by
  let W := sosCommonLiftColumnWindow (sosPalmPlanarReference M hM) (squareOfCube c)
  have hn := (hcoh.1 W).1
  have hsome : ∃ F : Finset SosPlanarHistoryCode, x (Sum.inr W) = SosPlanarHistoryObservation.ofCodes F := by
    cases h : x (Sum.inr W) with
    | none => exact (hn h).elim
    | some F => exact ⟨F,rfl⟩
  obtain ⟨F,hF⟩ := hsome
  have hφ (d : SosPlanarHistoryCode) (hd : d ∈ F) :
      (d.pattern : Set _) ⊆ (sosPalmPlanarReference M hM).tiling := by
    intro t ht
    have ht' : t ∈ (x (Sum.inr W)).tiles := by
      rw [hF]
      exact Finset.mem_biUnion.mpr ⟨d,hd,ht⟩
    have he := hcompat W t ht'
    rw [← congrFun hx t] at he
    change decide (t ∈ surfacePlaquetteImage (matchingSurface M)) = true at he
    change t ∈ surfacePlaquetteImage (sosPalmNativeSpin M)
    change t ∈ surfacePlaquetteImage (sosLocalitySpinShift (1,1,1) (matchingSurface M))
    rw [sosLocalitySpinShift_surfaceImage_diagonal]
    exact of_decide_eq_true he
  obtain ⟨p,C,hCM,hW,hFC⟩ := sosPalmCubeCertificate_exists c M hM F hφ
  refine ⟨p,⟨C⟩,?_⟩
  change (fun e => x (Sum.inl e)) ∈ hmsosRawReferencePatchCylinder p.1 ∧
    x (Sum.inr p.2.1) = SosPlanarHistoryObservation.ofCodes p.2.2
  refine ⟨?_, by rwa [hW,hFC]⟩
  rw [← hx, hmsosRawReferencePatchCylinder_matching, ← hCM]
  exact C.patch

private theorem finiteTiles_eventually_in_radius
    (F : Finset (HexVertex × HexVertex)) (o : DiagonalPoint) :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → F ⊆ sosPlanarRadiusTiles o r := by
  let B := F.biUnion fun t => ({t.1,t.2} : Finset HexVertex)
  choose g hg using fun x : HexVertex =>
    exists_nat_gt (dist (diagonalEuclidean (latticePoint x.1)) (diagonalEuclidean o) + 2)
  refine ⟨B.sup g, fun r hr e he => ?_⟩
  have hpoint (x : HexVertex) (hx : x ∈ B) (y : DiagonalPoint) (hy : y ∈ triangleRegion x) :
      periodDistance true y o < (r : ℝ) := by
    have hle : (g x : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (Finset.le_sup (f := g) hx).trans hr
    rw [periodDistance_eq_orthonormal_dist]
    simp only [diagonalEuclideanEquiv_apply]
    have h₁ := triangleRegion_anchor_dist_le_two x hy
    have h₂ := dist_triangle (diagonalEuclidean y) (diagonalEuclidean (latticePoint x.1))
      (diagonalEuclidean o)
    linarith [hg x]
  exact mem_sosPlanarRadiusTiles.mpr ⟨fun y hy => hpoint e.1
    (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_self _ _⟩) y hy, fun y hy => hpoint e.2
    (Finset.mem_biUnion.mpr ⟨e,he,Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩) y hy⟩

/-- On a certified cylinder the actual volume-selected chart gives the
physical cube value on every sufficiently large Gibbs atom in the
winding sequence. The thresholds depend only on the finite certificate. -/
theorem SosPalmCubeCertificate.volume_atom_eventually
    {β θ₁ θ₂ : ℝ} {o : DiagonalPoint} {c : Cube} {p : SosPalmCubeCode}
    (C : SosPalmCubeCertificate c p)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (hscale : ∀ᶠ j in atTop, Nonempty (SosEnlargedCoefficientScales (n j) (a j) (b j) β)) :
    ∀ᶠ j in atTop, ∀ S : PhysicalSosRoot (n j) (a j) (b j),
      let obs (q : PhysicalSosDiagonalOrbit (n j) (a j) (b j)) :=
        sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n j) (a j) (b j)).symm q)
      let x := sosHistoryJointRecordEquiv (sosPhysicalRootDiagonalObservation obs S)
      let y := sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S
      x ∈ sosPalmCubeCylinder p →
        (y.2.1 (squareOfCube c),y.2.2 c) =
          sosPalmCubeValue (sosPalmPlanarReference C.matching C.ends) c p.2.2 := by
  let Ω := C.faces.image SosFinitePlanarHistory.faceTile
  obtain ⟨R₁,hR₁⟩ := finiteTiles_eventually_in_radius Ω o
  obtain ⟨R₂,hR₂⟩ := sosHistoryQuery_eventually_in_halfBall p.2.1 o
  obtain ⟨K,hK,_,hwK⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨N,hN⟩ := sosPhysicalHistoryVolumeRadius_eventually K hK β (max R₁ R₂) o
  filter_upwards [hwK n a b hw, hw.1.eventually_ge_atTop N, hscale] with j hj hjN hB
  intro S obs x y hx
  obtain ⟨hR,hC⟩ := hN (n j) (a j) (b j) hjN hj
  let r := sosPhysicalHistoryVolumeRadius (n j) (a j) (b j) β o
  let M := sosPhysicalPalmAtomMatching S
  let hM := sosPhysicalPalmAtomMatching_hasEnds S
  let ψ := sosPalmPlanarReference M hM
  let φ := sosPalmPlanarReference C.matching C.ends
  let z := squareOfCube c
  let q : PhysicalSosDiagonalOrbit (n j) (a j) (b j) := Quotient.mk _ (physicalSosPalmCommonRoot S).1
  let a₀ := (sosPhysicalDiagonalHistoryEquiv (n j) (a j) (b j)).symm q
  let B := hB.some
  let D := hC.some a₀.1
  have hRaw := sosPhysicalRootDiagonalObservation_referenceMatching obs S
  have hpatch : M ∈ hmsosRawMatchingPatchCylinder p.1 := by
    have he := hx.1
    change (sosPhysicalRootDiagonalObservation obs S).1 ∈ hmsosRawReferencePatchCylinder p.1 at he
    rw [hRaw, hmsosRawReferencePatchCylinder_matching] at he
    exact he
  have hW := (hR₂ r ((le_max_right _ _).trans hR)).1
  have hF := hx.2
  change sosPhysicalHistoryVolumeObservation β o a₀ p.2.1 =
    SosPlanarHistoryObservation.ofCodes p.2.2 at hF
  unfold sosPhysicalHistoryVolumeObservation at hF
  dsimp only at hF
  rw [dite_eq_left hB, dite_eq_left hC, ite_eq_left hW] at hF
  have hf : ψ.tiling = surfacePlaquetteImage (sosPhysicalImageReference a₀.1).1 := by
    obtain ⟨k,hk,_⟩ := sosPhysicalPalmHistory_commonLift S
    change surfacePlaquetteImage (sosPalmNativeSpin M) = _
    rw [hk, sosLocalitySpinShift_surfaceImage_diagonal]
  have htiles (f : OrientedReferenceFace) (h' : f ∈ C.faces) :
      SosFinitePlanarHistory.faceTile f ∈ D.tiles := by
    rw [D.tiles_eq_planarFilter (sosPhysicalImageReference_monotone a₀.1), Finset.mem_filter]
    refine ⟨hR₁ r ((le_max_left _ _).trans hR) (Finset.mem_image_of_mem _ h'), ?_⟩
    rw [← hf]
    exact faceTile_mem (φ := ψ) (C.fixesFaces M hpatch f h')
  have hcoords (i : Fin 3) :
      ∃ f ∈ orientedReferenceFaces ψ.spin, SosFinitePlanarHistory.faceTile f ∈ D.tiles ∧
        cubeCoord f.1.1 i = cubeCoord c i := by
    obtain ⟨f,hf,he⟩ := C.coordinates i
    exact ⟨f,C.fixesFaces M hpatch f hf,htiles f hf,he⟩
  have hcol := C.columnHeight_eq M hpatch hM
  have he : columnReferenceFace φ.spin z = columnReferenceFace ψ.spin z := by
    unfold columnReferenceFace
    rw [hcol]
  have hcoltile : SosFinitePlanarHistory.faceTile (columnReferenceFace ψ.spin z) ∈ D.tiles := by
    rw [← he]
    exact htiles _ C.column
  have hquery : (SosFinitePlanarHistory.faceTile (columnReferenceFace ψ.spin z)).1 ∈ p.2.1 := by
    rw [C.query, sosCommonLiftColumnWindow, ← he]
    exact Finset.mem_singleton_self _
  have hflag := sosPhysicalChartCompleteObservation_palmMatchingFlags S B hM D p.2.1 p.2.2
    hF c hcoords hcoltile hquery
  rw [C.value_eq M hpatch hM]
  apply Prod.ext
  · have hheight := sosPalmPlanarReference_height_eq M hM z
    change y.2.1 z = TiltedIsing.columnHeight ψ.spin z
    rw [show y.2.1 = sosPhysicalTripleOfAtom S 2 from
      congrArg Prod.fst (sosMarkedColumnObservation_on_atom S), hheight,
      sosPhysicalPalmAtomMatching_referenceHeight]
  · exact hflag.symm

end
end TiltedIsing.Impl.Transfer
end
