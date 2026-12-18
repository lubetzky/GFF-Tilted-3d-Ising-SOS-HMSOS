-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalMarkedReadout
public import TiltedIsing.Impl.Transfer.SosPhysicalHistoryLaw
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitEmbeddedDecoder

/-! # Comparison with the complete marked SOS histories

§6.4 [`sec:sos-physical-limit`]. The two flags used by the physical decoder are exactly
those of the marked components selected by the source column carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Read the complete planar carrier through each reference face.
An absent carrier contributes no changes in either stage. The reference
and all selected histories use the same physical lift, §6.4 [`sec:sos-physical-limit`]. -/
def sosMarkedReadoutOfPlanarColumns (φ : PlanarFootprintReference)
    (component : Square → Option (SosFinitePlanarHistory φ)) : SosMarkedColumnReadout :=
  (TiltedIsing.columnHeight φ.spin, fun c =>
    match component (squareOfCube c) with
    | none => (false, false)
    | some h =>
      (decide (h.intermediate.1 c ≠ φ.spin c),
        decide (h.finalState.1 c ≠ h.intermediate.1 c)))

/-- Each selected planar carrier gives actual graph heights on its column.
Both flags are read relative to their own stage reference. -/
theorem sosMarkedReadoutOfPlanarColumns_isGraph (φ : PlanarFootprintReference)
    (component : Square → Option (SosFinitePlanarHistory φ)) :
    ∃ p : SosPhysicalTriple,
      sosMarkedReadoutOfPlanarColumns φ component = sosMarkedColumnReadoutOfTriple p := by
  let p : SosPhysicalTriple := fun j z =>
    if j = 2 then TiltedIsing.columnHeight φ.spin z else
    match component z with
    | none => TiltedIsing.columnHeight φ.spin z
    | some h =>
      if j = 0 then TiltedIsing.columnHeight h.finalState.1 z
      else TiltedIsing.columnHeight h.intermediate.1 z
  refine ⟨p, Prod.ext rfl ?_⟩
  funext c
  obtain ⟨x,y,k⟩ := c
  have hφ := sosColumnCarrier_verticalGraph φ.spin (φ.ends 2)
    (planarHistory_reference_orders φ).2.2 (x,y) k
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  cases hcomponent : component (x,y) with
  | none =>
    simp [sosMarkedReadoutOfPlanarColumns, sosMarkedColumnReadoutOfTriple, p,
      squareOfCube, hcomponent, h02, h12]
  | some h =>
    have hmid := sosColumnCarrier_verticalGraph h.intermediate.1
      (planarHistory_state_ends h.intermediate 2 (φ.ends 2))
      h.spinConstraints.2.2.2.1 (x,y) k
    have hfinal := sosColumnCarrier_verticalGraph h.finalState.1
      (planarHistory_state_ends h.finalState 2 (φ.ends 2))
      h.spinConstraints.2.2.2.2 (x,y) k
    simp [sosMarkedReadoutOfPlanarColumns, sosMarkedColumnReadoutOfTriple, p, squareOfCube,
      hcomponent, h02, h12, h10, hφ, hmid, hfinal]

/-- A common translate changes the reference height by the common vertical
offset and translates both change flags by the same cube vector. -/
theorem sosMarkedColumnHistoryReadout_translate
    {n Θ₁ Θ₂ : ℕ+} (H : PhysicalSosHeightClass n Θ₁ Θ₂) (v : Cube) :
    sosMarkedColumnReadoutOfTriple
        (physicalSosHistoryHeights (physicalHmsosTranslate v H.1)) =
      (physicalHmsosTranslate v
        (sosMarkedColumnReadoutOfTriple (physicalSosHistoryHeights H.1)).1,
        fun c => (sosMarkedColumnReadoutOfTriple (physicalSosHistoryHeights H.1)).2 (c - v)) := by
  have ht := physicalSosHistoryHeights_translate n Θ₁ Θ₂ H.1 H.2 v
  apply Prod.ext
  · exact ht 2
  · funext c
    rcases c with ⟨x,y,k⟩
    simp only [sosMarkedColumnReadoutOfTriple, ht, physicalHmsosTranslate,
      Prod.sub_def, sub_lt_iff_lt_add]

/-- In the volume-selected lift, the readout is the projection of the
actual complete marked list through the selected column tile. -/
theorem sosPeriodicMarkedColumnFlags_eq_historyReadout
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂)
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M))
    (z : Square) (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hA : (sosLocalityFacePeriodicTile n Θ₁ Θ₂
      (columnReferenceFace (sosPhysicalImageReference M).1 z)).1 ∈ A)
    (k : ℤ) :
    sosPeriodicMarkedColumnFlags (sosLocalHistoryList B A h)
      (sosLocalityFacePeriodicTile n Θ₁ Θ₂
        (columnReferenceFace (sosPhysicalImageReference M).1 z)) (z.1,z.2,k) =
      (sosMarkedColumnReadoutOfTriple
        (physicalSosHistoryHeights (sosPhysicalMatchingFiberOfHistory M h).1.1)).2
        (z.1,z.2,k) := by
  let S := sosPhysicalMatchingFiberOfHistory M h
  let p := physicalSosHistoryHeights S.1.1
  let c : Cube := (z.1,z.2,k)
  have hsp := sosPhysicalMatchingFiberOfHistory_spins M h
  have h₀ : occupiedCubeConfiguration (p 0) = h.finalSurface := hsp.1
  have h₁ : occupiedCubeConfiguration (p 1) = h.intermediate := hsp.2
  have h₂ : occupiedCubeConfiguration (p 2) = (sosPhysicalImageReference M).1 := by
    change occupiedCubeConfiguration (physicalSosFinalHeight S.1.1) = _
    rw [S.2]
    exact (diagonalTilingVolumeLift_t1_fixed n Θ₁ Θ₂ M.1 M.2).symm
  rw [sosPeriodicMarkedColumnFlags_eq B h z A hA k]
  change (decide (h.intermediate c ≠ (sosPhysicalImageReference M).1 c),
    decide (h.finalSurface c ≠ h.intermediate c)) =
      (decide (occupiedCubeConfiguration (p 1) c ≠ occupiedCubeConfiguration (p 2) c),
        decide (occupiedCubeConfiguration (p 0) c ≠ occupiedCubeConfiguration (p 1) c))
  rw [h₀,h₁,h₂]

/-- On an embedded chart the flags used by the periodic decoder are
the flags of the planar history in the same physical column. The finite
chart needs only the two transition cubes of each updated stage. -/
theorem sosPeriodicMarkedColumnFlags_eq_planar_of_copy
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} {L U : Fin 3 → ℤ}
    (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (h : SosLocalPlanarHistory φ (planarHistory_boxWindow L U : Set Cube))
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (z : Square)
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (hA : (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)).1 ∈ A)
    (hcut : ∀ u ∈ ({h.intermediate.1,h.finalState.1} : Finset (Cube → Bool)),
      ∀ k ∈ ({TiltedIsing.columnHeight u z - 1,TiltedIsing.columnHeight u z} : Finset ℤ),
        (z.1,z.2,k) ∈ G.neighborWindow) (k : ℤ) :
    sosPeriodicMarkedColumnFlags (sosLocalHistoryList B A ((G.localEquiv φ hφ) h).1)
        (sosLocalityFacePeriodicTile n Θ₁ Θ₂ (columnReferenceFace φ.1 z)) (z.1,z.2,k) =
      (decide (decide (k < TiltedIsing.columnHeight h.intermediate.1 z) ≠
          decide (k < TiltedIsing.columnHeight φ.1 z)),
        decide (decide (k < TiltedIsing.columnHeight h.finalState.1 z) ≠
          decide (k < TiltedIsing.columnHeight h.intermediate.1 z))) := by
  let p := ((G.localEquiv φ hφ) h).1
  have heights := (sosPeriodicMarkedColumnHeights_eq B p z A hA).symm.trans
    (sosPeriodicMarkedColumnHeights_eq_planar_of_copy G φ hφ h B z A hA hcut)
  have hfinal := congrArg (fun t : ℤ × ℤ × ℤ => t.1) heights
  have hmid := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) heights
  have hGφ : IsGraphConfiguration φ.1 := graphConfiguration_of_verticalAntitone _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ φ.2.choose_spec 2) hφ.2.2
  have hGS : IsGraphConfiguration p.finalSurface := graphConfiguration_of_verticalAntitone _
    (hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ _ p.finalPeriodic.choose_spec 2) p.finalSos
  change TiltedIsing.columnHeight p.finalSurface z = TiltedIsing.columnHeight h.finalState.1 z at hfinal
  change TiltedIsing.columnHeight p.intermediate z = TiltedIsing.columnHeight h.intermediate.1 z at hmid
  rw [sosPeriodicMarkedColumnFlags_eq B p z A hA k,
    hGφ z k, p.intermediateHmsos.1 z k, hGS z k, hfinal, hmid]

/-- The actual Palm atom's readout agrees with the complete periodic
history marks after the common diagonal change of lift. -/
theorem sosMarkedColumnObservation_eq_periodicHistory
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : PhysicalSosRoot n Θ₁ Θ₂) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    let q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ :=
      Quotient.mk _ (physicalSosPalmCommonRoot S).1
    let a := (sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂).symm q
    ∃ d : ℤ, ∀ (z : Square) (k : ℤ)
      (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      let y : Square := (z.1 - d, z.2 - d)
      let t := sosLocalityFacePeriodicTile n Θ₁ Θ₂
        (columnReferenceFace (sosPhysicalImageReference a.1).1 y)
      t.1 ∈ A →
        (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S).2.2 (z.1,z.2,k) =
        sosPeriodicMarkedColumnFlags (sosLocalHistoryList B A a.2) t (y.1,y.2,k-d) := by
  let K := (physicalSosPalmCommonRoot S).1
  let q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ K
  let e := sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂
  let a := e.symm q
  let H := (sosPhysicalMatchingFiberOfHistory a.1 a.2).1
  have he : (Quotient.mk _ H : PhysicalSosDiagonalOrbit n Θ₁ Θ₂) = Quotient.mk _ K :=
    e.apply_symm_apply q
  obtain ⟨d, hd⟩ := Quotient.exact he
  have hh : K.1 = physicalHmsosTranslate (d,d,d) H.1 :=
    congrArg (fun K : PhysicalSosHeightClass n Θ₁ Θ₂ => K.1) hd
  refine ⟨d, fun z k A => ?_⟩
  dsimp only
  intro ht
  rw [sosMarkedColumnObservation_on_atom]
  change (sosMarkedColumnReadoutOfTriple (physicalSosHistoryHeights K.1)).2 (z.1,z.2,k) = _
  rw [hh, sosMarkedColumnHistoryReadout_translate H (d,d,d)]
  exact (sosPeriodicMarkedColumnFlags_eq_historyReadout a.1 B a.2 (z.1-d,z.2-d) A ht
    (k-d)).symm

end
end TiltedIsing.Impl.Transfer
end
