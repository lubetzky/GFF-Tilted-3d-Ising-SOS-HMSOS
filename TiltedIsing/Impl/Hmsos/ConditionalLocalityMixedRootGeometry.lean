-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityGoodCase
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprintConnectivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicReferenceMatching

/-! # Fixed rooted square blocks for mixed HMSOS components

The root block is centered at the transverse square of the unique reference face incident to a
reference triangle. Every support whose periodic footprint contains that triangle meets this
fixed 25-square block, including quotient footprints that wrap around the torus.
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

noncomputable local instance mixedRootSiteFintype (n Θ₁ Θ₂ : ℕ+) :
    Fintype (TransverseTorus n Θ₁ Θ₂) := by
  letI : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  exact Fintype.ofFinite _

noncomputable local instance mixedRootSiteDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- The 25 transverse roots assigned to a reference triangle by its incident reference face.
The subtraction convention matches the D + footprintOffsets definition of the footprint
neighborhood (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
@[expose] noncomputable def hmsosPeriodicMixedRootSquares {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    Finset (TransverseTorus n Θ₁ Θ₂) :=
  let center : TransverseTorus n Θ₁ Θ₂ :=
    QuotientAddGroup.mk (transverseProjection
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) x)).val.1)
  footprintOffsets.image fun t => center - QuotientAddGroup.mk t

/-- The fixed root block has at most 25 quotient squares, even when some offsets are identified.
-/
theorem hmsosPeriodicMixedRootSquares_card_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :
    (hmsosPeriodicMixedRootSquares φ x).card ≤ 25 := by
  calc
    (hmsosPeriodicMixedRootSquares φ x).card ≤ footprintOffsets.card := by
      unfold hmsosPeriodicMixedRootSquares
      exact Finset.card_image_le
    _ = 25 := footprintOffsets_card

private theorem hmsosPeriodicFaceAt_transverseClass_of_endpoint
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (q : SurfacePlaquette φ.spin)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (v : HexVertex)
    (hv : v = (surfacePlaquetteEdge φ.spin q).1 ∨
      v = (surfacePlaquetteEdge φ.spin q).2)
    (hx : x = quotientHex (diagonalLattice n Θ₁ Θ₂) v) :
    (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
      (transverseProjection
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) x)).val.1) :
      TransverseTorus n Θ₁ Θ₂) =
    QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
      (transverseProjection q.val.1) := by
  let L := diagonalLattice n Θ₁ Θ₂
  let x₀ := quotientHexRepresentative L x
  have hx₀ : quotientHex L x₀ = x := quotientHexRepresentative_spec L x
  have hclass : quotientHex L x₀ = quotientHex L v := hx₀.trans hx
  obtain ⟨⟨p, hp⟩, hc⟩ := (quotientHex_eq_iff L x₀ v).mp hclass
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  have hmove : x₀ = translateHex (diagProj γ) v := by
    apply Prod.ext
    · change x₀.1 = v.1 + diagonalPeriods n Θ₁ Θ₂ p
      rw [hp]
      abel
    · exact hc
  let q' := φ.translateFace γ hγ q
  have htranslate : surfacePlaquetteEdge φ.spin q' =
      (translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).1,
        translateHex (diagProj γ) (surfacePlaquetteEdge φ.spin q).2) :=
    plaquetteEdge_translate _ _ _
  have hq'inc : x₀ = (surfacePlaquetteEdge φ.spin q').1 ∨
      x₀ = (surfacePlaquetteEdge φ.spin q').2 := by
    rw [htranslate]
    simp only [Prod.fst, Prod.snd]
    rcases hv with h | h
    · exact Or.inl (hmove.trans (congrArg (translateHex (diagProj γ)) h))
    · exact Or.inr (hmove.trans (congrArg (translateHex (diagProj γ)) h))
  let hmatching := (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2
  obtain ⟨e, he, heuniq⟩ := hmatching.2 x₀
  have hq'mem : surfacePlaquetteEdge φ.spin q' ∈ surfacePlaquetteImage φ.spin := ⟨q', rfl⟩
  have hfaceMem : surfacePlaquetteEdge φ.spin (φ.faceAt x₀) ∈
      surfacePlaquetteImage φ.spin := ⟨φ.faceAt x₀, rfl⟩
  have hq'e : surfacePlaquetteEdge φ.spin q' = e := heuniq _ ⟨hq'mem, hq'inc⟩
  have hfaceInc : x₀ = (surfacePlaquetteEdge φ.spin (φ.faceAt x₀)).1 ∨
      x₀ = (surfacePlaquetteEdge φ.spin (φ.faceAt x₀)).2 := φ.faceAt_incident x₀
  have hfacee : surfacePlaquetteEdge φ.spin (φ.faceAt x₀) = e :=
    heuniq _ ⟨hfaceMem, hfaceInc⟩
  have hface : q' = φ.faceAt x₀ :=
    (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1
      (hq'e.trans hfacee.symm)
  have hbase : q'.val.1 = (φ.faceAt x₀).val.1 :=
    congrArg (fun z : SurfacePlaquette φ.spin => z.val.1) hface
  have hbaseTranslate : q'.val.1 = q.val.1 + γ := by rfl
  have htransverse : transverseProjection ((φ.faceAt x₀).val.1) =
      transverseProjection q.val.1 + transverseProjection γ := by
    rw [← hbase, hbaseTranslate, map_add]
  have hperiod : transverseProjection γ ∈ transverseLattice n Θ₁ Θ₂ := ⟨p, rfl⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change transverseProjection ((φ.faceAt x₀).val.1) -
      transverseProjection q.val.1 ∈ transverseLattice n Θ₁ Θ₂
  rw [htransverse]
  simpa using hperiod

/-- Any support with a footprint endpoint at x meets the fixed transverse root block of x.
The face translating into faceAt x is obtained from uniqueness of the periodic reference
matching, rather than from a chosen lift of the support.
-/
theorem hmsosPeriodicFootprintSupport_meets_rootSquares {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hx : x ∈ periodicPatternSupport n Θ₁ Θ₂ (periodicFootprintPattern φ D)) :
    ∃ v ∈ D, v ∈ hmsosPeriodicMixedRootSquares φ x := by
  classical
  let L := diagonalLattice n Θ₁ Θ₂
  let x₀ := quotientHexRepresentative L x
  simp only [periodicPatternSupport, Finset.mem_biUnion, Finset.mem_insert,
    Finset.mem_singleton] at hx
  rcases hx with ⟨t, ht, hxt⟩
  have ht' : t ∈ periodicFootprintTiles φ D := by
    simpa only [← periodicFootprintPattern_coe, Finset.mem_coe] using ht
  rcases ht' with ⟨q, hq, rfl⟩
  have hendpoints := surfaceFace_project_endpoints n Θ₁ Θ₂ φ.spin q
  have hinc : x = quotientHex L (surfacePlaquetteEdge φ.spin q).1 ∨
      x = quotientHex L (surfacePlaquetteEdge φ.spin q).2 := by
    rcases hxt with hxt | hxt
    · exact Or.inl (hxt.trans hendpoints.1)
    · exact Or.inr (hxt.trans hendpoints.2)
  rcases hinc with hinc | hinc
  · have hcenter := hmsosPeriodicFaceAt_transverseClass_of_endpoint φ q x
      (surfacePlaquetteEdge φ.spin q).1 (Or.inl rfl) hinc
    have hqface : (QuotientAddGroup.mk (transverseProjection q.val.1) :
        TransverseTorus n Θ₁ Θ₂) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
      change (QuotientAddGroup.mk (transverseProjection q.val.1) ∈
          periodicFootprintNeighborhood n Θ₁ Θ₂ D) ∧ _
        at hq
      exact hq.1
    rw [← hcenter] at hqface
    change QuotientAddGroup.mk (transverseProjection
      (φ.faceAt x₀).val.1) ∈
        D.biUnion (fun v => footprintOffsets.image
          (fun t => v + QuotientAddGroup.mk t)) at hqface
    obtain ⟨v, hvD, hvcenter⟩ := Finset.mem_biUnion.mp hqface
    obtain ⟨t, htOffset, hvt⟩ := Finset.mem_image.mp hvcenter
    have hvt' : QuotientAddGroup.mk (transverseProjection
        (φ.faceAt x₀).val.1) =
        v + QuotientAddGroup.mk t := by
      simpa [QuotientAddGroup.mk_add] using hvt.symm
    have hveq : v = QuotientAddGroup.mk (transverseProjection
        (φ.faceAt x₀).val.1) - QuotientAddGroup.mk t := by
      rw [hvt']
      abel
    refine ⟨v, hvD, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨t, htOffset, by simpa [hmsosPeriodicMixedRootSquares, x₀] using hveq.symm⟩
  · have hcenter := hmsosPeriodicFaceAt_transverseClass_of_endpoint φ q x
      (surfacePlaquetteEdge φ.spin q).2 (Or.inr rfl) hinc
    have hqface : (QuotientAddGroup.mk (transverseProjection q.val.1) :
        TransverseTorus n Θ₁ Θ₂) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
      change (QuotientAddGroup.mk (transverseProjection q.val.1) ∈
          periodicFootprintNeighborhood n Θ₁ Θ₂ D) ∧ _
        at hq
      exact hq.1
    rw [← hcenter] at hqface
    change QuotientAddGroup.mk (transverseProjection
      (φ.faceAt x₀).val.1) ∈
        D.biUnion (fun v => footprintOffsets.image
          (fun t => v + QuotientAddGroup.mk t)) at hqface
    obtain ⟨v, hvD, hvcenter⟩ := Finset.mem_biUnion.mp hqface
    obtain ⟨t, htOffset, hvt⟩ := Finset.mem_image.mp hvcenter
    have hvt' : QuotientAddGroup.mk (transverseProjection
        (φ.faceAt x₀).val.1) =
        v + QuotientAddGroup.mk t := by
      simpa [QuotientAddGroup.mk_add] using hvt.symm
    have hveq : v = QuotientAddGroup.mk (transverseProjection
        (φ.faceAt x₀).val.1) - QuotientAddGroup.mk t := by
      rw [hvt']
      abel
    refine ⟨v, hvD, ?_⟩
    apply Finset.mem_image.mpr
    exact ⟨t, htOffset, by simpa [hmsosPeriodicMixedRootSquares, x₀] using hveq.symm⟩

end TiltedIsing.Impl.Hmsos

end
