-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityActivity
public import TiltedIsing.Impl.RG.PeriodicLocalityGamma
public import TiltedIsing.Impl.Lattice.IntrinsicLift
public import TiltedIsing.Impl.Tetris.DotArrow

/-!
# Intrinsic torus pattern transport for periodic locality

The common torus pattern used in `lem:periodic-locality` is re-expressed on the
existing unordered quotient-lozenge carrier. This is the bridge from the
reference-face encoding used by periodic activities to the connected pattern
carrier used by the intrinsic-lift theorem (Lemma 4.10 [`lem:periodic-locality`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Lattice
open TiltedIsing.Impl.Tetris

noncomputable section

local instance periodicLocalityTransportTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

local instance periodicLocalityTransportTransverseDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

local instance periodicLocalityTransportSupportDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (Finset (TransverseTorus n Θ₁ Θ₂)) := Classical.decEq _

local instance periodicLocalityTransportVertexDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- A finite tile pattern selected from a periodic reference is a subpattern
of its descended honeycomb matching. This converts the source occurrence
condition into `TorusSurfacePattern` without changing its tile carrier. -/
def periodicReferenceTorusPattern {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) :
    TorusSurfacePattern φ.matching := by
  classical
  refine ⟨periodicTilePattern n Θ₁ Θ₂ P, ?_⟩
  intro e he
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨a, ha, htile⟩ := hP hq
  obtain ⟨face, rfl⟩ := ha
  have hadj : honeycomb.Adj (surfacePlaquetteEdge φ.spin face).1
      (surfacePlaquetteEdge φ.spin face).2 := by
    exact plaquetteEdge_adj face.val.1 face.val.2
  have horient : φ.matching.val (surfacePlaquetteEdge φ.spin face).1 =
      edgeOrientation (surfacePlaquetteEdge φ.spin face).1
        (surfacePlaquetteEdge φ.spin face).2 :=
    φ.matching_agreement (surfacePlaquetteEdge φ.spin face) ⟨face, rfl⟩
  have hproject := projectPeriodicTile_orientation n Θ₁ Θ₂ φ.matching hadj horient
  rw [← htile]
  change s((projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin face)).1,
      quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
        (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin face)).1
        (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin face)).2) ∈ _
  apply SimpleGraph.Subgraph.mem_edgeSet.mpr
  change quotientNeighbor (diagonalLattice n Θ₁ Θ₂)
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin face)).1
      (φ.matching.val (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂)
        (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin face)).1)) = _
  rw [← hproject]

/-- The decoded triangle support of the common pattern is the same support
used by the honeycomb torus graph. -/
theorem periodicReferenceTorusPattern_support {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin) :
    TorusPatterns.lozengePatternSupport
        (periodicReferenceTorusPattern φ P hP).val =
      periodicPatternSupport n Θ₁ Θ₂ P := by
  exact periodicTilePattern_support n Θ₁ Θ₂ P

private theorem torusLozengeSupport_eq_finset
    {L : AddSubgroup HexCoord}
    (P : Finset (Sym2 (QuotientHexVertex L))) :
    torusLozengeSupport P = (TorusPatterns.lozengePatternSupport P : Set _) := by
  ext v
  simp [torusLozengeSupport, TorusPatterns.lozengePatternSupport]

/-- Conditional bridge to the intrinsic lift. The source-level proof
must discharge the two `GammaCompatibleMatching` assumptions from the
physical-period reference structures; this helper is not the node result. -/
theorem periodicReference_intrinsicLift_of_gammaCompatible {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (hφ : GammaCompatibleMatching n Θ₁ Θ₂ φ.matching)
    (hψ : GammaCompatibleMatching n Θ₁ Θ₂ ψ.matching) :
    ∃ k : ℤ, ∀ v : TorusPatternVertex
        (diagonalLattice n Θ₁ Θ₂)
        (periodicReferenceTorusPattern φ P hPφ).val,
      torusPatternFaceLift ψ.matching
          (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =
        torusPatternFaceLift φ.matching
          (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) + (k, k, k) := by
  have hpatterns :
      (periodicReferenceTorusPattern φ P hPφ).val =
        (periodicReferenceTorusPattern ψ P hPψ).val := rfl
  have hconnected : IsConnectedTorusLozengePattern
      (diagonalLattice n Θ₁ Θ₂)
      (periodicReferenceTorusPattern φ P hPφ).val := by
    have hconn' : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce
        (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected := by
      simpa [honeycombTorus] using hconn
    have hsupp : torusLozengeSupport
        (periodicReferenceTorusPattern φ P hPφ).val =
          (periodicPatternSupport n Θ₁ Θ₂ P : Set _) := by
      rw [torusLozengeSupport_eq_finset,
        periodicReferenceTorusPattern_support]
    constructor
    · have hne := hconn'.nonempty
      rcases hne with ⟨v⟩
      have hv : v.1 ∈ torusLozengeSupport
          (periodicReferenceTorusPattern φ P hPφ).val := by
        rw [hsupp]
        exact v.2
      exact ⟨v.1, hv⟩
    · rw [hsupp]
      exact hconn'
  obtain ⟨hlift, _, _⟩ := intrinsicLift n Θ₁ Θ₂ φ.matching ψ.matching
    hφ hψ (periodicReferenceTorusPattern φ P hPφ)
    (periodicReferenceTorusPattern ψ P hPψ) hpatterns hconnected
  obtain ⟨k, hk⟩ := hlift
  exact ⟨k, hk⟩

/-- The intrinsic-lift comparison for physical periodic references, with the
matching-period hypotheses derived from each reference's physical periods
(Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_intrinsicLift {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ k : ℤ, ∀ v : TorusPatternVertex
        (diagonalLattice n Θ₁ Θ₂)
        (periodicReferenceTorusPattern φ P hPφ).val,
      torusPatternFaceLift ψ.matching
          (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =
        torusPatternFaceLift φ.matching
          (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) + (k, k, k) := by
  exact periodicReference_intrinsicLift_of_gammaCompatible φ ψ P hPφ hPψ hconn
    φ.gammaCompatibleMatching ψ.gammaCompatibleMatching

/-- The intrinsic lift induces the same translation on the transverse columns
of every triangle in the common pattern (the proof of Lemma 4.10 [`lem:periodic-locality`]). This is the support
reindexing used for candidate defects. -/
theorem periodicReference_intrinsicLift_columns {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ k : ℤ,
      (∀ v : TorusPatternVertex (diagonalLattice n Θ₁ Θ₂)
          (periodicReferenceTorusPattern φ P hPφ).val,
        torusPatternFaceLift ψ.matching
            (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =
          torusPatternFaceLift φ.matching
            (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) + (k, k, k)) ∧
      (∀ v : TorusPatternVertex (diagonalLattice n Θ₁ Θ₂)
          (periodicReferenceTorusPattern φ P hPφ).val,
        periodicLocalityColumnTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
            (QuotientAddGroup.mk (transverseProjection
              (torusPatternFaceLift φ.matching
                (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))) =
          QuotientAddGroup.mk (transverseProjection
            (torusPatternFaceLift ψ.matching
              (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))) := by
  obtain ⟨k, hk⟩ := periodicReference_intrinsicLift φ ψ P hPφ hPψ hconn
  refine ⟨k, hk, ?_⟩
  intro v
  have hcolumn := congrArg (fun c : ℤ × ℤ × ℤ => c.2) (hk v)
  change transverseProjection (torusPatternFaceLift ψ.matching
        (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) =
      transverseProjection (torusPatternFaceLift φ.matching
        (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) + (k, k) at hcolumn
  calc
    periodicLocalityColumnTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) k
        (QuotientAddGroup.mk (transverseProjection
          (torusPatternFaceLift φ.matching
            (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))))) =
        QuotientAddGroup.mk (transverseProjection
          (torusPatternFaceLift φ.matching
            (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) +
          QuotientAddGroup.mk (k, k) := rfl
    _ = QuotientAddGroup.mk (transverseProjection
          (torusPatternFaceLift φ.matching
            (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) + (k, k)) := by simp
    _ = QuotientAddGroup.mk (transverseProjection
          (torusPatternFaceLift ψ.matching
            (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))) := by rw [hcolumn]

private theorem periodicReference_faceAt_representative_orientation
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (t : PeriodicTile n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin)
    (ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) = t) :
    (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 = t.2 := by
  have hadj : honeycomb.Adj (surfacePlaquetteEdge φ.spin q).1
      (surfacePlaquetteEdge φ.spin q).2 := plaquetteEdge_adj q.val.1 q.val.2
  have horient := φ.matching_agreement (surfacePlaquetteEdge φ.spin q) ⟨q, rfl⟩
  have hproject := projectPeriodicTile_orientation n Θ₁ Θ₂ φ.matching hadj horient
  rw [ht] at hproject
  have hface : (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
      φ.matching.val (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1) := by
    change (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
      φ.orientation (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)
    exact (φ.orientation_of_face _ _ (φ.faceAt_incident _)).symm
  exact hface.trans hproject.symm

/-- The face selected at the representative black triangle projects to the
same torus tile as any reference face over that tile (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
private theorem periodicReference_faceAt_projects_to_tile
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (t : PeriodicTile n Θ₁ Θ₂) (q : SurfacePlaquette φ.spin)
    (ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) = t) :
    projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1))) = t := by
  let b := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1
  let q₀ := φ.faceAt b
  have hblack : b.2 = true := by
    have htb := projectPeriodicTile_black n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin q) (plaquetteEdge_adj q.val.1 q.val.2)
    have hrep := congrArg Prod.snd
      (quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) t.1)
    simpa [b, quotientHex] using hrep.trans (congrArg Prod.fst ht ▸ htb)
  have hbeq : b = blackVertex b.1 := by
    apply Prod.ext
    · rfl
    · exact hblack
  have hwhite : (surfacePlaquetteEdge φ.spin q₀).2.2 = false := by
    rcases q₀ with ⟨⟨c, i⟩, hq₀⟩
    fin_cases i <;> rfl
  have hfirst : (surfacePlaquetteEdge φ.spin q₀).1 = b := by
    rcases φ.faceAt_incident b with h | h
    · exact h.symm
    · have hc := congrArg Prod.snd h
      rw [hwhite, hblack] at hc
      exact False.elim (by simpa using hc)
  have hanchor :
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q₀)).1 = t.1 := by
    calc
      _ = quotientHex (diagonalLattice n Θ₁ Θ₂) b := by
        simp [projectPeriodicTile, hfirst, hblack]
      _ = t.1 := quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) t.1
  have hadj : honeycomb.Adj (surfacePlaquetteEdge φ.spin q₀).1
      (surfacePlaquetteEdge φ.spin q₀).2 := plaquetteEdge_adj q₀.val.1 q₀.val.2
  have horient := projectPeriodicTile_orientation n Θ₁ Θ₂ φ.matching hadj
    (φ.matching_agreement (surfacePlaquetteEdge φ.spin q₀) ⟨q₀, rfl⟩)
  have hfaceOrient := periodicReference_faceAt_representative_orientation φ t q ht
  have hmatchOrient : φ.matching.val b = t.2 := by
    change φ.orientation b = t.2
    simpa [b, PeriodicFootprintReference.orientation] using hfaceOrient
  have horient' :
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q₀)).2 = t.2 := by
    rw [horient, hanchor]
    exact hmatchOrient
  simpa [b, q₀] using Prod.ext hanchor horient'

/-- The actual reference faces over every tile of a common connected pattern
are carried by one diagonal translation. The two reference-wide normalization
offsets are absorbed into the translation parameter (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_faceAt_intrinsicTranslation {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, ∀ t ∈ P,
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
          (K, K, K) := by
  obtain ⟨j, hLift⟩ := periodicReference_intrinsicLift φ ψ P hPφ hPψ hconn
  let K := j + ψ.diagonalHeight 0 - φ.diagonalHeight 0
  refine ⟨K, ?_⟩
  intro t ht
  obtain ⟨eφ, heφ, htφ⟩ := hPφ ht
  obtain ⟨qφ, rfl⟩ := heφ
  obtain ⟨eψ, heψ, htψ⟩ := hPψ ht
  obtain ⟨qψ, rfl⟩ := heψ
  let b := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1
  have htBlack : t.1.2 = true := by
    have hblack := projectPeriodicTile_black n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin qφ) (plaquetteEdge_adj qφ.val.1 qφ.val.2)
    rw [htφ] at hblack
    exact hblack
  have hbBlack : b.2 = true := by
    have hrep := congrArg Prod.snd (quotientHexRepresentative_spec
      (diagonalLattice n Θ₁ Θ₂) t.1)
    simpa [b, quotientHex] using hrep.trans htBlack
  have hbEq : b = blackVertex b.1 := by
    apply Prod.ext
    · rfl
    · exact hbBlack
  have horφ : (φ.faceAt b).val.2 = t.2 := by
    simpa [b] using periodicReference_faceAt_representative_orientation φ t qφ htφ
  have horψ : (ψ.faceAt b).val.2 = t.2 := by
    simpa [b] using periodicReference_faceAt_representative_orientation ψ t qψ htψ
  have hvsupp : t.1 ∈ periodicPatternSupport n Θ₁ Θ₂ P :=
    (mem_periodicPatternSupport_iff n Θ₁ Θ₂ P t.1).mpr
      ⟨t, ht, Or.inl rfl⟩
  have hpatternSupport : t.1 ∈ torusLozengeSupport
      (periodicReferenceTorusPattern φ P hPφ).val := by
    rw [torusLozengeSupport_eq_finset, periodicReferenceTorusPattern_support]
    exact hvsupp
  let v : TorusPatternVertex (diagonalLattice n Θ₁ Θ₂)
      (periodicReferenceTorusPattern φ P hPφ).val := ⟨t.1, hpatternSupport⟩
  have hmatchingLift := hLift v
  have hcanonicalLift : matchingFaceCube ψ.matching b.1 =
      matchingFaceCube φ.matching b.1 + (j, j, j) := by
    have hφ : torusPatternFaceLift φ.matching
          (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =
        matchingFaceCube φ.matching b.1 := by
      simp [torusPatternFaceLift, v, b, hbBlack]
    have hψ : torusPatternFaceLift ψ.matching
          (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) =
        matchingFaceCube ψ.matching b.1 := by
      simp [torusPatternFaceLift, v, b, hbBlack]
    rw [hφ, hψ] at hmatchingLift
    exact hmatchingLift
  have hcubeφ : (φ.faceAt b).val.1 =
      matchingFaceCube φ.matching b.1 +
        (φ.diagonalHeight 0, φ.diagonalHeight 0, φ.diagonalHeight 0) := by
    rw [hbEq]
    exact φ.faceAt_black_cube_eq b.1
  have hcubeψ : (ψ.faceAt b).val.1 =
      matchingFaceCube ψ.matching b.1 +
        (ψ.diagonalHeight 0, ψ.diagonalHeight 0, ψ.diagonalHeight 0) := by
    rw [hbEq]
    exact ψ.faceAt_black_cube_eq b.1
  refine ⟨horφ.trans horψ.symm, ?_⟩
  calc
    (ψ.faceAt b).val.1 = matchingFaceCube ψ.matching b.1 +
        (ψ.diagonalHeight 0, ψ.diagonalHeight 0, ψ.diagonalHeight 0) := hcubeψ
    _ = (matchingFaceCube φ.matching b.1 + (j, j, j)) +
        (ψ.diagonalHeight 0, ψ.diagonalHeight 0, ψ.diagonalHeight 0) := by rw [hcanonicalLift]
    _ = (φ.faceAt b).val.1 + (K, K, K) := by
      rw [hcubeφ]
      ext <;> dsimp [K] <;> ring

/-- The reference column heights agree up to the intrinsic diagonal shift on
the whole radius-two candidate neighborhood, provided its selected footprint
lies in the common torus pattern (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_columnHeight_shift_of_footprint_fixed_translation
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
          (K, K, K))
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : (periodicFootprintPattern φ D : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂))) :
    ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K := by
  intro x hx
  have hdotmem := footprintDot_mem φ D x hx
  let qφ := φ.dot x
  let t := projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin qφ)
  have htPattern : t ∈ periodicFootprintPattern φ D := by
    rw [← Finset.mem_coe, periodicFootprintPattern_coe]
    exact ⟨qφ, hdotmem, rfl⟩
  have htPatternSet : t ∈ (periodicFootprintPattern φ D : Set _) := by
    change t ∈ periodicFootprintPattern φ D
    exact htPattern
  have htP : t ∈ P := hD htPatternSet
  obtain ⟨eψ, heψ, htileψ⟩ := hPψ htP
  obtain ⟨qψ, rfl⟩ := heψ
  let b := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1
  let qφ₀ := φ.faceAt b
  let qψ₀ := ψ.faceAt b
  have htileφ₀ : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin qφ₀) = t :=
    periodicReference_faceAt_projects_to_tile φ t qφ rfl
  have htileψ₀ : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge ψ.spin qψ₀) = t :=
    periodicReference_faceAt_projects_to_tile ψ t qψ htileψ
  have hfaceAt := hface t htP
  have hperiod : ∃ γ ∈ physicalLattice n Θ₁ Θ₂,
      qφ.val.1 = qφ₀.val.1 + γ ∧ qφ.val.2 = qφ₀.val.2 :=
    (φ.projectFace_eq_iff qφ qφ₀).mp (rfl.trans htileφ₀.symm)
  obtain ⟨γ, hγ, hqcube, hqorient⟩ := hperiod
  let qψ' := ψ.translateFace γ hγ qψ₀
  have hcube : qψ'.val.1 = qφ.val.1 + (K, K, K) := by
    change qψ₀.val.1 + γ = qφ.val.1 + (K, K, K)
    rw [hfaceAt.2, hqcube]
    dsimp [qφ₀, b]
    abel_nf
  have horient : qψ'.val.2 = 0 := by
    change qψ₀.val.2 = 0
    calc
      qψ₀.val.2 = qφ₀.val.2 := hfaceAt.1.symm
      _ = qφ.val.2 := hqorient.symm
      _ = 0 := by simp [qφ, PeriodicFootprintReference.dot]
  have hcolumn : transverseProjection qψ'.val.1 = x + (K, K) := by
    have hc := congrArg transverseProjection hcube
    change transverseProjection qψ'.val.1 =
        transverseProjection qφ.val.1 + (K, K) at hc
    simpa [qφ, PeriodicFootprintReference.dot, transverseProjection] using hc
  have hdot : qψ' = ψ.dot (x + (K, K)) := by
    rcases ψ.face_in_column qψ' (x + (K, K)) hcolumn with h | h
    · exact h
    · obtain ⟨d, hd, _⟩ := h
      have hzero : qψ'.val.2 = 0 := horient
      rw [hzero] at hd
      fin_cases d <;> simp at hd
  have hheight := congrArg Prod.fst hcube
  rw [hdot] at hheight
  change ψ.height (x + (K, K)) - 1 =
    (φ.height x - 1) + K at hheight
  omega

theorem periodicReference_columnHeight_shift_of_footprint
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : (periodicFootprintPattern φ D : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂))) :
    ∃ K : ℤ, ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K := by
  obtain ⟨K, hface⟩ := periodicReference_faceAt_intrinsicTranslation
    φ ψ P hPφ hPψ hconn
  exact ⟨K, periodicReference_columnHeight_shift_of_footprint_fixed_translation
    φ ψ P hPφ hPψ hconn K hface D hD⟩

/-- The local height correspondence gives the corresponding equality of
reference spins on every cube over the footprint neighborhood (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_spin_shift_of_localHeight
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (K : ℤ)
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K)
    (c : Cube)
    (hc : QuotientAddGroup.mk (transverseProjection c) ∈
      periodicFootprintNeighborhood n Θ₁ Θ₂ D) :
    ψ.spin (c + (K, K, K)) = φ.spin c := by
  classical
  rcases c with ⟨z, ⟨x, y⟩⟩
  have hh := hheight (x, y) (by simpa [transverseProjection] using hc)
  change ψ.spin (z + K, x + K, y + K) = φ.spin (z, x, y)
  rw [ψ.graph (x + K, y + K) (z + K), φ.graph (x, y) z]
  change ψ.height (x + K, y + K) = φ.height (x, y) + K at hh
  rw [hh]
  have hlt : z + K < φ.height (x, y) + K ↔ z < φ.height (x, y) := by omega
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq] using hlt

/-- The same local height correspondence in the inverse translated footprint
neighborhood (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_localHeight_inverse
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (K : ℤ)
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K)
    (y : HexCoord)
    (hy : QuotientAddGroup.mk y ∈ periodicFootprintNeighborhood n Θ₁ Θ₂
      (periodicLocalitySupportTranslation K D)) :
    φ.height (y + (-K, -K)) = ψ.height y - K := by
  have hy' := hy
  rw [periodicFootprintNeighborhood_translate] at hy'
  obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy'
  have hinv : periodicLocalityColumnTranslation
        (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K
        (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
          (y + (-K, -K))) =
      QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) y := by
    change QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)
          (y + (-K, -K)) +
        QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (K, K) = _
    rw [← QuotientAddGroup.mk_add]
    congr 1
    ext <;> simp
  have hxEq : x = QuotientAddGroup.mk (y + (-K, -K)) :=
    (periodicLocalityColumnTranslation K).injective (hxy.trans hinv.symm)
  have hmem : QuotientAddGroup.mk (y + (-K, -K)) ∈
      periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
    rw [← hxEq]
    exact hx
  have hh := hheight (y + (-K, -K)) hmem
  have hcoord : y + (-K, -K) + (K, K) = y := by ext <;> simp
  rw [hcoord] at hh
  omega

/-- Every selected footprint face moves with the intrinsic diagonal lift when
the reference heights agree on its radius-two neighborhood (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_footprintFace_translate_of_localHeight
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (K : ℤ)
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K)
    (q : SurfacePlaquette φ.spin) (hq : q ∈ periodicFootprintFaces φ D) :
    ∃ r : SurfacePlaquette ψ.spin,
      r.val.1 = q.val.1 + (K, K, K) ∧ r.val.2 = q.val.2 ∧
        r ∈ periodicFootprintFaces ψ (periodicLocalitySupportTranslation K D) := by
  classical
  have hq0 := hq
  let q₀ := q
  simp only [periodicFootprintFaces, Set.mem_setOf_eq] at hq
  rcases q with ⟨⟨c, i⟩, hqsurface⟩
  have hbase : QuotientAddGroup.mk (transverseProjection c) ∈
      periodicFootprintNeighborhood n Θ₁ Θ₂ D := hq.1
  have hend : QuotientAddGroup.mk (transverseProjection (c + TiltedIsing.unitVec i)) ∈
      periodicFootprintNeighborhood n Θ₁ Θ₂ D := by
    fin_cases i
    · have htrans : transverseProjection (c + TiltedIsing.unitVec 0) =
          transverseProjection c := by
        simp [TiltedIsing.unitVec, transverseProjection]
      change QuotientAddGroup.mk
        (transverseProjection (c + TiltedIsing.unitVec 0)) ∈ _
      rw [htrans]
      exact hbase
    · simpa [TiltedIsing.unitVec, transverseProjection, sortingNeighbor] using hq.2
    · simpa [TiltedIsing.unitVec, transverseProjection, sortingNeighbor] using hq.2
  let r : SurfacePlaquette ψ.spin := ⟨(c + (K, K, K), i), ?_⟩
  · refine ⟨r, rfl, rfl, ?_⟩
    exact (periodicFootprintFaces_translate K φ ψ D q₀ r rfl rfl).mp hq0
  · constructor
    · exact (periodicReference_spin_shift_of_localHeight φ ψ D K hheight c hbase).trans
        hqsurface.1
    · have hnext := periodicReference_spin_shift_of_localHeight φ ψ D K hheight
        (c + TiltedIsing.unitVec i) hend
      have hcoords : (c + (K, K, K)) + TiltedIsing.unitVec i =
          (c + TiltedIsing.unitVec i) + (K, K, K) := by abel
      rw [hcoords]
      exact hnext.trans hqsurface.2

/-- The selected footprint face correspondence is reversible on the translated
support (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_footprintFace_translate_back_of_localHeight
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (K : ℤ)
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K)
    (r : SurfacePlaquette ψ.spin)
    (hr : r ∈ periodicFootprintFaces ψ (periodicLocalitySupportTranslation K D)) :
    ∃ q : SurfacePlaquette φ.spin,
      q.val.1 = r.val.1 + (-K, -K, -K) ∧ q.val.2 = r.val.2 ∧
        q ∈ periodicFootprintFaces φ D := by
  have hheightInv := periodicReference_localHeight_inverse φ ψ D K hheight
  obtain ⟨q, hcube, horient, hq⟩ :=
    periodicReference_footprintFace_translate_of_localHeight
      ψ φ (periodicLocalitySupportTranslation K D) (-K) hheightInv r hr
  have hneg : QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (-K, -K) =
      -QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (K, K) := by
    rw [show (-K, -K) = -(K, K) by ext <;> rfl, QuotientAddGroup.mk_neg]
  have hcomp (x : TransverseTorus n Θ₁ Θ₂) :
      periodicLocalityColumnTranslation (-K)
        (periodicLocalityColumnTranslation K x) = x := by
    change x + QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (K, K) +
        QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (-K, -K) = x
    rw [hneg]
    abel
  have hsupport : periodicLocalitySupportTranslation (-K)
      (periodicLocalitySupportTranslation K D) = D := by
    change (D.image (periodicLocalityColumnTranslation K)).image
      (periodicLocalityColumnTranslation (-K)) = D
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      have hyx' := hyx
      rw [← hzy] at hyx'
      have hxEq : x = z := hyx'.symm.trans (hcomp z)
      simpa [hxEq] using hz
    · intro hx
      refine ⟨periodicLocalityColumnTranslation K x, ?_, hcomp x⟩
      exact ⟨x, hx, rfl⟩
  refine ⟨q, hcube, horient, ?_⟩
  simpa only [hsupport] using hq

/-- A common diagonal lift does not change the quotient lozenge of a selected
surface face (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_projectedTile_eq_of_diagonalTranslate
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (K : ℤ) (q : SurfacePlaquette φ.spin) (r : SurfacePlaquette ψ.spin)
    (hcube : r.val.1 = q.val.1 + (K, K, K))
    (horient : r.val.2 = q.val.2) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.spin r) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q) := by
  apply congrArg (projectPeriodicTile n Θ₁ Θ₂)
  apply Prod.ext
  · simp only [surfacePlaquetteEdge, hcube, horient]
    rw [plaquetteEdge_translate]
    simp [diagProj, translateHex, Prod.add_def]
  · simp only [surfacePlaquetteEdge, hcube, horient]
    rw [plaquetteEdge_translate]
    simp [diagProj, translateHex, Prod.add_def]

/-- The whole quotient footprint pattern is invariant under the intrinsic
diagonal lift, when the transverse support is translated with it (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_footprintTiles_translate_of_localHeight
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (K : ℤ)
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K) :
    periodicFootprintTiles ψ (periodicLocalitySupportTranslation K D) =
      periodicFootprintTiles φ D := by
  classical
  ext t
  constructor
  · rintro ⟨r, hr, htile⟩
    obtain ⟨q, hcube, horient, hq⟩ :=
      periodicReference_footprintFace_translate_back_of_localHeight
        φ ψ D K hheight r hr
    refine ⟨q, hq, ?_⟩
    have hcube' : r.val.1 = q.val.1 + (K, K, K) := by
      calc
        r.val.1 = (r.val.1 + (-K, -K, -K)) + (K, K, K) := by ext <;> simp
        _ = q.val.1 + (K, K, K) := by rw [hcube]
    have htile' := periodicReference_projectedTile_eq_of_diagonalTranslate
      φ ψ K q r hcube' horient.symm
    exact htile'.symm.trans htile
  · rintro ⟨q, hq, htile⟩
    obtain ⟨r, hcube, horient, hr⟩ :=
      periodicReference_footprintFace_translate_of_localHeight
        φ ψ D K hheight q hq
    refine ⟨r, hr, ?_⟩
    exact (periodicReference_projectedTile_eq_of_diagonalTranslate
      φ ψ K q r hcube horient).trans htile

/-- The finite carrier `periodicFootprintPattern` is invariant under the
intrinsic diagonal lift and its transverse support translation (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_footprintPattern_translate_of_localHeight
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (K : ℤ)
    (hheight : ∀ x,
      QuotientAddGroup.mk x ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D →
      ψ.height (x + (K, K)) = φ.height x + K) :
    periodicFootprintPattern ψ (periodicLocalitySupportTranslation K D) =
      periodicFootprintPattern φ D := by
  apply Finset.coe_injective
  rw [periodicFootprintPattern_coe, periodicFootprintPattern_coe]
  exact periodicReference_footprintTiles_translate_of_localHeight
    φ ψ D K hheight

/-- A single intrinsic lift translates every selected footprint into the same
quotient tile set (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicReference_footprintPattern_eq_of_intrinsicTranslation
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
          (K, K, K))
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : (periodicFootprintPattern φ D : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂))) :
    periodicFootprintPattern ψ (periodicLocalitySupportTranslation K D) =
      periodicFootprintPattern φ D := by
  apply periodicReference_footprintPattern_translate_of_localHeight
  exact periodicReference_columnHeight_shift_of_footprint_fixed_translation
    φ ψ P hPφ hPψ hconn K hface D hD

/-- Diagonal translation of supports preserves their finite cardinalities. -/
theorem periodicLocalitySupportTranslation_card {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    (periodicLocalitySupportTranslation K D).card = D.card := by
  change (D.image (periodicLocalityColumnTranslation K)).card = D.card
  exact Finset.card_image_of_injective _
    (periodicLocalityColumnTranslation K).injective

/-- The full periodic lift of a translated support is the common diagonal
translate of the original lift (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicSupportLift_mem_translation_iff {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂)) (x : HexCoord) :
    x ∈ periodicSupportLift (periodicLocalitySupportTranslation K D) ↔
      x - (K, K) ∈ periodicSupportLift D := by
  change QuotientAddGroup.mk x ∈
      D.image (periodicLocalityColumnTranslation K) ↔
    QuotientAddGroup.mk (x - (K, K)) ∈ D
  have htranslate : periodicLocalityColumnTranslation K
      (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (x - (K, K))) =
      QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) x := by
    change QuotientAddGroup.mk (x - (K, K)) + QuotientAddGroup.mk (K, K) = _
    rw [← QuotientAddGroup.mk_add]
    congr 1
    ext <;> simp
  constructor
  · intro hx
    obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hx
    have hEq := (periodicLocalityColumnTranslation K).injective
      (htranslate.trans hxy.symm)
    rw [hEq]
    exact hy
  · intro hx
    exact Finset.mem_image.mpr ⟨QuotientAddGroup.mk (x - (K, K)), hx, htranslate⟩

private theorem sqStarAdj_add_right_iff (a b t : HexCoord) :
    SqStarAdj (a + t) (b + t) ↔ SqStarAdj a b := by
  have hne : (a + t = b + t) ↔ a = b := by
    constructor
    · intro h
      have h' := congrArg (fun x : HexCoord => x - t) h
      simpa using h'
    · intro h
      exact congrArg (fun x : HexCoord => x + t) h
  have hfst : (a + t).1 - (b + t).1 = a.1 - b.1 := by
    change (a.1 + t.1) - (b.1 + t.1) = _
    ring
  have hsnd : (a + t).2 - (b + t).2 = a.2 - b.2 := by
    change (a.2 + t.2) - (b.2 + t.2) = _
    ring
  simp only [SqStarAdj]
  constructor
  · rintro ⟨hne', hd⟩
    refine ⟨?_, ?_⟩
    · intro hab
      exact hne' (hne.mpr hab)
    · rw [← hfst, ← hsnd]
      exact hd
  · rintro ⟨hne', hd⟩
    refine ⟨?_, ?_⟩
    · intro hab
      exact hne' (hne.mp hab)
    · rw [hfst, hsnd]
      exact hd

/-- Physical support compatibility is preserved by a common transverse
translation, since both equality and star adjacency are translation
invariant (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicMixedCompatible_translation_iff {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (D E : Finset (TransverseTorus n Θ₁ Θ₂)) :
    periodicMixedCompatible
        (periodicLocalitySupportTranslation K D)
        (periodicLocalitySupportTranslation K E) ↔
      periodicMixedCompatible D E := by
  let t : HexCoord := (K, K)
  constructor
  · intro h x hx y hy hrel
    have hx' : x + t ∈ periodicSupportLift
        (periodicLocalitySupportTranslation K D) := by
      rw [periodicSupportLift_mem_translation_iff]
      simpa [t] using hx
    have hy' : y + t ∈ periodicSupportLift
        (periodicLocalitySupportTranslation K E) := by
      rw [periodicSupportLift_mem_translation_iff]
      simpa [t] using hy
    apply h (x + t) hx' (y + t) hy'
    rcases hrel with heq | hadj
    · exact Or.inl (congrArg (fun z : HexCoord => z + t) heq)
    · exact Or.inr ((sqStarAdj_add_right_iff x y t).mpr hadj)
  · intro h x hx y hy hrel
    have hx' : x - t ∈ periodicSupportLift D := by
      rw [← periodicSupportLift_mem_translation_iff]
      simpa [t] using hx
    have hy' : y - t ∈ periodicSupportLift E := by
      rw [← periodicSupportLift_mem_translation_iff]
      simpa [t] using hy
    apply h (x - t) hx' (y - t) hy'
    rcases hrel with heq | hadj
    · exact Or.inl (congrArg (fun z : HexCoord => z - t) heq)
    · have hstar := sqStarAdj_add_right_iff (x - t) (y - t) t
      exact Or.inr (hstar.mp (by simpa [t] using hadj))

private theorem periodicSupportConnected_translation_forward {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : PeriodicSupportConnected D) :
    PeriodicSupportConnected (periodicLocalitySupportTranslation K D) := by
  let t : HexCoord := (K, K)
  let f : periodicSupportLift D →
      periodicSupportLift (periodicLocalitySupportTranslation K D) := fun x =>
    ⟨x.val + t, by
      rw [periodicSupportLift_mem_translation_iff]
      simpa [t] using x.property⟩
  have hwalkMap {a b : periodicSupportLift D}
      (p : (sqStarGraph.induce (periodicSupportLift D)).Walk a b) :
      Nonempty ((sqStarGraph.induce
        (periodicSupportLift (periodicLocalitySupportTranslation K D))).Walk
          (f a) (f b)) := by
    induction p with
    | nil => exact ⟨SimpleGraph.Walk.nil⟩
    | @cons a b c hab p ih =>
      obtain ⟨p'⟩ := ih
      refine ⟨SimpleGraph.Walk.cons ?_ p'⟩
      change SqStarAdj (a.val + t) (b.val + t)
      exact (sqStarAdj_add_right_iff a.val b.val t).mpr hab
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := hD.1
    refine ⟨periodicLocalityColumnTranslation K v, ?_⟩
    change periodicLocalityColumnTranslation K v ∈
      D.image (periodicLocalityColumnTranslation K)
    exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
  · intro a b
    have ha : a.val - t ∈ periodicSupportLift D := by
      exact (periodicSupportLift_mem_translation_iff K D a.val).mp a.property
    have hb : b.val - t ∈ periodicSupportLift D := by
      exact (periodicSupportLift_mem_translation_iff K D b.val).mp b.property
    let a₀ : periodicSupportLift D := ⟨a.val - t, ha⟩
    let b₀ : periodicSupportLift D := ⟨b.val - t, hb⟩
    obtain ⟨c, hcb, hp⟩ := hD.2 a₀ b₀
    obtain ⟨p⟩ := hp
    have hstart : f a₀ = a := by
      apply Subtype.ext
      simp [f, a₀, t]
    have hp' : Nonempty ((sqStarGraph.induce
        (periodicSupportLift (periodicLocalitySupportTranslation K D))).Walk
          a (f c)) := by
      have hwalk := hwalkMap p
      rw [hstart] at hwalk
      exact hwalk
    refine ⟨f c, ?_, hp'⟩
    change QuotientAddGroup.mk (c.val + t) = QuotientAddGroup.mk b.val
    calc
      QuotientAddGroup.mk (c.val + t) =
          QuotientAddGroup.mk c.val + QuotientAddGroup.mk t := by simp
      _ = QuotientAddGroup.mk b₀.val + QuotientAddGroup.mk t := congrArg
        (fun v : TransverseTorus n Θ₁ Θ₂ => v + QuotientAddGroup.mk t) hcb
      _ = QuotientAddGroup.mk b.val := by
        change QuotientAddGroup.mk (b.val - t) + QuotientAddGroup.mk t = _
        rw [← QuotientAddGroup.mk_add]
        congr 1
        ext <;> simp [t]

/-- Quotient star-connectedness of a support is invariant under the common
intrinsic translation (the proof of Lemma 4.10 [`lem:periodic-locality`]). -/
theorem periodicSupportConnected_translation_iff {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :
    PeriodicSupportConnected (periodicLocalitySupportTranslation K D) ↔
      PeriodicSupportConnected D := by
  have hcomp : periodicLocalitySupportTranslation (-K)
      (periodicLocalitySupportTranslation K D) = D := by
    let eK := periodicLocalityColumnTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K
    let en := periodicLocalityColumnTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) (-K)
    have hneg : QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (-K, -K) =
        -QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (K, K) := by
      rw [show (-K, -K) = -(K, K) by ext <;> rfl, QuotientAddGroup.mk_neg]
    have hcomp (x : TransverseTorus n Θ₁ Θ₂) : en (eK x) = x := by
      change x + QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (K, K) +
          QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (-K, -K) = x
      rw [hneg]
      abel
    change (D.image eK).image en = D
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨z, hz, hzy⟩, hyx⟩
      have hyx' := hyx
      rw [← hzy] at hyx'
      have hxEq : x = z := hyx'.symm.trans (hcomp z)
      simpa [hxEq] using hz
    · intro hx
      refine ⟨eK x, ?_, hcomp x⟩
      exact ⟨x, hx, rfl⟩
  constructor
  · intro h
    have h' := periodicSupportConnected_translation_forward (-K)
      (periodicLocalitySupportTranslation K D) h
    simpa [hcomp] using h'
  · exact periodicSupportConnected_translation_forward K D

/-- The good/bad footprint threshold is unchanged by the common intrinsic
lift, when the candidate pattern lies in the prescribed connected pattern. -/
theorem periodicReference_footprintBad_iff_of_intrinsicTranslation
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
          (K, K, K))
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    (hD : (periodicFootprintPattern φ D : Set (PeriodicTile n Θ₁ Θ₂)) ⊆
      (P : Set (PeriodicTile n Θ₁ Θ₂))) (B : ℝ) :
    periodicFootprintBad ψ B (periodicLocalitySupportTranslation K D) ↔
      periodicFootprintBad φ B D := by
  simp only [periodicFootprintBad,
    periodicReference_footprintPattern_eq_of_intrinsicTranslation
      φ ψ P hPφ hPψ hconn K hface D hD,
    periodicLocalitySupportTranslation_card]

/-- Reindex a finite family by the common support translation. -/
noncomputable def periodicLocalityFamilyIndexEquiv {n Θ₁ Θ₂ : ℕ+}
    (K : ℤ) (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂))) :
    ↥F ≃ ↥(finiteSupportFamilyEquiv
      (periodicLocalitySupportTranslation K) F) := by
  refine
    { toFun := fun D => ⟨periodicLocalitySupportTranslation K D.val, ?_⟩
      invFun := fun D => ⟨(periodicLocalitySupportTranslation K).symm D.val, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · dsimp [finiteSupportFamilyEquiv, finsetImageEquiv]
    exact Finset.mem_image.mpr ⟨D.val, D.property, rfl⟩
  · change (periodicLocalitySupportTranslation K).symm D.val ∈ F
    have hmem : D.val ∈ F.image (periodicLocalitySupportTranslation K) := D.property
    obtain ⟨S, hS, hSD⟩ := Finset.mem_image.mp hmem
    rw [← hSD]
    simpa using hS
  · intro D
    apply Subtype.ext
    exact (periodicLocalitySupportTranslation K).left_inv D.val
  · intro D
    apply Subtype.ext
    exact (periodicLocalitySupportTranslation K).apply_symm_apply D.val

/-- The good mass is invariant under the intrinsic support reindexing. Every
footprint in the family is assumed to lie in the common pattern, which is
exactly the locality condition used to transport its reference faces. -/
theorem periodicReference_goodMass_eq_of_intrinsicTranslation
    {n Θ₁ Θ₂ : ℕ+} (φ ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.spin)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      (ψ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        (φ.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
          (K, K, K))
    (B L R : ℝ) (hR : 2 ≤ R)
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hF : IsPeriodicMixedSummand φ B L R hR P F) :
    periodicMixedGoodMass ψ
        (fun D : finiteSupportFamilyEquiv (periodicLocalitySupportTranslation K) F => D.val) B =
      periodicMixedGoodMass φ (fun D : F => D.val) B := by
  classical
  let e := periodicLocalitySupportTranslation (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) K
  let E := finiteSupportFamilyEquiv e F
  let I := periodicLocalityFamilyIndexEquiv K F
  have hpattern (D : F) :
      periodicFootprintPattern ψ (e D.val) = periodicFootprintPattern φ D.val := by
    apply periodicReference_footprintPattern_eq_of_intrinsicTranslation
      φ ψ P hPφ hPψ hconn K hface D.val ?_
    intro t ht
    rw [hF.2.2.2]
    exact Finset.mem_biUnion.mpr ⟨D.val, D.property,
      (periodicFootprintPattern_subset_enlarged φ D.val B L R hR) ht⟩
  have hbad (D : F) :
      periodicFootprintBad ψ B (e D.val) ↔ periodicFootprintBad φ B D.val :=
    periodicReference_footprintBad_iff_of_intrinsicTranslation
      φ ψ P hPφ hPψ hconn K hface D.val (by
        intro t ht
        rw [hF.2.2.2]
        exact Finset.mem_biUnion.mpr ⟨D.val, D.property,
          (periodicFootprintPattern_subset_enlarged φ D.val B L R hR) ht⟩)
      B
  unfold periodicMixedGoodMass
  have hsum :
      (∑ D : F, if periodicFootprintBad φ B D.val then 0 else
        ((periodicFootprintPattern φ D.val).card : ℝ)) =
      ∑ D : E, if periodicFootprintBad ψ B D.val then 0 else
        ((periodicFootprintPattern ψ D.val).card : ℝ) := by
    apply Fintype.sum_equiv I
    intro D
    by_cases hb : periodicFootprintBad φ B D.val
    · have hbt : periodicFootprintBad ψ B (e D.val) := (hbad D).mpr hb
      simp [I, E, e, hbt, hb, periodicLocalityFamilyIndexEquiv]
    · have hbt : ¬ periodicFootprintBad ψ B (e D.val) := fun h => hb ((hbad D).mp h)
      simp [I, E, e, hb, hbt, hpattern D, periodicLocalityFamilyIndexEquiv]
  exact hsum.symm

end
end TiltedIsing.Impl.RG

