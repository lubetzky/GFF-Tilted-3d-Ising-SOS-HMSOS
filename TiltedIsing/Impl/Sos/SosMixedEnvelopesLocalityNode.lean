-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityAndBound
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesTranslationLocality
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode

import Mathlib.Tactic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance sosMixedLocalityNodeTileDecidableEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The face selected above a quotient black triangle projects to the same tile as any
reference plaquette over that tile. -/
private theorem sosMixedLocality_faceAt_representative_orientation
    {n Θ₁ Θ₂ : ℕ+} (F : PeriodicFootprintReference n Θ₁ Θ₂)
    (t : PeriodicTile n Θ₁ Θ₂) (q : SurfacePlaquette F.spin)
    (ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q) = t) :
    (F.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 = t.2 := by
  have hadj : honeycomb.Adj (surfacePlaquetteEdge F.spin q).1
      (surfacePlaquetteEdge F.spin q).2 := plaquetteEdge_adj q.val.1 q.val.2
  have horient := F.matching_agreement (surfacePlaquetteEdge F.spin q) ⟨q, rfl⟩
  have hproject := projectPeriodicTile_orientation n Θ₁ Θ₂ F.matching hadj horient
  rw [ht] at hproject
  have hface :
      (F.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        F.matching.val (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1) := by
    change (F.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
      F.orientation (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)
    exact (F.orientation_of_face _ _ (F.faceAt_incident _)).symm
  exact hface.trans hproject.symm

private theorem sosMixedLocality_faceAt_projects_to_tile
    {n Θ₁ Θ₂ : ℕ+} (F : PeriodicFootprintReference n Θ₁ Θ₂)
    (t : PeriodicTile n Θ₁ Θ₂) (q : SurfacePlaquette F.spin)
    (ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q) = t) :
    projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge F.spin
        (F.faceAt (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1))) = t := by
  let b := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1
  let q₀ := F.faceAt b
  have hblack : b.2 = true := by
    have htb := projectPeriodicTile_black n Θ₁ Θ₂
      (surfacePlaquetteEdge F.spin q) (plaquetteEdge_adj q.val.1 q.val.2)
    have hrep := congrArg Prod.snd
      (quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) t.1)
    simpa [b, quotientHex] using hrep.trans (congrArg Prod.fst ht ▸ htb)
  have hwhite : (surfacePlaquetteEdge F.spin q₀).2.2 = false := by
    rcases q₀ with ⟨⟨c, i⟩, hq₀⟩
    fin_cases i <;> rfl
  have hfirst : (surfacePlaquetteEdge F.spin q₀).1 = b := by
    rcases F.faceAt_incident b with h | h
    · exact h.symm
    · have hc := congrArg Prod.snd h
      rw [hwhite, hblack] at hc
      exact False.elim (by simpa using hc)
  have hanchor :
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q₀)).1 = t.1 := by
    calc
      _ = quotientHex (diagonalLattice n Θ₁ Θ₂) b := by
        simp [projectPeriodicTile, hfirst, hblack]
      _ = t.1 := quotientHexRepresentative_spec (diagonalLattice n Θ₁ Θ₂) t.1
  have hadj : honeycomb.Adj (surfacePlaquetteEdge F.spin q₀).1
      (surfacePlaquetteEdge F.spin q₀).2 := plaquetteEdge_adj q₀.val.1 q₀.val.2
  have horient := projectPeriodicTile_orientation n Θ₁ Θ₂ F.matching hadj
    (F.matching_agreement (surfacePlaquetteEdge F.spin q₀) ⟨q₀, rfl⟩)
  have hfaceOrient := sosMixedLocality_faceAt_representative_orientation F t q ht
  have hmatchOrient : F.matching.val b = t.2 := by
    change F.orientation b = t.2
    simpa [b, PeriodicFootprintReference.orientation] using hfaceOrient
  have horient' :
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin q₀)).2 = t.2 := by
    rw [horient, hanchor]
    exact hmatchOrient
  simpa [b, q₀] using Prod.ext hanchor horient'

/-- A face orbit determines the projected lozenge even when its chosen common-lift
representatives differ by a physical period. -/
private theorem sosMixedLocality_projection_eq_of_faceOrbit
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} (q r : SurfacePlaquette φ.1)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation q) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation r)) :
    projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 q) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 r) := by
  let F := physicalFootprintReference φ hφ
  have hbase : (QuotientAddGroup.mk q.1.1 :
      PhysicalQuotientCarrier (tiltedTorusQuotientCarrier n Θ₁ Θ₂)) =
      QuotientAddGroup.mk r.1.1 := congrArg (fun z => z.1.1) horbit
  have hnormal : q.1.2 = r.1.2 := congrArg (fun z => z.1.2) horbit
  have hperiod : q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂ := by
    have hmem := QuotientAddGroup.eq_iff_sub_mem.mp hbase
    rwa [Interface.interface_quotientPhysicalPeriods] at hmem
  have hface : ∃ γ ∈ physicalLattice n Θ₁ Θ₂,
      q.1.1 = r.1.1 + γ ∧ q.1.2 = r.1.2 := by
    refine ⟨q.1.1 - r.1.1, hperiod, ?_, hnormal⟩
    abel
  exact F.projectFace_eq_iff q r |>.2 hface

private theorem sosMixedLocality_stackCoverTile_eq_face
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (t : SosStackCoverTile n Θ₁ Θ₂ φ)
    (q : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1)
    (horbit : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q = t.1) :
    sosStackCoverTileToPeriodicTile (φ := φ) (hφ := hφ) t =
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.1
          (⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩ :
            SurfacePlaquette φ.1)) := by
  let q' : SurfacePlaquette φ.1 :=
    ⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩
  have horientation : sosWitnessFaceOrientation q' = q := by
    apply Prod.ext
    · rfl
    · exact (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).1.symm
  have horbit' : quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation (sosWitnessFaceLift (hφ := hφ) t)) =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (sosWitnessFaceOrientation q') := by
    calc
      _ = t.1 := sosWitnessFaceLift_orbit (hφ := hφ) t
      _ = quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q := horbit.symm
      _ = _ := congrArg (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
        horientation.symm
  simpa [q', sosStackCoverTileToPeriodicTile] using
    sosMixedLocality_projection_eq_of_faceOrbit (hφ := hφ)
      (sosWitnessFaceLift (hφ := hφ) t) q' horbit'

/-- The canonical periodic face over a quotient representative translates by the same lift
displacement as the configuration. -/
theorem sosMixedLiftTranslate_faceAt
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (b : HexVertex) :
    ((physicalFootprintReference
      (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ)).faceAt b).val =
    (((physicalFootprintReference φ hφ).faceAt b).val.1 +
      sosMixedLiftTranslation K,
      ((physicalFootprintReference φ hφ).faceAt b).val.2) := by
  let F := physicalFootprintReference φ hφ
  let F' := physicalFootprintReference (sosMixedLiftTranslateReference K φ)
    (sosMixedLiftTranslate_monotone K φ hφ)
  let q := F.faceAt b
  let q' : SurfacePlaquette F'.spin :=
    ⟨(q.val.1 + sosMixedLiftTranslation K, q.val.2), by
      constructor
      · change sosMixedLiftTranslateConfiguration K φ.1
          (q.val.1 + sosMixedLiftTranslation K) = true
        rw [sosMixedLiftTranslateConfiguration_apply]
        have hc : q.val.1 + sosMixedLiftTranslation K -
            sosMixedLiftTranslation K = q.val.1 := by
          ext <;> simp [sosMixedLiftTranslation, Prod.add_def, sub_eq_add_neg] <;> omega
        rw [hc]
        exact q.property.1
      · change sosMixedLiftTranslateConfiguration K φ.1
          (q.val.1 + sosMixedLiftTranslation K +
            TiltedIsing.unitVec q.val.2) = false
        rw [sosMixedLiftTranslateConfiguration_apply]
        have hc : q.val.1 + sosMixedLiftTranslation K +
            TiltedIsing.unitVec q.val.2 - sosMixedLiftTranslation K =
            q.val.1 + TiltedIsing.unitVec q.val.2 := by
          ext <;> simp [sosMixedLiftTranslation, Prod.add_def, sub_eq_add_neg] <;> omega
        rw [hc]
        exact q.property.2⟩
  have hedge := sosMixedLiftTranslate_plaquetteEdge K q.val.1 q.val.2
  have hincident : b = (surfacePlaquetteEdge F'.spin q').1 ∨
      b = (surfacePlaquetteEdge F'.spin q').2 := by
    have hb := F.faceAt_incident b
    simpa [F, q, q', surfacePlaquetteEdge, hedge] using hb
  obtain ⟨e, -, hu⟩ :=
    (monotoneSurface_isPerfectMatching F'.spin F'.monotone F'.ends).2.2 b
  have heq : surfacePlaquetteEdge F'.spin (F'.faceAt b) =
      surfacePlaquetteEdge F'.spin q' := by
    exact (hu _ ⟨⟨F'.faceAt b, rfl⟩, F'.faceAt_incident b⟩).trans
      (hu _ ⟨⟨q', rfl⟩, hincident⟩).symm
  have hinj := (monotoneSurface_isPerfectMatching F'.spin F'.monotone F'.ends).1
  have hface : F'.faceAt b = q' := hinj heq
  simpa [F, F', q, q'] using congrArg Subtype.val hface

/-- A source face above a tile in the shared pattern is also a face of the second reference.
The common diagonal lift chooses the representative face at each tile; periodicity then
transports that equality to every lift of the face (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedEnvelopes_commonLiftFace_mem
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K))
    (q : OrientedReferenceFace)
    (hq : q ∈ orientedReferenceFaces
      (sosMixedLiftTranslateConfiguration K φ.1))
    (ht : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge (sosMixedLiftTranslateConfiguration K φ.1)
        ⟨q.1, (orientedReferenceFace_positive_of_monotone
          (sosMixedLiftTranslateConfiguration K φ.1)
          (sosMixedLiftTranslate_monotone K φ hφ) q hq).2⟩) ∈ P) :
    q ∈ orientedReferenceFaces ψ.1 := by
  classical
  have himage : q ∈ sosMixedTranslateOrientedFace K '' orientedReferenceFaces φ.1 := by
    rw [sosMixedLiftTranslate_orientedReferenceFaces]
    exact hq
  simp only [Set.mem_image] at himage
  obtain ⟨q₀, hq₀, hqeq⟩ := himage
  have hqeq' : sosMixedTranslateOrientedFace K q₀ = q := hqeq
  have hq₀true := orientedReferenceFace_positive_of_monotone φ.1 hφ q₀ hq₀
  let s₀ : SurfacePlaquette φ.1 := ⟨q₀.1, hq₀true.2⟩
  let sK : SurfacePlaquette (sosMixedLiftTranslateConfiguration K φ.1) :=
    ⟨(q₀.1.1 + sosMixedLiftTranslation K, q₀.1.2), by
      constructor
      · rw [sosMixedLiftTranslateConfiguration_apply]
        have hcoord : q₀.1.1 + sosMixedLiftTranslation K -
            sosMixedLiftTranslation K = q₀.1.1 := by
          ext <;> simp [sosMixedLiftTranslation, Prod.add_def,
            Prod.sub_def, sub_eq_add_neg] <;> omega
        rw [hcoord]
        exact s₀.property.1
      ·
        have hcoord : q₀.1.1 + sosMixedLiftTranslation K +
            TiltedIsing.unitVec q₀.1.2 - sosMixedLiftTranslation K =
            q₀.1.1 + TiltedIsing.unitVec q₀.1.2 := by
          ext <;> simp [sosMixedLiftTranslation, Prod.add_def,
            Prod.sub_def, sub_eq_add_neg] <;> omega
        rw [sosMixedLiftTranslateConfiguration_apply, hcoord]
        exact s₀.property.2⟩
  have hqK : ((sK.val.1, sK.val.2), true) = q := by
    apply Prod.ext
    · apply Prod.ext
      · have := congrArg (fun r : OrientedReferenceFace => r.1.1) hqeq'
        simpa [sK, sosMixedTranslateOrientedFace, sosMixedLiftTranslation] using this
      · have := congrArg (fun r : OrientedReferenceFace => r.1.2) hqeq'
        exact this
    · exact (orientedReferenceFace_positive_of_monotone
        (sosMixedLiftTranslateConfiguration K φ.1)
        (sosMixedLiftTranslate_monotone K φ hφ) q hq).1.symm
  let t := projectPeriodicTile n Θ₁ Θ₂
    (surfacePlaquetteEdge (sosMixedLiftTranslateConfiguration K φ.1) sK)
  have htileK : t ∈ P := by
    let sQ : SurfacePlaquette (sosMixedLiftTranslateConfiguration K φ.1) :=
      ⟨q.1, (orientedReferenceFace_positive_of_monotone
        (sosMixedLiftTranslateConfiguration K φ.1)
        (sosMixedLiftTranslate_monotone K φ hφ) q hq).2⟩
    have hskval : sK.val = q.1 := congrArg Prod.fst hqK
    have hsKQ : sK = sQ := Subtype.ext hskval
    have htileEq :
        projectPeriodicTile n Θ₁ Θ₂
            (surfacePlaquetteEdge (sosMixedLiftTranslateConfiguration K φ.1) sQ) = t := by
      rw [← hsKQ]
    exact htileEq ▸ ht
  have hedge := sosMixedLiftTranslate_plaquetteEdge K q₀.1.1 q₀.1.2
  have hproj : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge (sosMixedLiftTranslateConfiguration K φ.1) sK) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 s₀) := by
    calc
      _ = projectPeriodicTile n Θ₁ Θ₂
          (plaquetteEdge (q₀.1.1 + sosMixedLiftTranslation K) q₀.1.2) := rfl
      _ = projectPeriodicTile n Θ₁ Θ₂ (plaquetteEdge q₀.1.1 q₀.1.2) :=
        congrArg (projectPeriodicTile n Θ₁ Θ₂) hedge
      _ = projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 s₀) := rfl
  have htile : projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.1 s₀) = t := hproj.symm
  have hqψ := hPψ htileK
  obtain ⟨eψ, heψ, htileψ⟩ := hqψ
  obtain ⟨sψ, hsψ, rfl⟩ := heψ
  let Fφ := physicalFootprintReference φ hφ
  let Fψ := physicalFootprintReference ψ hψ
  let b := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1
  let rφ := Fφ.faceAt b
  let rψ := Fψ.faceAt b
  have htileφ₀ : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 rφ) = t :=
    sosMixedLocality_faceAt_projects_to_tile Fφ t s₀ htile
  have htileψ₀ : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge ψ.1 rψ) = t :=
    sosMixedLocality_faceAt_projects_to_tile Fψ t sψ htileψ
  have hsameProject : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 s₀) =
      projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.1 rφ) :=
    htile.trans htileφ₀.symm
  obtain ⟨γ, hγ, hposition, hnormal⟩ :=
    (Fφ.projectFace_eq_iff s₀ rφ).mp hsameProject
  have hface' := hface t htileK
  let sψ' := Fψ.translateFace γ hγ rψ
  have hsposition : sψ'.val.1 = sK.val.1 := by
    change rψ.val.1 + γ = s₀.val.1 + sosMixedLiftTranslation K
    rw [hface'.2, hposition]
    ext <;> simp [sosMixedLiftTranslation, Prod.add_def] <;> abel
  have hsnormal : sψ'.val.2 = sK.val.2 := by
    exact hface'.1.trans hnormal.symm
  have hsψref : ((sψ'.val.1, sψ'.val.2), true) ∈ orientedReferenceFaces ψ.1 := by
    have hsurface : IsSurfacePlaquette ψ.1 sψ'.val.1 sψ'.val.2 := by
      simpa [Fψ, physicalFootprintReference] using sψ'.property
    refine ⟨?_, ?_⟩
    · change ψ.1 sψ'.val.1 ≠ ψ.1 (sψ'.val.1 + TiltedIsing.unitVec sψ'.val.2)
      rw [hsurface.1, hsurface.2]
      decide
    · exact hsurface.1
  have hbond : (sψ'.val.1, sψ'.val.2) = (sK.val.1, sK.val.2) :=
    Prod.ext hsposition hsnormal
  have hfaceEq : ((sψ'.val.1, sψ'.val.2), true) = ((sK.val.1, sK.val.2), true) :=
    congrArg (fun b : Bond => (b, true)) hbond
  exact (hfaceEq.trans hqK) ▸ hsψref

/-- The physical oriented-face lifts of a finite quotient tile pattern in one reference. -/
def sosMixedEnvelopes_patternFaceSet
    {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) : Set OrientedReferenceFace :=
  {q | ∃ hq : q ∈ orientedReferenceFaces φ.1,
    projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.1
        ⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q hq).2⟩) ∈ P}

/-- The shared lift makes the physical face sets above `P` equal after translating the first
reference. -/
theorem sosMixedEnvelopes_patternFaceSet_eq
    {n Θ₁ Θ₂ : ℕ+}
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K)) :
    sosMixedEnvelopes_patternFaceSet
        (sosMixedLiftTranslateReference K φ)
        (sosMixedLiftTranslate_monotone K φ hφ) P =
      sosMixedEnvelopes_patternFaceSet ψ hψ P := by
  let φ' := sosMixedLiftTranslateReference K φ
  let hφ' := sosMixedLiftTranslate_monotone K φ hφ
  have hPφ' : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ'.1 := by
    intro t ht
    obtain ⟨e, he, htile⟩ := hPφ ht
    refine ⟨e, ?_, htile⟩
    have him : surfacePlaquetteImage φ'.1 = surfacePlaquetteImage φ.1 := by
      simpa [φ', sosMixedLiftTranslateReference] using
        sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
    rw [him]
    exact he
  have hface' : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ' hφ').faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ' hφ').faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 := by
    intro t ht
    have hf := hface t ht
    have hc := sosMixedLiftTranslate_faceAt K φ hφ
      (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)
    constructor
    · exact hf.1.trans (congrArg Prod.snd hc).symm
    · exact hf.2.trans (congrArg Prod.fst hc).symm
  have hface0 : ∀ t ∈ P,
      ((physicalFootprintReference φ' hφ').faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference ψ hψ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference φ' hφ').faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference ψ hψ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 + (0, 0, 0) := by
    intro t ht
    have hf := hface' t ht
    exact ⟨hf.1.symm, by simpa [Prod.add_def] using hf.2.symm⟩
  ext q
  constructor
  · rintro ⟨hq, ht⟩
    have hqψ := sosMixedEnvelopes_commonLiftFace_mem φ ψ hφ hψ P hPψ K
      hface q hq ht
    exact ⟨hqψ, by simpa [surfacePlaquetteEdge] using ht⟩
  · rintro ⟨hq, ht⟩
    have hzero : sosMixedLiftTranslateConfiguration 0 ψ.1 = ψ.1 := by
      funext c
      rw [sosMixedLiftTranslateConfiguration_apply]
      have hc : c - (0, 0, 0) = c := by
        ext <;> simp [Prod.sub_def]
      change ψ.1 (c - (0, 0, 0)) = ψ.1 c
      rw [hc]
    have hq0 : q ∈ orientedReferenceFaces
        (sosMixedLiftTranslateConfiguration 0 ψ.1) := by
      rw [hzero]
      exact hq
    have ht0 : projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge (sosMixedLiftTranslateConfiguration 0 ψ.1)
          ⟨q.1, (orientedReferenceFace_positive_of_monotone
            (sosMixedLiftTranslateConfiguration 0 ψ.1)
            (sosMixedLiftTranslate_monotone 0 ψ hψ) q hq0).2⟩) ∈ P := by
      simpa [hzero, surfacePlaquetteEdge] using ht
    have hqφ' := sosMixedEnvelopes_commonLiftFace_mem ψ φ' hψ hφ' P hPφ' 0
      hface0 q hq0 ht0
    exact ⟨hqφ', by simpa [surfacePlaquetteEdge] using ht⟩

/-- A history counted by an enlarged coefficient has every component face over a tile of its
finite pattern. This is the lift-domain form used by the component transport. -/
theorem sosMixedEnvelopes_historyComponentFaces_subset_pattern
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hIncluded : sosEnlargedSummandIncluded S h P)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    ∀ (q : OrientedReferenceFace) (hq : q ∈ Interface.historyFootprint h C),
      projectPeriodicTile n Θ₁ Θ₂
        (surfacePlaquetteEdge φ.1
          (⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q
            (Interface.historyFootprint_subset h C hq)).2⟩ :
              SurfacePlaquette φ.1)) ∈ P := by
  intro q hq
  have htiles := sosEnlargedSummand_baseFootprints_subset S h P hIncluded C
  let tc : SosStackCoverTile n Θ₁ Θ₂ φ :=
    ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
      ⟨q, Interface.historyFootprint_subset h C hq, rfl⟩⟩
  have hinc := sosMixedEnvelopes_componentFace_tile_mem h C q hq
  have hproj := sosMixedLocality_stackCoverTile_eq_face
    (hφ := hφ) tc q
    (Interface.historyFootprint_subset h C hq) rfl
  exact hproj ▸ htiles hinc

/-- The single-component history obtained by deleting every other component of a history. -/
noncomputable def sosMixedEnvelopes_singleComponentHistory
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    SosSingleComponentHistory n Θ₁ Θ₂ φ hφ :=
  { history := sosSelectedTwoStepHistory h (fun D => D = C)
    component := sosEnlargedIsolatedComponent h C
    allDefectsInComponent := sosEnlargedIsolatedComponent_mem h C }

theorem sosMixedEnvelopes_singleComponentHistory_footprint
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosSingleComponentFootprint (sosMixedEnvelopes_singleComponentHistory h C) =
      Interface.historyFootprint h C :=
  sosEnlargedIsolatedComponent_footprint h C

/-- Each contributing history component lifts inside the common physical face set. -/
theorem sosMixedEnvelopes_componentFootprint_subset_commonFaces
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K))
    (h : twoStepHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ))
    (hIncluded : sosEnlargedSummandIncluded S h P)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint h C ⊆ orientedReferenceFaces ψ.1 := by
  intro q hq
  have htile := sosMixedEnvelopes_historyComponentFaces_subset_pattern S h P
    hIncluded C q hq
  have hpattern : q ∈ sosMixedEnvelopes_patternFaceSet
      (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ) P :=
    ⟨Interface.historyFootprint_subset h C hq, htile⟩
  have heq := sosMixedEnvelopes_patternFaceSet_eq φ ψ hφ hψ P hPφ hPψ K hface
  rw [heq] at hpattern
  exact hpattern.1

/-- Each contributing history component lifts inside the common physical face set in the
reverse direction. -/
theorem sosMixedEnvelopes_componentFootprint_subset_commonFaces_symm
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K))
    (h : twoStepHistory n Θ₁ Θ₂ ψ hψ)
    (hIncluded : sosEnlargedSummandIncluded S h P)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    Interface.historyFootprint h C ⊆
      orientedReferenceFaces (sosMixedLiftTranslateReference K φ).1 := by
  intro q hq
  have htile := sosMixedEnvelopes_historyComponentFaces_subset_pattern S h P
    hIncluded C q hq
  have hpattern : q ∈ sosMixedEnvelopes_patternFaceSet ψ hψ P :=
    ⟨Interface.historyFootprint_subset h C hq, htile⟩
  have heq := sosMixedEnvelopes_patternFaceSet_eq φ ψ hφ hψ P hPφ hPψ K hface
  rw [← heq] at hpattern
  exact hpattern.1

/-- Transport one component of a contributing history to the second reference. -/
noncomputable def sosMixedEnvelopes_transportComponent
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K))
    (h : twoStepHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ))
    (hIncluded : sosEnlargedSummandIncluded S h P)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ := by
  let X := sosMixedEnvelopes_singleComponentHistory h C
  let A := sosSingleComponentFootprint X
  have hA : A ⊆ orientedReferenceFaces ψ.1 := by
    change sosSingleComponentFootprint
      (sosMixedEnvelopes_singleComponentHistory h C) ⊆ orientedReferenceFaces ψ.1
    rw [sosMixedEnvelopes_singleComponentHistory_footprint]
    exact sosMixedEnvelopes_componentFootprint_subset_commonFaces S φ ψ hφ hψ P
      hPφ hPψ K hface h hIncluded C
  exact sosPositiveLocality_componentHistoryTransport X A rfl hA

/-- The independent component family after transporting all connected components. -/
noncomputable def sosMixedEnvelopes_transportedComponentData
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆
      projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (K : ℤ)
    (hface : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
        ((physicalFootprintReference φ hφ).faceAt
          (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 +
            (K, K, K))
    (h : twoStepHistory n Θ₁ Θ₂ (sosMixedLiftTranslateReference K φ)
      (sosMixedLiftTranslate_monotone K φ hφ))
    (hIncluded : sosEnlargedSummandIncluded S h P) :
    (C : (historyOverlapGraph h).ConnectedComponent) →
      SosIndependentHistoryComponent n Θ₁ Θ₂ ψ hψ :=
  fun C =>
    let X := sosMixedEnvelopes_transportComponent S φ ψ hφ hψ P hPφ hPψ K hface
      h hIncluded C
    ⟨X.history, X.component⟩

/-- A component whose selected enlarged pattern lies in `P` has its complete carried lift in the
physical face slice over `P`. -/
theorem sosMixedEnvelopes_componentFootprint_subset_pattern_of_Q
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hQ : ∀ t, t ∈ sosEnlargedComponentPattern S h C → t ∈ P) :
    Interface.historyFootprint h C ⊆ sosMixedEnvelopes_patternFaceSet φ hφ P := by
  intro q hq
  have hqface := Interface.historyFootprint_subset h C hq
  have hinc := sosMixedEnvelopes_componentFace_tile_mem h C q hq
  let tc : SosStackCoverTile n Θ₁ Θ₂ φ :=
    ⟨Interface.quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q,
      ⟨q, hqface, rfl⟩⟩
  have htile := sosMixedLocality_stackCoverTile_eq_face (hφ := hφ) tc q hqface rfl
  have hbase : sosStackCoverComponentPeriodicTiles h C ⊆
      sosEnlargedComponentPattern S h C :=
    sosEnlargedComponentPattern_containsBase S h C
  refine ⟨hqface, ?_⟩
  change projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.1
        ⟨q.1, (orientedReferenceFace_positive_of_monotone φ.1 hφ q
          (Interface.historyFootprint_subset h C hq)).2⟩) ∈ P
  rw [← htile]
  exact hQ (sosStackCoverTileToPeriodicTile (hφ := hφ) tc) (hbase hinc)

/-- The quotient base footprint of an isolated connected component is unchanged by isolation. -/
theorem sosMixedEnvelopes_singleComponentHistory_tiles
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (C : (historyOverlapGraph h).ConnectedComponent) :
    sosStackCoverComponentPeriodicTiles
        (sosMixedEnvelopes_singleComponentHistory h C).history
        (sosMixedEnvelopes_singleComponentHistory h C).component =
      sosStackCoverComponentPeriodicTiles h C := by
  exact sosEnlargedIsolatedComponent_tiles h C

/-- The isolated component of a connected atom's host is its original history. -/
theorem sosMixedEnvelopes_connectedAtom_isolation
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (a : SosEnlargedBaseAtom φ hφ) :
    (sosMixedEnvelopes_singleComponentHistory a.1 (sosBaseAtomComponent a)).history = a.1 := by
  change sosSelectedTwoStepHistory a.1
      (fun C => C = sosBaseAtomComponent a) = a.1
  exact sosGrouping_connectedIsolation_eq a.1 a.2 (sosBaseAtomComponent a)

/-- The all-defects condition makes a single-component history connected. -/
theorem sosMixedEnvelopes_singleComponent_connected
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    (historyOverlapGraph X.history).Connected := by
  letI : Nonempty (HistoryDefect X.history) := by
    obtain ⟨d, hd⟩ := X.component.nonempty_supp
    exact ⟨d⟩
  refine ⟨?_⟩
  intro d e
  have hd : (historyOverlapGraph X.history).connectedComponentMk d = X.component :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff X.component d).mp
      (X.allDefectsInComponent d)
  have he : (historyOverlapGraph X.history).connectedComponentMk e = X.component :=
    (SimpleGraph.ConnectedComponent.mem_supp_iff X.component e).mp
      (X.allDefectsInComponent e)
  exact SimpleGraph.ConnectedComponent.exact (hd.trans he.symm)

/-- A single-component history and its connected base atom contain the same two-step data. -/
noncomputable def sosMixedEnvelopes_singleComponentAtomEquiv
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} :
    SosSingleComponentHistory n Θ₁ Θ₂ φ hφ ≃ SosEnlargedBaseAtom φ hφ where
  toFun X := ⟨X.history, sosMixedEnvelopes_singleComponent_connected X⟩
  invFun a := sosMixedEnvelopes_singleComponentHistory a.1 (sosBaseAtomComponent a)
  left_inv X := by
    letI : Subsingleton (historyOverlapGraph X.history).ConnectedComponent :=
      (sosMixedEnvelopes_singleComponent_connected X).preconnected.subsingleton_connectedComponent
    have hC : sosBaseAtomComponent
        (⟨X.history, sosMixedEnvelopes_singleComponent_connected X⟩ :
          SosEnlargedBaseAtom φ hφ) = X.component := Subsingleton.elim _ _
    apply sosPositiveLocality_singleComponentHistory_ext_of_history_eq
    change sosSelectedTwoStepHistory X.history
        (fun C => C = sosBaseAtomComponent
          (⟨X.history, sosMixedEnvelopes_singleComponent_connected X⟩ :
            SosEnlargedBaseAtom φ hφ)) = X.history
    rw [hC]
    exact sosGrouping_connectedIsolation_eq X.history
      (sosMixedEnvelopes_singleComponent_connected X) X.component
  right_inv a := by
    apply Subtype.ext
    exact sosMixedEnvelopes_connectedAtom_isolation a

/-- Transport an atom whose enlarged pattern lies in the common quotient pattern. Its entire
carried lift is then contained in the common physical face slice. -/
noncomputable def sosMixedEnvelopes_localAtomComponentTransport
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceSlice : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (a : SosEnlargedBaseAtom φ hφ)
    (hQa : ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P) :
    SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ := by
  let X := sosMixedEnvelopes_singleComponentHistory a.1 (sosBaseAtomComponent a)
  have hQX : ∀ t, t ∈ sosEnlargedComponentPattern S X.history X.component → t ∈ P := by
    intro t ht
    have heq : sosEnlargedComponentPattern S X.history X.component =
        sosBaseAtomPattern S a := by
      dsimp [X, sosMixedEnvelopes_singleComponentHistory, sosBaseAtomPattern,
        sosBaseAtomComponent]
      exact sosEnlargedComponentPattern_isolation S a.1 (sosBaseAtomComponent a)
    rw [heq] at ht
    exact hQa t ht
  let A := sosSingleComponentFootprint X
  have hAF : sosSingleComponentFootprint X ⊆ F := by
    intro q hq
    have hqPattern := sosMixedEnvelopes_componentFootprint_subset_pattern_of_Q
      S X.history X.component P hQX hq
    exact hfaceSlice hqPattern
  have hAψ : A ⊆ orientedReferenceFaces ψ.1 := hAF.trans hFψ
  exact sosPositiveLocality_componentHistoryTransport
    (hφ := hφ) (hψ := hψ) X A rfl hAψ

/-- The common-lift transport preserves the component base tiles, selected enlarged pattern,
and excess of each local atom. -/
theorem sosMixedEnvelopes_localAtomComponentTransport_data
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceSlice : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (a : SosEnlargedBaseAtom φ hφ)
    (hQa : ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P) :
    let X := sosMixedEnvelopes_singleComponentHistory a.1 (sosBaseAtomComponent a)
    let Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ :=
      sosMixedEnvelopes_localAtomComponentTransport S P hPφ hPψ F hfaceSlice hFψ a hQa
    sosStackCoverComponentPeriodicTiles Y.history Y.component =
        sosBaseAtomFootprint a ∧
      sosEnlargedComponentPattern S Y.history Y.component = sosBaseAtomPattern S a ∧
      Y.history.excess = a.1.excess := by
  dsimp only
  let X := sosMixedEnvelopes_singleComponentHistory a.1 (sosBaseAtomComponent a)
  let A := sosSingleComponentFootprint X
  let Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ :=
    sosMixedEnvelopes_localAtomComponentTransport S P hPφ hPψ F hfaceSlice hFψ a hQa
  have hXfoot : sosSingleComponentFootprint X = sosSingleComponentFootprint X := rfl
  have hAF : A ⊆ F := by
    exact (sosMixedEnvelopes_componentFootprint_subset_pattern_of_Q
      S X.history X.component P
      (by
        intro t ht
        have heq : sosEnlargedComponentPattern S X.history X.component =
            sosBaseAtomPattern S a := by
          dsimp [X, sosMixedEnvelopes_singleComponentHistory, sosBaseAtomPattern,
            sosBaseAtomComponent]
          exact sosEnlargedComponentPattern_isolation S a.1 (sosBaseAtomComponent a)
        rw [heq] at ht
        exact hQa t ht)).trans hfaceSlice
  have hXφ : A ⊆ orientedReferenceFaces φ.1 := hAF.trans hFφ
  have hXψ : A ⊆ orientedReferenceFaces ψ.1 := hAF.trans hFψ
  have hlocal := sosMixedComponentTransport_localData
    (hφ := hφ) (hψ := hψ) X A hXfoot hXφ hXψ
  have htileSource : sosStackCoverComponentPeriodicTiles X.history X.component =
      sosBaseAtomFootprint a := by
    change sosStackCoverComponentPeriodicTiles
        (sosSelectedTwoStepHistory a.1 (fun D => D = sosBaseAtomComponent a))
        (sosEnlargedIsolatedComponent a.1 (sosBaseAtomComponent a)) =
      sosStackCoverComponentPeriodicTiles a.1 (sosBaseAtomComponent a)
    exact sosEnlargedIsolatedComponent_tiles a.1 (sosBaseAtomComponent a)
  have htileTarget : sosStackCoverComponentPeriodicTiles Y.history Y.component =
      sosBaseAtomFootprint a := hlocal.1.symm.trans htileSource
  have hpatternSource : sosEnlargedComponentPattern S X.history X.component =
      sosBaseAtomPattern S a := by
    dsimp [X, sosBaseAtomPattern, sosBaseAtomComponent,
      sosMixedEnvelopes_singleComponentHistory]
    exact sosEnlargedComponentPattern_isolation S a.1 (sosBaseAtomComponent a)
  have hQsource : sosEnlargedComponentPattern S X.history X.component ⊆ P := by
    intro t ht
    have ht' : t ∈ sosBaseAtomPattern S a := by
      rw [← hpatternSource]
      exact ht
    exact hQa t ht'
  have hQeq := sosMixedComponentPattern_eq_of_localData
    (hφ := hφ) (hψ := hψ) S X
    A hXfoot hXφ hXψ
    P hPφ hPψ hQsource
  have hpatternTarget : sosEnlargedComponentPattern S Y.history Y.component =
      sosBaseAtomPattern S a := by
    exact hQeq.symm.trans hpatternSource
  have hexcess : Y.history.excess = a.1.excess := by
    have htransport := sosPositiveLocality_componentHistoryTransport_excess
      (hφ := hφ) (hψ := hψ) X A rfl hXψ
    have hsource : X.history.excess = a.1.excess := by
      rw [show X.history = a.1 from sosMixedEnvelopes_connectedAtom_isolation a]
    exact htransport.trans hsource
  exact ⟨htileTarget, hpatternTarget, hexcess⟩

/-- Base atoms whose selected enlarged patterns are contained in a fixed periodic pattern. -/
abbrev SosMixedLocalBaseAtom
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :=
  {a : SosEnlargedBaseAtom φ hφ //
    ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P}

/-- Relabel one local connected base atom across the common lifted face slice. -/
noncomputable def sosMixedEnvelopes_localAtomTransportMap
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1) :
    SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) →
      SosMixedLocalBaseAtom S P (φ := ψ) (hφ := hψ) := by
  intro a
  let X := sosMixedEnvelopes_singleComponentHistory a.1.1 (sosBaseAtomComponent a.1)
  let Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ :=
    sosMixedEnvelopes_localAtomComponentTransport S P hPφ hPψ F
      hfaceφ hFψ a.1 a.2
  have hconnX : (historyOverlapGraph X.history).Connected := by
    simpa [X, sosMixedEnvelopes_singleComponentHistory] using
      sosGrouping_singleComponent_connected a.1.1 (sosBaseAtomComponent a.1)
  have hconnY : (historyOverlapGraph Y.history).Connected := by
    have hAF : sosSingleComponentFootprint X ⊆ F :=
      (sosMixedEnvelopes_componentFootprint_subset_pattern_of_Q
        S X.history X.component P (by
          intro t ht
          have heq : sosEnlargedComponentPattern S X.history X.component =
              sosBaseAtomPattern S a.1 := by
            dsimp [X, sosMixedEnvelopes_singleComponentHistory,
              sosBaseAtomPattern, sosBaseAtomComponent]
            exact sosEnlargedComponentPattern_isolation S a.1.1
              (sosBaseAtomComponent a.1)
          rw [heq] at ht
          exact a.2 t ht)).trans hfaceφ
    have hAψ : sosSingleComponentFootprint X ⊆ orientedReferenceFaces ψ.1 :=
      hAF.trans hFψ
    exact (sosPositiveLocality_historyOverlapGraphIso
      (hφ := hφ) (hψ := hψ) X (sosSingleComponentFootprint X) rfl
      hAψ).connected_iff.mp hconnX
  let b : SosEnlargedBaseAtom ψ hψ := ⟨Y.history, hconnY⟩
  have hdata := sosMixedEnvelopes_localAtomComponentTransport_data
    (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hfaceφ hFφ hFψ a.1 a.2
  have hbPattern : sosBaseAtomPattern S b =
      sosEnlargedComponentPattern S Y.history Y.component := by
    change sosEnlargedComponentPattern S Y.history (sosBaseAtomComponent b) = _
    letI : Subsingleton (historyOverlapGraph Y.history).ConnectedComponent :=
      hconnY.preconnected.subsingleton_connectedComponent
    exact congrArg (sosEnlargedComponentPattern S Y.history) (Subsingleton.elim _ _)
  refine ⟨b, ?_⟩
  intro t ht
  have ht' : t ∈ sosEnlargedComponentPattern S Y.history Y.component := by
    rw [hbPattern] at ht
    exact ht
  rw [hdata.2.1] at ht'
  exact a.2 t ht'

theorem sosMixedEnvelopes_localAtomTransportMap_history
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
    (sosMixedEnvelopes_localAtomTransportMap S P hPφ hPψ F
      hfaceφ hfaceψ hFφ hFψ a).1.1 =
      (sosMixedEnvelopes_localAtomComponentTransport S P hPφ hPψ F
        hfaceφ hFψ a.1 a.2).history := rfl

theorem sosMixedEnvelopes_singleComponentAtomEquiv_pattern
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    sosBaseAtomPattern S (sosMixedEnvelopes_singleComponentAtomEquiv X) =
      sosEnlargedComponentPattern S X.history X.component := by
  let a := sosMixedEnvelopes_singleComponentAtomEquiv X
  have hconn := sosMixedEnvelopes_singleComponent_connected X
  letI : Subsingleton (historyOverlapGraph a.1).ConnectedComponent :=
    hconn.preconnected.subsingleton_connectedComponent
  have hcomponent : sosBaseAtomComponent a = X.component := Subsingleton.elim _ _
  change sosEnlargedComponentPattern S X.history (sosBaseAtomComponent a) = _
  rw [hcomponent]

/-- The single-component atom equivalence retains its quotient tile footprint. -/
theorem sosMixedEnvelopes_singleComponentAtomEquiv_footprint
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ) :
    sosBaseAtomFootprint (sosMixedEnvelopes_singleComponentAtomEquiv X) =
      sosStackCoverComponentPeriodicTiles X.history X.component := by
  let a := sosMixedEnvelopes_singleComponentAtomEquiv X
  have hconn := sosMixedEnvelopes_singleComponent_connected X
  letI : Subsingleton (historyOverlapGraph a.1).ConnectedComponent :=
    hconn.preconnected.subsingleton_connectedComponent
  have hcomponent : sosBaseAtomComponent a = X.component := Subsingleton.elim _ _
  change sosStackCoverComponentPeriodicTiles X.history (sosBaseAtomComponent a) = _
  rw [hcomponent]

abbrev SosMixedLocalComponentHistoryCarrier
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Set OrientedReferenceFace) :=
  {X : SosMixedComponentHistoryCarrier φ hφ F //
    ∀ t, t ∈ sosEnlargedComponentPattern S X.1.history X.1.component → t ∈ P}

noncomputable def sosMixedEnvelopes_localAtomComponentHistoryEquiv
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Set OrientedReferenceFace)
    (hface : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F) :
    SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) ≃
      SosMixedLocalComponentHistoryCarrier S P F (φ := φ) (hφ := hφ) := by
  let e := sosMixedEnvelopes_singleComponentAtomEquiv
      (φ := φ) (hφ := hφ)
  let qA : SosEnlargedBaseAtom φ hφ → Prop := fun a =>
    ∀ t, t ∈ sosBaseAtomPattern S a → t ∈ P
  let qX : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ → Prop := fun X =>
    sosSingleComponentFootprint X ⊆ F ∧
      ∀ t, t ∈ sosEnlargedComponentPattern S X.history X.component → t ∈ P
  let eFlat := e.symm.subtypeEquiv (p := qA) (q := qX) (by
    intro a
    have hpattern :
        sosEnlargedComponentPattern S (e.symm a).history (e.symm a).component =
          sosBaseAtomPattern S a := by
      calc
        _ = sosBaseAtomPattern S (e (e.symm a)) :=
          (sosMixedEnvelopes_singleComponentAtomEquiv_pattern S (e.symm a)).symm
        _ = sosBaseAtomPattern S a := congrArg (sosBaseAtomPattern S) (e.apply_symm_apply a)
    constructor
    · intro hQa
      have hQX : sosEnlargedComponentPattern S (e.symm a).history
          (e.symm a).component ⊆ P := by
        intro t ht
        rw [hpattern] at ht
        exact hQa t ht
      refine ⟨?_, hQX⟩
      exact (sosMixedEnvelopes_componentFootprint_subset_pattern_of_Q
        S (e.symm a).history (e.symm a).component P hQX).trans hface
    · rintro ⟨_, hQX⟩ t ht
      rw [← hpattern] at ht
      exact hQX t ht)
  exact eFlat.trans
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (fun X : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ =>
        sosSingleComponentFootprint X ⊆ F)
      (fun X => ∀ t, t ∈ sosEnlargedComponentPattern S X.history X.component → t ∈ P)).symm

theorem sosMixedEnvelopes_localAtomComponentHistoryEquiv_pattern
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Set OrientedReferenceFace)
    (hface : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
    sosEnlargedComponentPattern S
        (sosMixedEnvelopes_localAtomComponentHistoryEquiv
          (φ := φ) (hφ := hφ) S P F hface a).1.1.history
        (sosMixedEnvelopes_localAtomComponentHistoryEquiv
          (φ := φ) (hφ := hφ) S P F hface a).1.1.component =
      sosBaseAtomPattern S a.1 := by
  let e := sosMixedEnvelopes_singleComponentAtomEquiv
    (φ := φ) (hφ := hφ)
  have hpattern : sosEnlargedComponentPattern S (e.symm a.1).history
      (e.symm a.1).component = sosBaseAtomPattern S a.1 := by
    calc
      _ = sosBaseAtomPattern S (e (e.symm a.1)) :=
        (sosMixedEnvelopes_singleComponentAtomEquiv_pattern S (e.symm a.1)).symm
      _ = sosBaseAtomPattern S a.1 :=
        congrArg (sosBaseAtomPattern S) (e.apply_symm_apply a.1)
  change sosEnlargedComponentPattern S (e.symm a.1).history
      (e.symm a.1).component = sosBaseAtomPattern S a.1
  exact hpattern

theorem sosMixedEnvelopes_localAtomComponentHistoryEquiv_symm_pattern
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (F : Set OrientedReferenceFace)
    (hface : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (X : SosMixedLocalComponentHistoryCarrier S P F (φ := φ) (hφ := hφ)) :
    sosBaseAtomPattern S
        ((sosMixedEnvelopes_localAtomComponentHistoryEquiv
          (φ := φ) (hφ := hφ) S P F hface).symm X).1 =
      sosEnlargedComponentPattern S X.1.1.history X.1.1.component := by
  let e := sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := φ) (hφ := hφ) S P F hface
  let a := e.symm X
  have hpattern := sosMixedEnvelopes_localAtomComponentHistoryEquiv_pattern
    (φ := φ) (hφ := hφ) S P F hface a
  have heq : e a = X := e.apply_symm_apply X
  calc
    _ = sosBaseAtomPattern S a.1 := rfl
    _ = sosEnlargedComponentPattern S (e a).1.1.history (e a).1.1.component := hpattern.symm
    _ = sosEnlargedComponentPattern S X.1.1.history X.1.1.component := by rw [heq]

noncomputable def sosMixedEnvelopes_localComponentHistoryEquiv
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1) :
    SosMixedLocalComponentHistoryCarrier S P F (φ := φ) (hφ := hφ) ≃
      SosMixedLocalComponentHistoryCarrier S P F (φ := ψ) (hφ := hψ) := by
  let e := sosMixedEnvelopes_componentHistoryEquiv
    (hφ := hφ) (hψ := hψ) F hFφ hFψ
  let eRev := sosMixedEnvelopes_componentHistoryEquiv
    (hφ := hψ) (hψ := hφ) F hFψ hFφ
  have hSymm : e.symm = eRev := by
    ext X
    rfl
  exact e.subtypeEquiv (by
    intro X
    constructor
    · intro hQ
      have hAφ : sosSingleComponentFootprint X.1 ⊆ orientedReferenceFaces φ.1 :=
        X.2.trans hFφ
      have hAψ : sosSingleComponentFootprint X.1 ⊆ orientedReferenceFaces ψ.1 :=
        X.2.trans hFψ
      have hpat := sosMixedComponentPattern_eq_of_localData
        (hφ := hφ) (hψ := hψ) S X.1 (sosSingleComponentFootprint X.1) rfl
        hAφ hAψ P hPφ hPψ hQ
      have hEquiv := sosMixedEnvelopes_componentHistoryEquiv_apply
        (hφ := hφ) (hψ := hψ) (P := F) hFφ hFψ X
      have hEquiv' : (e X).1 =
          sosPositiveLocality_componentHistoryTransport
            (hφ := hφ) (hψ := hψ) X.1 (sosSingleComponentFootprint X.1) rfl hAψ := by
        simpa [sosMixedEnvelopes_transportComponentHistory] using hEquiv
      have hEquivPattern := congrArg
        (fun Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ =>
          sosEnlargedComponentPattern S Y.history Y.component) hEquiv'
      have hpat := hpat.trans (by
        simpa [sosPositiveLocality_componentHistoryTransport] using hEquivPattern.symm)
      intro t ht
      have hmem : t ∈ sosEnlargedComponentPattern S X.1.history X.1.component ↔
          t ∈ sosEnlargedComponentPattern S (e X).1.history (e X).1.component := by
        rw [hpat]
      exact hQ t (hmem.mpr ht)
    · intro hQ
      have hAψ : sosSingleComponentFootprint (e X).1 ⊆ orientedReferenceFaces ψ.1 :=
        (e X).2.trans hFψ
      have hAφ : sosSingleComponentFootprint (e X).1 ⊆ orientedReferenceFaces φ.1 :=
        (e X).2.trans hFφ
      have hpat := sosMixedComponentPattern_eq_of_localData
        (hφ := hψ) (hψ := hφ) S (e X).1
        (sosSingleComponentFootprint (e X).1) rfl hAψ hAφ P hPψ hPφ hQ
      have hEquivRev := sosMixedEnvelopes_componentHistoryEquiv_apply
        (hφ := hψ) (hψ := hφ) (P := F) hFψ hFφ (e X)
      have hEquivRev' : (eRev (e X)).1 =
          sosPositiveLocality_componentHistoryTransport
            (hφ := hψ) (hψ := hφ) (e X).1
            (sosSingleComponentFootprint (e X).1) rfl hAφ := by
        simpa [sosMixedEnvelopes_transportComponentHistory] using hEquivRev
      have hEquivRevPattern := congrArg
        (fun Y : SosSingleComponentHistory n Θ₁ Θ₂ φ hφ =>
          sosEnlargedComponentPattern S Y.history Y.component) hEquivRev'
      have hpat' := hpat.trans (by
        simpa [sosPositiveLocality_componentHistoryTransport] using hEquivRevPattern.symm)
      have heq : eRev (e X) = X := by
        rw [← hSymm]
        exact e.symm_apply_apply X
      have hpat := hpat'.trans
        (congrArg (fun Y : SosMixedComponentHistoryCarrier φ hφ F =>
          sosEnlargedComponentPattern S Y.1.history Y.1.component) heq)
      intro t ht
      have hmem : t ∈ sosEnlargedComponentPattern S (e X).1.history (e X).1.component ↔
          t ∈ sosEnlargedComponentPattern S X.1.history X.1.component := by
        rw [hpat]
      exact hQ t (hmem.mpr ht))

theorem sosMixedEnvelopes_localComponentHistoryEquiv_pattern
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (X : SosMixedLocalComponentHistoryCarrier S P F (φ := φ) (hφ := hφ)) :
    sosEnlargedComponentPattern S X.1.1.history X.1.1.component =
      sosEnlargedComponentPattern S
        (sosMixedEnvelopes_localComponentHistoryEquiv
          (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X).1.1.history
        (sosMixedEnvelopes_localComponentHistoryEquiv
          (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X).1.1.component := by
  let e := sosMixedEnvelopes_componentHistoryEquiv
    (hφ := hφ) (hψ := hψ) F hFφ hFψ
  have hAφ : sosSingleComponentFootprint X.1.1 ⊆ orientedReferenceFaces φ.1 :=
    X.1.2.trans hFφ
  have hAψ : sosSingleComponentFootprint X.1.1 ⊆ orientedReferenceFaces ψ.1 :=
    X.1.2.trans hFψ
  have hpat := sosMixedComponentPattern_eq_of_localData
    (hφ := hφ) (hψ := hψ) S X.1.1 (sosSingleComponentFootprint X.1.1) rfl
    hAφ hAψ P hPφ hPψ X.2
  have hEquiv := sosMixedEnvelopes_componentHistoryEquiv_apply
    (hφ := hφ) (hψ := hψ) (P := F) hFφ hFψ X.1
  have hEquiv' : (e X.1).1 =
      sosPositiveLocality_componentHistoryTransport
        (hφ := hφ) (hψ := hψ) X.1.1
        (sosSingleComponentFootprint X.1.1) rfl hAψ := by
    simpa [sosMixedEnvelopes_transportComponentHistory] using hEquiv
  have hEquivPattern := congrArg
    (fun Y : SosSingleComponentHistory n Θ₁ Θ₂ ψ hψ =>
      sosEnlargedComponentPattern S Y.history Y.component) hEquiv'
  have hpat' := hpat.trans (by
    simpa [sosPositiveLocality_componentHistoryTransport] using hEquivPattern.symm)
  change sosEnlargedComponentPattern S X.1.1.history X.1.1.component =
    sosEnlargedComponentPattern S (e X.1).1.history (e X.1).1.component
  exact hpat'

noncomputable def sosMixedEnvelopes_localAtomTransportEquiv
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1) :
    SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ) ≃
      SosMixedLocalBaseAtom S P (φ := ψ) (hφ := hψ) :=
  (sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := φ) (hφ := hφ) S P F hfaceφ).trans
  ((sosMixedEnvelopes_localComponentHistoryEquiv
      (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ).trans
    (sosMixedEnvelopes_localAtomComponentHistoryEquiv
      (φ := ψ) (hφ := hψ) S P F hfaceψ).symm)

theorem sosMixedEnvelopes_localAtomTransportEquiv_pattern
    {β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (F : Set OrientedReferenceFace)
    (hfaceφ : sosMixedEnvelopes_patternFaceSet φ hφ P ⊆ F)
    (hfaceψ : sosMixedEnvelopes_patternFaceSet ψ hψ P ⊆ F)
    (hFφ : F ⊆ orientedReferenceFaces φ.1)
    (hFψ : F ⊆ orientedReferenceFaces ψ.1)
    (a : SosMixedLocalBaseAtom S P (φ := φ) (hφ := hφ)) :
    sosBaseAtomPattern S
        (sosMixedEnvelopes_localAtomTransportEquiv S P hPφ hPψ F
          hfaceφ hfaceψ hFφ hFψ a).1 = sosBaseAtomPattern S a.1 := by
  let eφ := sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := φ) (hφ := hφ) S P F hfaceφ
  let eH := sosMixedEnvelopes_localComponentHistoryEquiv
    (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ
  let eψ := sosMixedEnvelopes_localAtomComponentHistoryEquiv
    (φ := ψ) (hφ := hψ) S P F hfaceψ
  let X := eφ a
  let Y := eH X
  let b := eψ.symm Y
  have hsource := sosMixedEnvelopes_localAtomComponentHistoryEquiv_pattern
    (φ := φ) (hφ := hφ) S P F hfaceφ a
  have hmiddle := sosMixedEnvelopes_localComponentHistoryEquiv_pattern
    (hφ := hφ) (hψ := hψ) S P hPφ hPψ F hFφ hFψ X
  have htarget := sosMixedEnvelopes_localAtomComponentHistoryEquiv_symm_pattern
    (φ := ψ) (hφ := hψ) S P F hfaceψ Y
  change sosBaseAtomPattern S b.1 = sosBaseAtomPattern S a.1
  calc
    _ = sosEnlargedComponentPattern S Y.1.1.history Y.1.1.component := htarget
    _ = sosEnlargedComponentPattern S X.1.1.history X.1.1.component := hmiddle.symm
    _ = sosBaseAtomPattern S a.1 := hsource

end
end TiltedIsing.Impl.Sos
end
