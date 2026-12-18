-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ExpandedFootprintProjectionBound
public import TiltedIsing.Impl.Interface.QuotientGraphFootprint

/-! # Unique reference tile through each quotient triangle

The proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`] counts each newly selected reference lozenge by a
triangle outside the old support. This requires uniqueness on the
physical quotient, retaining the direction label even on small tori.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- A monotone physical reference supplies the existing periodic footprint
reference carrier, with periodicity proved from its actual physical periods. -/
def physicalFootprintReference (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (href : IsMonotoneSurface φ.1) : PeriodicFootprintReference n Θ₁ Θ₂ where
  spin := φ.1
  monotone := periodicReference_monotone3 φ href
  ends := hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ φ.property.choose φ.1 φ.property.choose_spec
  periodic c γ hγ := by
    have hp : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ ((c + γ) - c) := by
      simpa using (mem_physicalLattice n Θ₁ Θ₂ γ).mp hγ
    exact (spin_eq_of_period n Θ₁ Θ₂ φ.property.choose φ.1 φ.property.choose_spec hp).symm

/-- Two physical reference faces incident to the same quotient triangle
are the same physical face orbit, including their normal and orientation. -/
theorem referenceFaceOrbit_eq_of_triangleOrbit
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (href : IsMonotoneSurface φ.1)
    (q r : OrientedReferenceFace) (hq : q ∈ orientedReferenceFaces φ.1)
    (hr : r ∈ orientedReferenceFaces φ.1)
    (v w : HexVertex) (hv : v ∈ projectedPlaquetteTriangles q.1)
    (hw : w ∈ projectedPlaquetteTriangles r.1)
    (hvw : quotientHex (diagonalLattice n Θ₁ Θ₂) v =
      quotientHex (diagonalLattice n Θ₁ Θ₂) w) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q =
      quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r := by
  let F := physicalFootprintReference φ href
  have hq' := orientedReferenceFace_positive_of_monotone φ.1 href q hq
  have hr' := orientedReferenceFace_positive_of_monotone φ.1 href r hr
  let qs : SurfacePlaquette F.spin := ⟨q.1,hq'.2⟩
  let rs : SurfacePlaquette F.spin := ⟨r.1,hr'.2⟩
  obtain ⟨⟨p,hp⟩,hcolor⟩ := (quotientHex_eq_iff _ _ _).mp hvw
  let γ := physicalPeriods n Θ₁ Θ₂ p
  have hγ : γ ∈ physicalLattice n Θ₁ Θ₂ := ⟨p,rfl⟩
  let rt := F.translateFace γ hγ rs
  have htranslate : v = translateHex (diagProj γ) w := by
    apply Prod.ext
    · change v.1 = w.1 + diagonalPeriods n Θ₁ Θ₂ p
      rw [hp]; abel
    · exact hcolor
  have hvt : v = (surfacePlaquetteEdge F.spin rt).1 ∨
      v = (surfacePlaquetteEdge F.spin rt).2 := by
    have he := plaquetteEdge_translate r.1.1 γ r.1.2
    change _ = (plaquetteEdge (r.1.1 + γ) r.1.2).1 ∨
      _ = (plaquetteEdge (r.1.1 + γ) r.1.2).2
    rw [he,htranslate]
    have hw' : w = (plaquetteEdge r.1.1 r.1.2).1 ∨
        w = (plaquetteEdge r.1.1 r.1.2).2 := by simpa [projectedPlaquetteTriangles] using hw
    exact hw'.imp (congrArg _) (congrArg _)
  have hvq : v = (surfacePlaquetteEdge F.spin qs).1 ∨
      v = (surfacePlaquetteEdge F.spin qs).2 := by simpa [qs,surfacePlaquetteEdge,projectedPlaquetteTriangles] using hv
  obtain ⟨e,_,hu⟩ := (monotoneSurface_isPerfectMatching F.spin F.monotone F.ends).2.2 v
  have heq : surfacePlaquetteEdge F.spin qs = surfacePlaquetteEdge F.spin rt :=
    (hu _ ⟨⟨qs,rfl⟩,hvq⟩).trans (hu _ ⟨⟨rt,rfl⟩,hvt⟩).symm
  have hqr := (monotoneSurface_isPerfectMatching F.spin F.monotone F.ends).1 heq
  have hc : q.1.1 = r.1.1 + γ := congrArg (fun s : SurfacePlaquette F.spin => s.val.1) hqr
  have hi : q.1.2 = r.1.2 := congrArg (fun s : SurfacePlaquette F.spin => s.val.2) hqr
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      rw [interface_quotientPhysicalPeriods]
      change q.1.1 - r.1.1 ∈ physicalLattice n Θ₁ Θ₂
      simpa [hc] using hγ
    · exact hi
  · exact hq'.1.trans hr'.1.symm

/-- Physical-orbit triangle incidence has the same uniqueness property. -/
theorem referenceFaceOrbit_eq_of_incidence
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (href : IsMonotoneSurface φ.1)
    (q r : QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))
    (hq : q ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (hr : r ∈ interfaceQuotientFaces n Θ₁ Θ₂ φ.1)
    (v : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hvq : v ∈ interfaceQuotientPlaquetteTriangles q.1)
    (hvr : v ∈ interfaceQuotientPlaquetteTriangles r.1) : q = r := by
  obtain ⟨q,hq,rfl⟩ := hq
  obtain ⟨r,hr,rfl⟩ := hr
  rw [show (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q).1 =
    (QuotientAddGroup.mk q.1.1,q.1.2) from rfl,
    interfaceQuotientPlaquetteTriangles_mk] at hvq
  rw [show (quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) r).1 =
    (QuotientAddGroup.mk r.1.1,r.1.2) from rfl,
    interfaceQuotientPlaquetteTriangles_mk] at hvr
  have hqv : v = quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge q.1.1 q.1.2).1 ∨
      v = quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge q.1.1 q.1.2).2 := by
    simpa [quotientPlaquetteTriangles] using hvq
  have hrv : v = quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).1 ∨
      v = quotientHex (diagonalLattice n Θ₁ Θ₂) (plaquetteEdge r.1.1 r.1.2).2 := by
    simpa [quotientPlaquetteTriangles] using hvr
  rcases hqv with hqv | hqv <;> rcases hrv with hrv | hrv
  all_goals
    exact referenceFaceOrbit_eq_of_triangleOrbit φ href q r hq hr _ _
      (by simp [projectedPlaquetteTriangles]) (by simp [projectedPlaquetteTriangles])
      (hqv.symm.trans hrv)

end
end TiltedIsing.Impl.Interface
