-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFaceWindow
public import TiltedIsing.Impl.RG.PeriodicLocalityTransport

/-! # Alignment of independently chosen physical lifts

Lemma 4.13 [`lem:sos-small-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The intrinsic lift of a connected
quotient pattern determines one diagonal shift for its entire physical
face window, including all inherited period translates.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- Translate a physical oriented face, retaining its normal and spin label. -/
def sosLocalityFaceShift (v : Cube) : OrientedReferenceFace ≃ OrientedReferenceFace where
  toFun q := ((q.1.1 + v, q.1.2), q.2)
  invFun q := ((q.1.1 - v, q.1.2), q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- A diagonal change of the physical lift leaves the projected lozenge unchanged. -/
theorem sosLocalityFacePeriodicTile_diagonalShift (n Θ₁ Θ₂ : ℕ+)
    (K : ℤ) (q : OrientedReferenceFace) :
    sosLocalityFacePeriodicTile n Θ₁ Θ₂ (sosLocalityFaceShift (K,K,K) q) =
      sosLocalityFacePeriodicTile n Θ₁ Θ₂ q := by
  unfold sosLocalityFacePeriodicTile
  change projectPeriodicTile n Θ₁ Θ₂ (plaquetteEdge (q.1.1 + (K,K,K)) q.1.2) = _
  rw [plaquetteEdge_translate]
  simp [diagProj, translateHex, ← Prod.zero_eq_mk]

private theorem alignment_faceAt_orientation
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
theorem sosSmallLocality_faceAt_projects_to_tile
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
  have hfaceOrient := alignment_faceAt_orientation φ t q ht
  have hmatchOrient : φ.matching.val b = t.2 := by
    change φ.orientation b = t.2
    simpa [b, PeriodicFootprintReference.orientation] using hfaceOrient
  have horient' :
      (projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge φ.spin q₀)).2 = t.2 := by
    rw [horient, hanchor]
    exact hmatchOrient
  simpa [b, q₀] using Prod.ext hanchor horient'

variable {n Θ₁ Θ₂ : ℕ+}
  {φ ψ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {hψ : IsMonotoneSurface ψ.1}

/-- The representative-face shift extends to every face of the full
period-saturated window. In particular the shift does not depend on the
candidate support or on a choice of a representative of its face orbit. -/
theorem sosSmallLocality_faceWindow_shift_subset
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (K : ℤ)
    (hface : ∀ t ∈ P,
      ((physicalFootprintReference φ hφ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
      ((physicalFootprintReference φ hφ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 + (K,K,K)) :
    sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow φ P ⊆
      sosSmallLocality_faceWindow ψ P := by
  rintro _ ⟨q, hq, rfl⟩
  let F := physicalFootprintReference φ hφ
  let G := physicalFootprintReference ψ hψ
  have hpos := orientedReferenceFace_positive_of_monotone φ.1 hφ q hq.1
  let a : SurfacePlaquette F.spin := ⟨q.1, hpos.2⟩
  let t := sosLocalityFacePeriodicTile n Θ₁ Θ₂ q
  let b := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1
  have ht : projectPeriodicTile n Θ₁ Θ₂ (surfacePlaquetteEdge F.spin a) = t := rfl
  have hrep := sosSmallLocality_faceAt_projects_to_tile F t a ht
  obtain ⟨γ, hγ, hc, hi⟩ := (F.projectFace_eq_iff a (F.faceAt b)).mp (ht.trans hrep.symm)
  let r := G.translateFace γ hγ (G.faceAt b)
  have hr : r.val = (q.1.1 + (K,K,K), q.1.2) := by
    apply Prod.ext
    · change (G.faceAt b).val.1 + γ = q.1.1 + (K,K,K)
      rw [(hface t hq.2).2]
      change q.1.1 = (F.faceAt b).val.1 + γ at hc
      rw [hc]
      abel
    · exact (hface t hq.2).1.symm.trans hi.symm
  refine ⟨?_, ?_⟩
  · change ψ.1 (q.1.1 + (K,K,K)) ≠
        ψ.1 (q.1.1 + (K,K,K) + TiltedIsing.unitVec q.1.2) ∧
        ψ.1 (q.1.1 + (K,K,K)) = q.2
    have hp := r.property
    change IsSurfacePlaquette ψ.1 r.val.1 r.val.2 at hp
    rw [hr] at hp
    exact ⟨by rw [hp.1, hp.2]; decide, hp.1.trans hpos.1.symm⟩
  · rw [sosLocalityFacePeriodicTile_diagonalShift]
    exact hq.2

include hφ hψ in
/-- Any two containing references of a connected quotient pattern have
physical face windows differing by one common diagonal translation.
This discharges lift alignment without a common-physical-lift premise. -/
theorem sosSmallLocality_faceWindow_intrinsicTranslation
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    ∃ K : ℤ, sosLocalityFaceShift (K,K,K) '' sosSmallLocality_faceWindow φ P =
      sosSmallLocality_faceWindow ψ P := by
  obtain ⟨K, hK⟩ := periodicReference_faceAt_intrinsicTranslation
    (physicalFootprintReference φ hφ) (physicalFootprintReference ψ hψ) P hPφ hPψ hconn
  refine ⟨K, Set.Subset.antisymm
    (sosSmallLocality_faceWindow_shift_subset (hφ := hφ) (hψ := hψ) P K hK) ?_⟩
  have hback : ∀ t ∈ P,
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 =
      ((physicalFootprintReference φ hφ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.2 ∧
      ((physicalFootprintReference φ hφ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 =
      ((physicalFootprintReference ψ hψ).faceAt
        (quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) t.1)).val.1 + (-K,-K,-K) := by
    intro t ht
    refine ⟨(hK t ht).1.symm, ?_⟩
    rw [(hK t ht).2]
    ext <;> simp
  intro q hq
  have hq' := sosSmallLocality_faceWindow_shift_subset
    (hφ := hψ) (hψ := hφ) P (-K) hback ⟨q, hq, rfl⟩
  refine ⟨sosLocalityFaceShift (-K,-K,-K) q, hq', ?_⟩
  ext <;> simp [sosLocalityFaceShift]

end
end TiltedIsing.Impl.Sos
end
