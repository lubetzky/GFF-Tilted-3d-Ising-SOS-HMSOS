-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCodeAction
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCopyShift
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryRadiusConsistency

/-! # Translation of the normalized code of a complete physical component -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A translated complete quotient component has the translated normalized
code on any second embedded chart containing its translated planar pattern. -/
theorem sosRadiusHistoryChart_componentCode_shift
    {n a b : ℕ+} {β ρ σ : ℝ} {o p : DiagonalPoint}
    {φ : PeriodicTorusSurface n a b} (hφ : IsMonotoneSurface φ.1) (v : Cube)
    (B : SosEnlargedCoefficientScales n a b β)
    (C : SosPhysicalRadiusHistoryChart φ β ρ o)
    (D : SosPhysicalRadiusHistoryChart (sosLocalitySurfaceShift v φ) β σ p)
    (P : Finset (HexVertex × HexVertex)) (hP : P ⊆ C.tiles)
    (hP' : P.image (planarHistory_tileShift v) ⊆ D.tiles)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (x : SosPlanarContributingHistory (planarHistory_reference φ hφ) β P) :
    let hψ := sosLocalitySurfaceShift_monotone v φ hφ
    let P' := P.image (planarHistory_tileShift v)
    ∀ y, y.1 = sosLocalityHistoryShift v (C.componentEquiv hφ B P hP x).1 →
      (sosPlanarHistoryCode P' ((D.componentEquiv hψ B P' hP').symm y).1).normalize
          (planarHistory_reference (sosLocalitySurfaceShift v φ) hψ) =
        ((sosPlanarHistoryCode P x.1).normalize (planarHistory_reference φ hφ)).spatialShift v := by
  intro hψ P' y hy
  let ψ := sosLocalitySurfaceShift v φ
  let ψ₀ := planarHistory_reference φ hφ
  let ψ₁ := planarHistory_reference ψ hψ
  let e := D.componentEquiv hψ B P' hP'
  let x' : SosPlanarContributingHistory ψ₁ β P' :=
    ⟨x.1.shift v, (planarHistory_translate_summandIncluded v x.1 β P).mpr x.2⟩
  have hxy : e x' = y := Subtype.ext
    ((sosRadiusHistoryChart_componentEquiv_shift hφ v B C D P hP hP' x).trans hy.symm)
  change (sosPlanarHistoryCode P' (e.symm y).1).normalize ψ₁ = _
  rw [← hxy, Equiv.symm_apply_apply]
  have hpattern := SosPlanarHistoryCode.normalize_pattern ψ₀ (sosPlanarHistoryCode P x.1)
  rw [SosPlanarHistoryCode.spatialShift_eq v _ ψ₀
    (by rw [hpattern]; exact fun _ ht => C.inReference (hP ht)) (by rwa [hpattern]),
    sosPlanarNormalizedHistoryCode_translate]
  simp only [translatedPattern, Equiv.finsetCongr_apply, Finset.map_eq_image]
  rfl

/-- A common change of height representative does not alter the spatial
transport of a normalized code. Only the projected shift is visible. -/
theorem sosPlanarNormalizedHistoryCode_spatialShift_eq_of_diagProj
    {φ : PlanarFootprintReference} (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ φ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (h : SosFinitePlanarHistory φ) (v w : Cube) (hv : diagProj v = diagProj w) :
    ((sosPlanarHistoryCode P h).normalize φ).spatialShift v =
      ((sosPlanarHistoryCode P h).normalize φ).spatialShift w := by
  let d := (sosPlanarHistoryCode P h).normalize φ
  have hp : d.pattern = P := SosPlanarHistoryCode.normalize_pattern _ _
  rw [SosPlanarHistoryCode.spatialShift_eq v d φ (hp.symm ▸ hP) (hp.symm ▸ hconn),
    SosPlanarHistoryCode.spatialShift_eq w d φ (hp.symm ▸ hP) (hp.symm ▸ hconn)]
  unfold d
  rw [sosPlanarNormalizedHistoryCode_translate, sosPlanarNormalizedHistoryCode_translate]
  let u := -diagProj v
  let Q := translatedPattern u P
  have hQt : translatedPattern (-diagProj w) P = Q := by rw [← hv]
  have hPs : ∃ e ∈ P, True := by
    obtain ⟨⟨x, hx⟩⟩ := hconn.nonempty
    obtain ⟨e, he, _⟩ := (mem_triangleSupport_iff P x).mp hx
    exact ⟨e, he, trivial⟩
  have hQs : ∃ e ∈ Q, True := by
    exact ⟨translatedEdge u hPs.choose,
      (mem_translatedPattern u P hPs.choose).mpr hPs.choose_spec.1, trivial⟩
  obtain ⟨e, he⟩ := (edgeTranslationEquiv u).surjective hQs.choose
  change translatedEdge u e = hQs.choose at he
  have heP := (mem_translatedPattern u P e).mp (he.symm ▸ hQs.choose_spec.1)
  let t : φ.tiling := ⟨e, hP heP⟩
  have hshift (x : Cube) (hx : -diagProj x = u) :
      hQs.choose ∈ (planarHistory_referenceShift x φ).tiling := by
    rw [← he, ← hx]
    exact (latticeShiftReference_tiling x φ e).mpr t.property
  have hanchor (x : Cube) (hx : -diagProj x = u) :
      sosPlanarHistoryAnchorHeight (planarHistory_referenceShift x φ) Q =
        (φ.face t).val.1.2.2 - x.2.2 := by
    unfold sosPlanarHistoryAnchorHeight
    rw [dite_eq_left hQs, dite_eq_left (hshift x hx)]
    exact congrArg (fun c : Cube => c.2.2)
      (sosPlanarHistoryFace_shift_base φ x t ⟨hQs.choose,hshift x hx⟩
        (by rw [hx]; exact he.symm))
  rw [SosPlanarHistoryCode.normalize_eq_diagonalShift,
    SosPlanarHistoryCode.normalize_eq_diagonalShift, sosPlanarHistoryCode_shift,
    sosPlanarHistoryCode_shift,
    show ((sosPlanarHistoryCode P h).shift w).pattern = Q from hQt]
  change ((sosPlanarHistoryCode P h).shift v).diagonalShift
      (sosPlanarHistoryAnchorHeight (planarHistory_referenceShift v φ) Q) =
    ((sosPlanarHistoryCode P h).shift w).diagonalShift
      (sosPlanarHistoryAnchorHeight (planarHistory_referenceShift w φ) Q)
  rw [hanchor v rfl, hanchor w (congrArg Neg.neg hv.symm)]
  let z := (φ.face t).val.1.2.2
  have hsum : v + (z-v.2.2,z-v.2.2,z-v.2.2) = w + (z-w.2.2,z-w.2.2,z-w.2.2) := by
    have h₁ := congrArg Prod.fst hv
    have h₂ := congrArg Prod.snd hv
    simp only [diagProj] at h₁ h₂
    simp only [Prod.add_def, Prod.mk.injEq]
    omega
  dsimp only [z] at hsum
  simp only [SosPlanarHistoryCode.shift, SosPlanarHistoryCode.diagonalShift,
    hv, Finset.image_image, Function.comp_def, sub_sub, hsum]

end
end TiltedIsing.Impl.Transfer
end
