-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationCanonicalSupport
import Mathlib.Tactic

/-! # Canonical anchored support for the per-monomial transformation

§5.3 [`sec:first-integration`]. All enumeration and complement pairing choices are made
on the recentered monomial, then translated back. Thus even these choices,
not just the retained grid, commute with translations of nonempty supports.
The empty monomial uses an empty support and needs no anchor.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

 theorem firstIntegrationPattern_ext (P Q : SelectedPatchPattern) (h : P.edges = Q.edges) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

 theorem firstIntegrationPattern_translate_add (P : SelectedPatchPattern) (a b : HexCoord) :
    (P.translate a).translate b = P.translate (a+b) := by
  apply firstIntegrationPattern_ext
  simp only [SelectedPatchPattern.translate,Finset.image_image]
  congr 1
  funext e
  simp [Function.comp_def,firstIntegrationEdgeTranslate,add_assoc]

 theorem firstIntegrationPattern_translate_zero (P : SelectedPatchPattern) : P.translate 0 = P := by
  apply firstIntegrationPattern_ext
  change P.edges.image (firstIntegrationEdgeTranslate 0) = P.edges
  have he : firstIntegrationEdgeTranslate 0 = id := by
    funext e
    simp [firstIntegrationEdgeTranslate]
  rw [he,Finset.image_id]

/-- The source's lexicographic support anchor. Its value on the empty
monomial is immaterial because there are no fields or grid cells. -/
@[expose] noncomputable def firstIntegrationSupportOrigin (P : SelectedPatchPattern) : HexCoord :=
  if h : (triangleSupport P.tiles).Nonempty then
    selectedPatchAnchor (triangleSupport P.tiles) h else 0

 theorem firstIntegrationSupportOrigin_translate (P : SelectedPatchPattern)
    (hP : (triangleSupport P.tiles).Nonempty) (a : HexCoord) :
    firstIntegrationSupportOrigin (P.translate a) = firstIntegrationSupportOrigin P+a := by
  have hPt : (triangleSupport (P.translate a).tiles).Nonempty := by
    rw [firstIntegrationPattern_translate_support]
    exact hP.image _
  rw [firstIntegrationSupportOrigin,firstIntegrationSupportOrigin,dif_pos hPt,dif_pos hP]
  simp_rw [firstIntegrationPattern_translate_support]
  exact selectedPatchAnchor_translate _ hP a

/-- The actual monomial translated so its prescribed anchor is zero. -/
@[expose] noncomputable def firstIntegrationRecenter (P : SelectedPatchPattern) : SelectedPatchPattern :=
  P.translate (-firstIntegrationSupportOrigin P)

 theorem firstIntegrationRecenter_translate (P : SelectedPatchPattern)
    (hP : (triangleSupport P.tiles).Nonempty) (a : HexCoord) :
    firstIntegrationRecenter (P.translate a) = firstIntegrationRecenter P := by
  simp only [firstIntegrationRecenter,firstIntegrationSupportOrigin_translate P hP a,
    firstIntegrationPattern_translate_add]
  congr 1
  abel

/-- The zero-origin assembly as a function of a balanced pattern. This
encapsulates its balance proof so equality of patterns transports the
whole assembly, including the dependent field count. -/
@[expose] noncomputable def firstIntegrationPatternGridData (L : ℕ+)
    (P : SelectedPatchPattern) (T : Dimers.PlaneHoneycombMatching) :
    Σ n t, SelectedPatchSupport n t :=
  firstIntegrationGridData L 0 P.black P.white
    ((selectedPatchPattern_black_card P).trans (selectedPatchPattern_white_card P).symm) T

/-- Fixed enumeration on the recentered shape, transported back to the
actual support. This realizes fixed tie-breaking independently for each
monomial; overlapping monomials require no compatibility condition. -/
@[expose] noncomputable def firstIntegrationCanonicalData (L : ℕ+)
    (P : SelectedPatchPattern) (T : Dimers.PlaneHoneycombMatching) :
    Σ n t, SelectedPatchSupport n t :=
  let Q := firstIntegrationRecenter P
  let D := firstIntegrationPatternGridData L Q T
  ⟨D.1,D.2.1,D.2.2.translate (firstIntegrationSupportOrigin P)⟩

/-- Translation acts on packed supports without changing their field
labels. This makes covariance of the actual enumerated construction an
equality, rather than an unspecified permutation. -/
@[expose] def firstIntegrationDataTranslate (a : HexCoord)
    (D : Σ n t, SelectedPatchSupport n t) : Σ n t, SelectedPatchSupport n t :=
  ⟨D.1,D.2.1,D.2.2.translate a⟩

 theorem firstIntegrationSupport_translate_add {n t : ℕ}
    (S : SelectedPatchSupport n t) (a b : HexCoord) :
    (S.translate a).translate b = S.translate (a+b) := by
  apply selectedPatchSupport_ext <;> funext i <;>
    simp [SelectedPatchSupport.translate,add_assoc]

/-- Full translation covariance of the chosen black/white enumerations,
patch labels and complement pairing, for every nonempty source support. -/
theorem firstIntegrationCanonicalData_translate (L : ℕ+) (P : SelectedPatchPattern)
    (hP : (triangleSupport P.tiles).Nonempty) (T : Dimers.PlaneHoneycombMatching)
    (a : HexCoord) :
    firstIntegrationCanonicalData L (P.translate a) T =
      firstIntegrationDataTranslate a (firstIntegrationCanonicalData L P T) := by
  dsimp only [firstIntegrationCanonicalData,firstIntegrationDataTranslate]
  rw [firstIntegrationRecenter_translate P hP a]
  simp only [firstIntegrationSupportOrigin_translate P hP a,
    firstIntegrationSupport_translate_add]

end TiltedIsing.Impl.RG
