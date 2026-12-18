-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCode
import TiltedIsing.Impl.Sos.PlanarHistoryTranslationTiles

/-! # Anchoring finite histories on a marked reference tile

The planar code at a retained tile uses the zero height of that tile's
actual normal dot. This identifies the same history across auxiliary
charts with different common diagonal heights.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem zero_translatedPattern (P : Finset (HexVertex × HexVertex)) :
    translatedPattern 0 P = P := by
  change P.map (edgeTranslationEquiv 0).toEmbedding = P
  have h (e : HexVertex × HexVertex) : edgeTranslationEquiv 0 e = e := by
    rcases e with ⟨⟨a, s⟩, b, t⟩
    simp [edgeTranslationEquiv, translatedEdge, translateHex]
  ext e
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨a, ha, he⟩
    change edgeTranslationEquiv 0 a = e at he
    rw [h a] at he
    exact he ▸ ha
  · exact fun he => ⟨e, he, h e⟩

/-- Take out a common diagonal height while keeping the absolute diagonal
triangle coordinates of the enlarged pattern. -/
def SosPlanarHistoryCode.diagonalShift (k : ℤ) (d : SosPlanarHistoryCode) :
    SosPlanarHistoryCode :=
  ⟨d.pattern, d.intermediate.image (fun c => c - (k,k,k)),
    d.finalState.image (fun c => c - (k,k,k)),
    d.outer.image (fun F => F.image (fun c => c - (k,k,k))),
    d.inner.image (fun F => F.image (fun c => c - (k,k,k)))⟩

theorem sosPlanarHistoryCode_diagonalShift {φ : PlanarFootprintReference}
    (k : ℤ) (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ) :
    sosPlanarHistoryCode P (h.shift (k,k,k)) = (sosPlanarHistoryCode P h).diagonalShift k := by
  have hz : -(diagProj (k,k,k)) = 0 := by simp [diagProj, ← Prod.zero_eq_mk]
  have hshift := sosPlanarHistoryCode_shift (k,k,k) P h
  rw [hz, zero_translatedPattern] at hshift
  exact hshift.trans (by simp only [SosPlanarHistoryCode.shift, SosPlanarHistoryCode.diagonalShift,
    hz, zero_translatedPattern])

theorem SosPlanarHistoryCode.diagonalShift_add (j k : ℤ) (d : SosPlanarHistoryCode) :
    (d.diagonalShift j).diagonalShift k = d.diagonalShift (j + k) := by
  simp only [SosPlanarHistoryCode.diagonalShift, Finset.image_image, Function.comp_def, sub_sub]
  rfl

/-- The entire finite planar component with its coordinate origin in height
set by a tile in its own enlarged pattern. -/
def sosPlanarHistoryCodeAtTile {φ : PlanarFootprintReference}
    (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ) (t : φ.tiling) :
    SosPlanarHistoryCode :=
  (sosPlanarHistoryCode P h).diagonalShift (φ.face t).val.1.2.2

/-- The face of a translated matching tile is the translation of its original face. -/
theorem sosPlanarHistoryFace_shift_base (φ : PlanarFootprintReference)
    (v : Cube) (t : φ.tiling) (s : (planarHistory_referenceShift v φ).tiling)
    (hst : s.val = translatedEdge (-diagProj v) t.val) :
    ((planarHistory_referenceShift v φ).face s).val.1 =
      (φ.face t).val.1 - v := by
  let ψ := planarHistory_referenceShift v φ
  let q : OrientedReferenceFace := ((ψ.face s).val, true)
  have hq : q ∈ orientedReferenceFaces ψ.spin := planarHistory_canonicalFace_mem ψ s
  change q ∈ orientedReferenceFaces (sosLocalitySpinShift v φ.spin) at hq
  rw [planarHistory_shift_referenceFaces] at hq
  have ht : ((φ.face t).val, true) ∈ orientedReferenceFaces φ.spin :=
    planarHistory_canonicalFace_mem φ t
  have he : translatedEdge (-diagProj v)
      (SosFinitePlanarHistory.faceTile (sosLocalityFaceShift v q)) =
      translatedEdge (-diagProj v) (SosFinitePlanarHistory.faceTile ((φ.face t).val, true)) := calc
    _ = SosFinitePlanarHistory.faceTile q := (planarHistory_faceTile_shift_diagram v q).symm
    _ = s.val := ψ.face_edge s
    _ = _ := hst.trans (congrArg (translatedEdge (-diagProj v)) (φ.face_edge t).symm)
  have htiles := (edgeTranslationEquiv (-diagProj v)).injective he
  have hb := congrArg (fun q : OrientedReferenceFace => q.1.1)
    (planarHistory_faceTile_injective φ hq ht htiles)
  change (ψ.face s).val.1 + v = (φ.face t).val.1 at hb
  exact eq_sub_of_add_eq hb

/-- A diagonal lift shift leaves the projected tile fixed and translates its face. -/
theorem sosPlanarHistoryFace_diagonalShift_base (φ : PlanarFootprintReference)
    (k : ℤ) (t : φ.tiling) (s : (planarHistory_referenceShift (k,k,k) φ).tiling)
    (hst : s.val = t.val) :
    ((planarHistory_referenceShift (k,k,k) φ).face s).val.1 =
      (φ.face t).val.1 - (k,k,k) := by
  apply sosPlanarHistoryFace_shift_base φ (k,k,k) t s
  rw [hst]
  rcases t.val with ⟨⟨a, i⟩, b, j⟩
  simp [diagProj, translatedEdge, translateHex, ← Prod.zero_eq_mk]

/-- At an anchored tile, a physical shift acts by the corresponding
diagonal lattice shift. The common height translation cancels at the
anchor, which is the normalization used when taking a Palm section. -/
theorem sosPlanarHistoryCodeAtTile_shift {φ : PlanarFootprintReference}
    (v : Cube) (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ)
    (t : φ.tiling) (s : (planarHistory_referenceShift v φ).tiling)
    (hst : s.val = translatedEdge (-diagProj v) t.val) :
    sosPlanarHistoryCodeAtTile (translatedPattern (-diagProj v) P) (h.shift v) s =
      (sosPlanarHistoryCodeAtTile P h t).shift ((diagProj v).1, (diagProj v).2, 0) := by
  unfold sosPlanarHistoryCodeAtTile
  rw [sosPlanarHistoryCode_shift]
  let z := (φ.face t).val.1.2.2
  have hz : ((planarHistory_referenceShift v φ).face s).val.1.2.2 = z - v.2.2 :=
    congrArg (fun c : Cube => c.2.2) (sosPlanarHistoryFace_shift_base φ v t s hst)
  rw [hz]
  have hproj : diagProj ((diagProj v).1, (diagProj v).2, 0) = diagProj v := by
    simp [diagProj]
  have hsum : v + (z - v.2.2, z - v.2.2, z - v.2.2) =
      (z,z,z) + ((diagProj v).1, (diagProj v).2, 0) := by
    simp only [Prod.add_def, diagProj, Prod.mk.injEq]
    omega
  simp only [SosPlanarHistoryCode.shift, SosPlanarHistoryCode.diagonalShift,
    hproj, Finset.image_image, Function.comp_def, sub_sub, hsum]
  rfl

/-- The anchor removes the common diagonal shift of a marked history.
In particular, changing the auxiliary periodic lift through such a shift
cannot change the observed mark. -/
theorem sosPlanarHistoryCodeAtTile_diagonalShift {φ : PlanarFootprintReference}
    (k : ℤ) (P : Finset (HexVertex × HexVertex)) (h : SosFinitePlanarHistory φ)
    (t : φ.tiling) (s : (planarHistory_referenceShift (k,k,k) φ).tiling)
    (hst : s.val = t.val) :
    sosPlanarHistoryCodeAtTile P (h.shift (k,k,k)) s = sosPlanarHistoryCodeAtTile P h t := by
  unfold sosPlanarHistoryCodeAtTile
  rw [sosPlanarHistoryCode_diagonalShift, SosPlanarHistoryCode.diagonalShift_add]
  have h := congrArg (fun c : Cube => c.2.2) (sosPlanarHistoryFace_diagonalShift_base φ k t s hst)
  change ((planarHistory_referenceShift (k,k,k) φ).face s).val.1.2.2 =
    (φ.face t).val.1.2.2 - k at h
  rw [h]
  congr 1
  omega

/-- Normalizing at a retained tile makes the code independent of the
containing reference and of the common diagonal lift chosen for copying.
The transport is the whole-history equivalence. -/
theorem sosPlanarHistoryCodeAtTile_contributingReferenceEquiv
    (φ ψ : PlanarFootprintReference) (β : ℝ) (hR : 2 ≤ historyRadius β)
    (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected)
    (h : SosPlanarContributingHistory φ β P) (t : HexVertex × HexVertex) (ht : t ∈ P) :
    sosPlanarHistoryCodeAtTile P
      (planarHistory_contributingReferenceEquiv_of_radius φ ψ β hR P hφ hψ hconn h).val
      ⟨t, hψ ht⟩ = sosPlanarHistoryCodeAtTile P h.val ⟨t, hφ ht⟩ := by
  let qφ : φ.tiling := ⟨t, hφ ht⟩
  let qψ : ψ.tiling := ⟨t, hψ ht⟩
  let hc := planarHistory_commonLift_after_diagonalShift φ ψ P hφ hψ hconn
  let k := hc.choose
  let ψ' := planarHistory_referenceShift (k,k,k) ψ
  have hψ' : (P : Set _) ⊆ ψ'.tiling := by
    change _ ⊆ (planarHistory_referenceShift (k,k,k) ψ).tiling
    rwa [planarHistory_referenceShift_tiling_diagonal]
  let qψ' : ψ'.tiling := ⟨t, hψ' ht⟩
  let S := {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ P}
  have hS : S = {q ∈ orientedReferenceFaces ψ'.spin |
      SosFinitePlanarHistory.faceTile q ∈ P} := hc.choose_spec
  have hSP : S ⊆ orientedReferenceFaces ψ'.spin :=
    fun q hq => ((Set.ext_iff.mp hS q).mp hq).1
  let hcopy := planarHistory_contributingCommonLiftEquiv φ ψ' β hR P hφ hψ' hS h
  let e := planarHistory_shift_contributingEquiv k ψ β P
  let hψc := e.symm hcopy
  change sosPlanarHistoryCodeAtTile P hψc.val qψ = sosPlanarHistoryCodeAtTile P h.val qφ
  have hshift := sosPlanarHistoryCodeAtTile_diagonalShift k P hψc.val qψ qψ' rfl
  change sosPlanarHistoryCodeAtTile P (e hψc).val qψ' = _ at hshift
  have he : e hψc = hcopy := e.apply_symm_apply _
  rw [he] at hshift
  rw [← hshift]
  have htileφ : SosFinitePlanarHistory.faceTile ((φ.face qφ).val, true) = t := φ.face_edge qφ
  have htileψ : SosFinitePlanarHistory.faceTile ((ψ'.face qψ').val, true) = t := ψ'.face_edge qψ'
  have htφ : ((φ.face qφ).val, true) ∈ S :=
    ⟨planarHistory_canonicalFace_mem φ qφ, htileφ.symm ▸ ht⟩
  have heq : (φ.face qφ).val = (ψ'.face qψ').val :=
    congrArg (fun q : OrientedReferenceFace => q.1)
      (planarHistory_faceTile_injective ψ' (hSP htφ)
        (planarHistory_canonicalFace_mem ψ' qψ') (htileφ.trans htileψ.symm))
  have hcode : sosPlanarHistoryCode P hcopy.val = sosPlanarHistoryCode P h.val :=
    sosPlanarHistoryCode_rebase h.val ψ' S
      (h.val.assignedFootprint_subset_of_summandIncluded β hR P h.property) hSP P
  unfold sosPlanarHistoryCodeAtTile
  rw [hcode, heq]

end
end TiltedIsing.Impl.Transfer
end
