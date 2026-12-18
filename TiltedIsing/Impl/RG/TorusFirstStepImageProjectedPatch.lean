-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesActualSpatialWords
public import TiltedIsing.Impl.RG.TorusFirstTreesLiftComparison
public import TiltedIsing.Impl.RG.FirstTreesCanonicalFamily
import Mathlib.Tactic

/-! # The canonical planar patch as a quotient occurrence chart -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann
open scoped BigOperators Classical

private theorem projectedPatternSupport_eq (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    rgTorusPatternSupport (torusFirstTrees_projectPlanarPattern T P hi) =
      (rgPlanarPatternSupportFinset P).image (quotientHex (rgPeriodLattice T.basis)) := by
  let π := quotientHex (rgPeriodLattice T.basis)
  change ((rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T)).biUnion rgTorusEdgeOrbitSupport = _
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    rw [torusFirstTrees_projectedEdge_support T e (P.1.2.1 e (P.2.1.mem_toFinset.mp he))] at hv
    rcases Finset.mem_insert.mp hv with h | h
    · exact ⟨e.1, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, h.symm⟩
    · exact ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, (Finset.mem_singleton.mp h).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    refine ⟨rgPlanarEdgeOrbit T e, ⟨e, he, rfl⟩, ?_⟩
    rw [torusFirstTrees_projectedEdge_support T e (P.1.2.1 e (P.2.1.mem_toFinset.mp he))]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe ⊢
    exact hxe.imp (congrArg π) (congrArg π)

/-- Project the actual canonical planar patch labels into the quotient
using the embedded planar pattern. Patch membership and the original
orders of rows and columns are preserved. -/
@[expose] noncomputable def torusFirstStepCanonicalProjectedPatch (T : RGTorusShape)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex)) :
    RGTorusPatchSupport T (firstTreeCanonicalInputData L M p).1
      (firstTreeCanonicalInputData L M p).2.1 := by
  let S := (firstTreeCanonicalInputData L M p).2.2
  let π := quotientHex (rgPeriodLattice T.basis)
  have hb i : blackVertex (S.black i) ∈ rgPlanarPatternSupportFinset p.1 := by
    have he : firstTreePatchVertexEquiv (blackVertex (S.black i)) ∈ firstTreePatchSupport S := by
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [firstTreeCanonicalInputData_support] at he
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp he
    exact (firstTreePatchVertexEquiv.injective heq) ▸ hv
  have hw i : whiteVertex (S.white i) ∈ rgPlanarPatternSupportFinset p.1 := by
    have he : firstTreePatchVertexEquiv (whiteVertex (S.white i)) ∈ firstTreePatchSupport S := by
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    rw [firstTreeCanonicalInputData_support] at he
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp he
    exact (firstTreePatchVertexEquiv.injective heq) ▸ hv
  refine ⟨fun i => ⟨π (blackVertex (S.black i)), rfl⟩,
    fun i => ⟨π (whiteVertex (S.white i)), rfl⟩, ?_, ?_, S.patch⟩
  · intro i j h
    exact S.black_injective (congrArg Prod.fst (hi (hb i) (hb j) (congrArg Subtype.val h)))
  · intro i j h
    exact S.white_injective (congrArg Prod.fst (hi (hw i) (hw j) (congrArg Subtype.val h)))

/-- The actual projected canonical patch reorders the actual torus
word. No independently chosen cut-open patch is needed for this
regular input. -/
theorem torusFirstStep_projectedCanonicalPatch_perm
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex)) :
    let P := torusFirstTrees_projectPlanarPattern T p.1 hi
    let n := (firstTreeCanonicalInputData L M p).1
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let B (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.black i).val.1, (0 : Fin 2))
    let W (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.white i).val.1, (1 : Fin 2))
    (torusFirstTreesPatternWord P).Perm (List.ofFn W ++ List.ofFn B) := by
  intro P n ST B W
  let S := (firstTreeCanonicalInputData L M p).2.2
  let π := quotientHex (rgPeriodLattice T.basis)
  have hs : rgTorusPatternSupport P = (rgPlanarPatternSupportFinset p.1).image π :=
    projectedPatternSupport_eq T p.1 hi
  have hcount := congrArg Finset.card hs
  rw [rgTorusPatternSupport_card, (Finset.card_image_iff.mpr hi),
    rgPlanarPatternSupportFinset_card] at hcount
  have hn : n = P.1.card := by
    have he := firstTreeCanonicalInputData_size L M p
    change n = rgPlanarPatternSize p.1 at he
    change 2 * P.1.card = 2 * rgPlanarPatternSize p.1 at hcount
    omega
  have hmem {x : HexVertex} (hx : firstTreePatchVertexEquiv x ∈ firstTreePatchSupport S) :
      π x ∈ rgTorusPatternSupport P := by
    rw [firstTreeCanonicalInputData_support] at hx
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx
    rw [hs]
    exact Finset.mem_image.mpr ⟨v, hv, congrArg π (firstTreePatchVertexEquiv.injective he)⟩
  apply torusFirstStep_patternWord_perm_patch_of_endpoints T P ST hn
  · intro i
    have hx : (ST.black i).val ∈ rgTorusPatternSupport P :=
      hmem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
    let j := rgTorusPatternIndexEquiv P ⟨e, he⟩
    simp only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hb | hw
    · exact ⟨j, by simpa [j, rgTorusPatternBlackAt] using hb⟩
    · have h := congrArg Prod.snd hw
      have hwhite : (rgTorusPatternWhiteAt P j).val = rgTorusEdgeWhiteEndpoint e := by
        simp [j, rgTorusPatternWhiteAt]
      rw [← hwhite, (ST.black i).property, (rgTorusPatternWhiteAt P j).property] at h
      cases h
  · intro i
    have hx : (ST.white i).val ∈ rgTorusPatternSupport P :=
      hmem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
    let j := rgTorusPatternIndexEquiv P ⟨e, he⟩
    simp only [rgTorusEdgeOrbitSupport, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hb | hw
    · have h := congrArg Prod.snd hb
      rw [(ST.white i).property, e.1.property] at h
      cases h
    · exact ⟨j, by simpa [j, rgTorusPatternWhiteAt] using hw⟩

/-- The quotient selected matrix from that projection is diagonally
gauge equivalent to the actual canonical planar matrix. This keeps the
complex determinant phase available for the signed row. -/
theorem torusFirstStep_projectedCanonicalPatch_matrix_gauge
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1) :
    let n := (firstTreeCanonicalInputData L M p).1
    let S := (firstTreeCanonicalInputData L M p).2.2
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    let gB (i : Fin n) := if S.patch i = none then 1 else
      (torusFirstStepModeGauge y)⁻¹ *
        (rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.black i)))⁻¹
    let gW (j : Fin n) := if S.patch j = none then 1 else
      rgTorusLocalTwistGauge y (torusFirstStepModeCoordinates (S.white j - honeycombOffset 2))
    (∀ k : Fin (firstTreeCanonicalInputData L M p).2.1, ∃ V : Finset HexCoord,
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        ((V : Set HexCoord) ∪ (V.biUnion (fun x => Finset.univ.image
          (fun r : Fin 3 => honeycombNeighborCoord x r)) : Set HexCoord)) ∧
      ∀ i, S.patch i = some k → S.black i ∈ V ∧ S.white i ∈ V) →
    K = Matrix.diagonal gB * selectedPatchMatrix S w * Matrix.diagonal gW := by
  intro n S ST K gB gW hpatch
  ext i j
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  change (if S.patch i = none then (if i = j then 1 else 0)
    else if S.patch j = S.patch i then
      torusEntropyPatches_actualBerezinPatchKernel T w y (ST.black i) (ST.white j)
    else 0) = _
  by_cases hi' : S.patch i = none
  · by_cases he : i = j
    · subst j
      simp [gB, gW, hi', selectedPatchMatrix]
    · simp [gB, hi', selectedPatchMatrix, he]
  · by_cases hsame : S.patch j = S.patch i
    · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hi'
      have hj : S.patch j = some k := hsame.trans hk
      obtain ⟨V, hV, hmem⟩ := hpatch k
      rw [ite_eq_right hi', ite_eq_left hsame]
      have hentry := torusEntropyPatches_actualKernel_gaugeEntry T w y hy₀ hy₁ hy₂ V hV
        (S.black i) (S.white j) (hmem i hk).1 (hmem j hj).2
      change torusEntropyPatches_actualBerezinPatchKernel T w y (ST.black i) (ST.white j) = _ at hentry
      simpa [hsame, hk, hj, selectedPatchMatrix, gB, gW, rgLiquidWeights_swapAC] using hentry
    · simp [hi', hsame, selectedPatchMatrix]

/-- The actual torus cumulant of projected canonical inputs can use
the planar tuple's patch labels. These are the labels used in the
bulk BBF expression, with the actual quotient covariance and external
fields on the torus side. -/
theorem torusFirstStep_projectedCanonicalPatch_cumulant_eq_of_det
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {r d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (coef : Fin (r + 1) → ℂ)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex)) :
    let P v := torusFirstTrees_projectPlanarPattern T (p v).1 (hi v)
    let ST v := torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v)
    let K v := rgTorusPatchMatrix (ST v)
      (torusEntropyPatches_actualBerezinPatchKernel T D.cutoff.weights y)
    let C := torusFirstTreesPhysicalPatchCovariance ST D.cutoff y
    let e := torusFirstTreesPhysicalExternalVector ST D y rB rW out
    (∀ v, coef v ≠ 0 → (K v).det ≠ 0) →
    ∃ phase : Fin (r + 1) → ℂ, (∀ v, ‖phase v‖ = 1) ∧
      gaussianCovarianceJointCumulant (torusFirstTreesPhysicalSiteCovariance T D.cutoff y)
        (fun v => torusFirstTreesPhysicalSiteInput D y rB rW out (P v) (coef v)) =
      (∏ v, phase v) • gaussianCovarianceJointCumulant (torusFirstTreesSelectedCovariance K C)
        (fun v => (coef v / (K v).det) •
          firstTreePatchFullInput (torusFirstTreesTransformExternal K e) v) := by
  intro P ST K C e hdet
  obtain ⟨phase, hphase, he⟩ :=
    torusFirstStep_physicalSiteCumulant_eq_phase_smul_of_patchWord D y rB rW out P ST
      (fun v => torusFirstStep_projectedCanonicalPatch_perm T L M (p v) (hi v)) coef
  refine ⟨phase, hphase, he.trans ?_⟩
  exact congrArg ((∏ v, phase v) • ·)
    (torusFirstTrees_connectedCumulant_selectedColumns K C coef e hdet)

end TiltedIsing.Impl.RG
