-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceRgLiftFirstAuxiliaryPlanarPatchCoefficient
public import TiltedIsing.Impl.Lozenge.GeometryLatticePattern
public import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationContourTransfer
import TiltedIsing.Impl.RG.PeriodicLocalityGamma
import TiltedIsing.Impl.RG.InterfaceRgAdmissibleSectorBlockLift
import TiltedIsing.Impl.RG.PeriodicLocalityClosure
import TiltedIsing.Impl.Interface.InterfacePlanarBallReferenceAlignment
import TiltedIsing.Impl.Sos.PlanarHistoryReference

/-! # Physical alignment of two proper references over a planar tile patch -/

@[expose] public section
namespace TiltedIsing.Impl.RG

open Set TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Ising
  TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private theorem line_spin_eq_of_face (σ τ : Cube → Bool) (hσ : Monotone3 σ) (hτ : Monotone3 τ)
    (v : HexVertex) (b : Bond) (c : Cube)
    (hb : v ∈ projectedPlaquetteTriangles b) (hc : v ∈ cubeProjectionTriangles c)
    (hσb : IsSurfacePlaquette σ b.1 b.2) (hτb : IsSurfacePlaquette τ b.1 b.2) :
    σ c = τ c := by
  obtain ⟨k, hk⟩ := (projectedPlaquette_mem_iff_lineBond v b).mp hb
  obtain ⟨j, hj⟩ := (cubeProjection_mem_iff_lineCube v c).mp hc
  have h0 : diagonalLineCube v k = b.1 := congrArg Prod.fst hk
  have h1 : diagonalLineCube v (k + 1) = b.1 + TiltedIsing.unitVec b.2 := by
    rw [← diagonalLineBond_target, hk]
  have value (f : Cube → Bool) (hf : Monotone3 f) (hfb : IsSurfacePlaquette f b.1 b.2) :
      f c = decide (j ≤ k) := by
    rw [← hj]
    have anti := diagonalLine_reference_antitone f hf v
    by_cases h : j ≤ k
    · rw [decide_eq_true h]
      have htrue : f (diagonalLineCube v k) = true := (congrArg f h0).trans hfb.1
      exact anti h htrue
    · rw [decide_eq_false (by exact h)]
      cases he : f (diagonalLineCube v j)
      · rfl
      · have bad := anti (show k + 1 ≤ j by omega) he
        change f (diagonalLineCube v (k + 1)) = true at bad
        rw [h1, hfb.2] at bad
        cases bad
  exact (value σ hσ hσb).trans (value τ hτ hτb).symm

private theorem realize_patch_faces (φ : PlanarFootprintReference)
    (T : Finset (HexVertex × HexVertex)) (hT : (T : Set _) ⊆ φ.tiling) :
    ∃ (n : ℕ+) (M : PeriodicFootprintReference n n n),
      ∃ q : ↥T → SurfacePlaquette φ.spin,
        ∀ e, surfacePlaquetteEdge φ.spin (q e) = e.val ∧
          (q e).val.1 = matchingFaceCube M.matching e.val.1.1 +
            (M.diagonalHeight 0, M.diagonalHeight 0, M.diagonalHeight 0) ∧
          ∀ v, v = e.val.1 ∨ v = e.val.2 → M.matching.val v = (q e).val.2 := by
  have tile (e : ↥T) : ∃ p : SurfacePlaquette φ.spin, surfacePlaquetteEdge φ.spin p = e.val :=
    hT e.property
  choose q Hq using tile
  let W := Finset.univ.biUnion fun e : ↥T =>
    {(q e).val.1, (q e).val.1 + TiltedIsing.unitVec (q e).val.2}
  obtain ⟨N, hn⟩ := planarHistory_reference_realization φ W
  let n : ℕ+ := ⟨N + 1, by omega⟩
  obtain ⟨M, hM⟩ := hn n (show N ≤ N + 1 by omega)
  let f (e : ↥T) : SurfacePlaquette M.spin := by
    let b := (q e).val
    have hlo : b.1 ∈ W := Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp [b]⟩
    have hhi : b.1 + TiltedIsing.unitVec b.2 ∈ W :=
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp [b]⟩
    exact ⟨b, (hM _ hlo).trans (q e).property.1, (hM _ hhi).trans (q e).property.2⟩
  have edge (e : ↥T) : surfacePlaquetteEdge M.spin (f e) = e.val := Hq e
  refine ⟨n, M, q, fun e => ⟨Hq e, ?_, ?_⟩⟩
  · let p := f e
    have hp := edge e
    have hblack := (surfacePlaquetteImage_black_white φ.spin (hT e.property)).1
    have he : e.val.1 = blackVertex e.val.1.1 := Prod.ext rfl hblack
    let r := M.faceAt e.val.1
    have hi := M.faceAt_incident e.val.1
    have matching := monotoneSurface_isPerfectMatching M.spin M.monotone M.ends
    obtain ⟨_, _, uniq⟩ := matching.2.2 e.val.1
    have pr : p = r :=
      matching.1 ((uniq _ ⟨⟨p, rfl⟩, Or.inl (congrArg Prod.fst hp).symm⟩).trans
        (uniq _ ⟨⟨r, rfl⟩, hi⟩).symm)
    change p.val.1 = _
    rw [pr]
    change (M.faceAt e.val.1).val.1 = _
    conv_lhs => rw [he]
    exact M.faceAt_black_cube_eq _
  · intro v hv
    exact M.orientation_of_face (f e) v ((edge e).symm ▸ hv)

-- Statement (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]).
-- Two proper reference surfaces extending the same connected tile
-- pattern align after one diagonal shift on every line through the patch.
theorem auxiliaryLiftFirst_planarReferences_align_on_patch
    (φ ψ : PlanarFootprintReference) (T : Finset (HexVertex × HexVertex))
    (hφ : (T : Set _) ⊆ φ.tiling) (hψ : (T : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected) :
    ∃ K : ℤ, ∀ c, MeetsW (triangleSupport T : Set HexVertex) c →
      φ.spin c = ψ.spin (c - (K, K, K)) := by
  obtain ⟨n, M, p, hp⟩ := realize_patch_faces φ T hφ
  obtain ⟨m, N, q, hq⟩ := realize_patch_faces ψ T hψ
  let V : Set HexVertex := ↑(triangleSupport T)
  obtain ⟨root⟩ := hconn.nonempty
  let h := M.diagonalHeight 0
  let k := N.diagonalHeight 0
  let K := matchingHeight M.matching root.val.1 + h - (matchingHeight N.matching root.val.1 + k)
  have orient (e : ↥T) : (p e).val.2 = (q e).val.2 := by
    have ha := plaquetteEdge_orientation (p e).val.1 (p e).val.2
    have hb := plaquetteEdge_orientation (q e).val.1 (q e).val.2
    change edgeOrientation (surfacePlaquetteEdge φ.spin (p e)).1 (surfacePlaquetteEdge φ.spin (p e)).2 = _ at ha
    change edgeOrientation (surfacePlaquetteEdge ψ.spin (q e)).1 (surfacePlaquetteEdge ψ.spin (q e)).2 = _ at hb
    rw [(hp e).1] at ha
    rw [(hq e).1] at hb
    exact ha.symm.trans hb
  have choice (v : HexVertex) (hv : v ∈ V) : M.matching.val v = N.matching.val v := by
    obtain ⟨e, he, hv⟩ := (mem_triangleSupport_iff _ _).mp hv
    let a : ↥T := ⟨e, he⟩
    exact ((hp a).2.2 v hv).trans ((orient a).trans ((hq a).2.2 v hv).symm)
  have rootEq : matchingHeight M.matching root.val.1 + h =
      matchingHeight N.matching root.val.1 + (k + K) := by dsimp [K]; abel
  have heights := interfaceMatchingHeight_eq_on_patch_of_root M.matching N.matching V hconn choice
    root h (k + K) rootEq
  refine ⟨K, fun c hc => ?_⟩
  obtain ⟨j, hj⟩ := hc
  let v := hexTri c j
  obtain ⟨e, he, hve⟩ := (mem_triangleSupport_iff _ _).mp hj
  let a : ↥T := ⟨e, he⟩
  have hv : e.1 ∈ V := (mem_triangleSupport_iff _ _).mpr ⟨e, he, Or.inl rfl⟩
  have hor := choice e.1 hv
  have hh := heights e.1 hv
  let shift : Cube := (K, K, K)
  have eq : (p a).val.1 = (q a).val.1 + shift := by
    rw [(hp a).2.1, (hq a).2.1]
    unfold matchingFaceCube
    have hb : e.1 = blackVertex e.1.1 :=
      Prod.ext rfl (surfacePlaquetteImage_black_white φ.spin (hφ he)).1
    rw [hb] at hor
    rw [hor]
    let u : Cube := if N.matching.val (blackVertex e.1.1) = 0 then 0
      else if N.matching.val (blackVertex e.1.1) = 1 then TiltedIsing.unitVec 0
        else TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1
    change matchingCube e.1.1 (matchingHeight M.matching e.1.1) + u + (h, h, h) =
      matchingCube e.1.1 (matchingHeight N.matching e.1.1) + u + (k, k, k) + shift
    have changeCube : matchingCube e.1.1 (matchingHeight M.matching e.1.1) + (h, h, h) =
        matchingCube e.1.1 (matchingHeight N.matching e.1.1) + (k, k, k) + shift := by
      ext <;> simp [matchingCube, Prod.mk_add_mk, shift] <;> omega
    rw [add_right_comm _ u, changeCube]
    abel
  let τ (x : Cube) := ψ.spin (x - shift)
  have mono : Monotone3 τ := by
    intro x i hc
    have he : x - TiltedIsing.unitVec i - shift = x - shift - TiltedIsing.unitVec i := by abel
    change ψ.spin (x - TiltedIsing.unitVec i - shift) = true
    rw [he]
    exact ψ.monotone (x - shift) i hc
  have face : IsSurfacePlaquette τ (p a).val.1 (p a).val.2 := by
    constructor
    · change ψ.spin ((p a).val.1 - shift) = true
      rw [eq, add_sub_cancel_right]
      exact (q a).property.1
    · change ψ.spin ((p a).val.1 + TiltedIsing.unitVec (p a).val.2 - shift) = false
      rw [eq, orient a]
      convert (q a).property.2 using 2
      abel
  have htri : v ∈ projectedPlaquetteTriangles (p a).val :=
    (mem_projectedPlaquetteTriangles_iff _ _).mpr (by
      change v = (surfacePlaquetteEdge φ.spin (p a)).1 ∨ v = (surfacePlaquetteEdge φ.spin (p a)).2
      rw [(hp a).1]
      exact hve)
  exact line_spin_eq_of_face φ.spin τ φ.monotone mono v (p a).val c htri (hexTri_mem_projection c j)
    (p a).property face

/-- The exact signed and absolute coefficients on any common connected
planar patch agree after aligning the second reference by its diagonal shift. -/
theorem auxiliaryLiftFirst_planarCoefficients_agree_after_alignment {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (φ ψ : PlanarFootprintReference)
    (T : Finset (HexVertex × HexVertex)) (hφ : (T : Set _) ⊆ φ.tiling)
    (hψ : (T : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport T : Set HexVertex)).Connected) :
    ∃ K : ℤ, ∀ t β L R,
      let ψ' := latticeShiftReference (-(K, K, K)) ψ
      auxiliaryLiftFirstPlanarCoefficient U φ T t β L R =
        auxiliaryLiftFirstPlanarCoefficient U ψ' T t β L R ∧
      auxiliaryLiftFirstPlanarAbsoluteSum U φ T t β L R =
        auxiliaryLiftFirstPlanarAbsoluteSum U ψ' T t β L R := by
  obtain ⟨K, hK⟩ := auxiliaryLiftFirst_planarReferences_align_on_patch φ ψ T hφ hψ hconn
  let v : Cube := -(K, K, K)
  let ψ' := latticeShiftReference v ψ
  have hψ' : (T : Set _) ⊆ ψ'.tiling := by
    intro e he
    have hz : diagProj v = 0 := by simp [v, diagProj]
    have hm := (latticeShiftReference_tiling v ψ e).mpr (hψ he)
    simpa only [hz, neg_zero, translatedEdge, translateHex, zero_add, add_zero] using hm
  have agree (c : Cube) (hc : MeetsW (triangleSupport T : Set HexVertex) c) :
      φ.spin c = ψ'.spin c := by
    change φ.spin c = ψ.spin (c + v)
    rw [show c + v = c - (K, K, K) from (sub_eq_add_neg _ _).symm]
    exact hK c hc
  exact ⟨K, fun t β L R => auxiliaryLiftFirst_planarCoefficients_eq_of_patch_agreement U T φ ψ'
    hφ hψ' agree t β L R⟩

end
end TiltedIsing.Impl.RG
