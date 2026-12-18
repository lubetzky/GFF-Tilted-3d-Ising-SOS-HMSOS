-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceFamilyChartBallWeights
public import TiltedIsing.Impl.Interface.InterfacePlanarSwapDiagonalContact
public import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityAndBound
import TiltedIsing.Impl.Transfer.RootingUniqueLiftBijection
import TiltedIsing.Impl.Sos.SosDiagonalTranslationAction

/-! # A tiling patch and an anchor determine the lifted heights -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Transfer
open scoped Classical
noncomputable section

private theorem chartHeightDiff_black_adj {L L' : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (N : PeriodicHoneycombMatching L') (p : HexCoord) {b : HexVertex}
    (hab : honeycomb.Adj (blackVertex p) b)
    (ha : M.val (blackVertex p) = N.val (blackVertex p))
    (hb : M.val b = N.val b) :
    (matchingHeight N p - matchingHeight M p) = (matchingHeight N b.1 - matchingHeight M b.1) := by
  obtain ⟨i, rfl⟩ := (honeycomb_adj_black_iff p b).mp hab
  fin_cases i
  · let q := p - (0, 1)
    have hq : q + (0, 1) = p := by dsimp [q]; ext <;> simp
    have hM := matchingHeight_north M q
    have hN := matchingHeight_north N q
    rw [hq] at hM hN
    have hchoice : M.val (whiteVertex q) = N.val (whiteVertex q) := by
      simpa [q, honeycombNeighborCoord] using hb
    change matchingHeight N p - matchingHeight M p =
      matchingHeight N q - matchingHeight M q
    rw [hM, hN]
    simp only [matchingNorthStep, ← hchoice]
    ring
  · have hM := matchingHeight_east M p
    have hN := matchingHeight_east N p
    have hchoice : M.val (blackVertex p) = N.val (blackVertex p) := ha
    change matchingHeight N p - matchingHeight M p =
      matchingHeight N (p + (1, 0)) - matchingHeight M (p + (1, 0))
    rw [hM, hN]
    simp only [matchingEastStep, ← ha]
    ring
  · rfl

private theorem chartHeightDiff_adj {L L' : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (N : PeriodicHoneycombMatching L') {a b : HexVertex}
    (hab : honeycomb.Adj a b) (ha : M.val a = N.val a) (hb : M.val b = N.val b) :
    (matchingHeight N a.1 - matchingHeight M a.1) = (matchingHeight N b.1 - matchingHeight M b.1) := by
  cases a with
  | mk p color =>
    cases color with
    | true =>
      change (matchingHeight N p - matchingHeight M p) = (matchingHeight N b.1 - matchingHeight M b.1)
      exact chartHeightDiff_black_adj M N p hab ha hb
    | false =>
      obtain ⟨i, hi⟩ := (honeycomb_adj_white_iff p b).mp hab
      subst b
      have hrev : honeycomb.Adj (blackVertex (honeycombWhiteNeighborCoord p i))
          (whiteVertex p) :=
        ((honeycomb_adj_white_iff p _).mpr ⟨i, rfl⟩).symm
      have h := chartHeightDiff_black_adj M N
        (honeycombWhiteNeighborCoord p i) hrev hb ha
      exact h.symm

/-- The same orientation increments on a connected planar patch propagate
the equality of the two aligned heights from one root. -/
theorem interfaceMatchingHeight_eq_on_patch_of_root
    {L L' : AddSubgroup HexCoord}
    (M : PeriodicHoneycombMatching L) (N : PeriodicHoneycombMatching L')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected)
    (hchoice : ∀ v ∈ S, M.val v = N.val v) (root : S) (k k' : ℤ)
    (hroot : matchingHeight M root.1.1 + k = matchingHeight N root.1.1 + k') :
    ∀ v ∈ S, matchingHeight M v.1 + k = matchingHeight N v.1 + k' := by
  intro v hv
  have prop (w : HexVertex) (chain : Relation.ReflTransGen (BallAdj honeycomb S) root.1 w) :
      matchingHeight M w.1 + k = matchingHeight N w.1 + k' := by
    induction chain with
    | refl => exact hroot
    | @tail a b _ hab ih =>
      have he := chartHeightDiff_adj M N hab.2.2 (hchoice a hab.1) (hchoice b hab.2.1)
      omega
  exact prop v (rtg_of_reachable_induce honeycomb (hS root ⟨v, hv⟩))

private theorem chartVolumeFace
    {n a b : ℕ+} (M : RootingVolumeTorusTiling n a b) (p : HexCoord) :
    let m := physicalMatchingEquiv n a b M.1
    let k := diagonalTilingRootShift n a b M.1 M.2
    let f : OrientedReferenceFace := ((matchingFaceCube m p + (k, k, k),
      m.val (blackVertex p)), true)
    f ∈ orientedReferenceFaces (interfaceReferenceSurface M).1 ∧
      SosLocalPlanarHistory.faceTile f = (blackVertex p, m.mate (blackVertex p)) := by
  intro m k f
  let c := matchingFaceCube m p
  let i := m.val (blackVertex p)
  have hM : (interfaceReferenceSurface M).1 = physicalHmsosCubeTranslate (k, k, k)
      (matchingSurface m) := (diagonalTilingVolumeLift_rootingT1 n a b M.1 M.2).2
  have hc := matchingFaceCube_surface m p
  have h₁ : c + (k, k, k) - (k, k, k) = c := by abel
  have h₂ : c + (k, k, k) + TiltedIsing.unitVec i - (k, k, k) = c + TiltedIsing.unitVec i := by abel
  have hf₁ : (interfaceReferenceSurface M).1 (c + (k, k, k)) = true := by
    rw [hM]
    change matchingSurface m (c + (k, k, k) - (k, k, k)) = true
    rw [h₁]
    exact hc.1
  have hf₂ : (interfaceReferenceSurface M).1 (c + (k, k, k) + TiltedIsing.unitVec i) = false := by
    rw [hM]
    change matchingSurface m (c + (k, k, k) + TiltedIsing.unitVec i - (k, k, k)) = false
    rw [h₂]
    exact hc.2
  refine ⟨⟨?_, hf₁⟩, ?_⟩
  · change (interfaceReferenceSurface M).1 (c + (k, k, k)) ≠
      (interfaceReferenceSurface M).1 (c + (k, k, k) + TiltedIsing.unitVec i)
    rw [hf₁, hf₂]
    decide
  · change plaquetteEdge (c + (k, k, k)) i = _
    have h := plaquetteEdge_add c (k, k, k) i
    have hzero : diagProj (k, k, k) = 0 := by simp [diagProj]
    rw [hzero] at h
    have he : plaquetteEdge (c + (k, k, k)) i = plaquetteEdge c i :=
      Prod.ext (by simpa [translateHex] using h.1) (by simpa [translateHex] using h.2)
    exact he.trans (matchingFaceCube_edge m p)

private theorem chartReference_orientedFace_eq_of_black
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    {q f : OrientedReferenceFace} (hq : q ∈ orientedReferenceFaces φ.1)
    (hf : f ∈ orientedReferenceFaces φ.1)
    (he : (SosLocalPlanarHistory.faceTile q).1 = (SosLocalPlanarHistory.faceTile f).1) :
    q = f := by
  let m := planarHistory_reference φ hφ
  have htq : SosLocalPlanarHistory.faceTile q ∈ m.tiling :=
    planarHistory_faceTile_mem_tiling φ hφ q hq
  have htf : SosLocalPlanarHistory.faceTile f ∈ m.tiling :=
    planarHistory_faceTile_mem_tiling φ hφ f hf
  obtain ⟨_, _, hu⟩ := m.isPerfectMatching.2 (SosLocalPlanarHistory.faceTile q).1
  have htile := (hu _ ⟨htq, Or.inl rfl⟩).trans (hu _ ⟨htf, Or.inl he⟩).symm
  exact orientedReferenceFaces_projection_injOn φ hφ hq hf htile

/-- On the common orientation patch, translating the second volume lift
by the difference of the two anchor heights aligns all reference faces. -/
theorem interfaceReferenceFaces_agree_of_tiling_patch_after_shift
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (N : RootingVolumeTorusTiling n' a' b')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected) (root : S) (K : ℤ) :
    let m := physicalMatchingEquiv n a b M.1
    let m' := physicalMatchingEquiv n' a' b' N.1
    let k := diagonalTilingRootShift n a b M.1 M.2
    let k' := diagonalTilingRootShift n' a' b' N.1 N.2
    (∀ v ∈ S, m.val v = m'.val v) →
    matchingHeight m root.1.1 + k = matchingHeight m' root.1.1 + (k' + K) →
    ∀ q, (plaquetteEdge q.1.1 q.1.2).1 ∈ S →
      (q ∈ orientedReferenceFaces (interfaceReferenceSurface M).1 ↔
        q ∈ orientedReferenceFaces
          (sosMixedLiftTranslateReference K (interfaceReferenceSurface N)).1) := by
  intro m m' k k' hchoice hroot q hq
  let p := (plaquetteEdge q.1.1 q.1.2).1.1
  have hp : blackVertex p = (plaquetteEdge q.1.1 q.1.2).1 := by
    rcases q with ⟨⟨c, i⟩, b⟩
    fin_cases i <;> rfl
  have hpS : blackVertex p ∈ S := hp.symm ▸ hq
  have hc := hchoice (blackVertex p) hpS
  have hh := interfaceMatchingHeight_eq_on_patch_of_root m m' S hS hchoice root k (k' + K) hroot
    (blackVertex p) hpS
  let f : OrientedReferenceFace := ((matchingFaceCube m p + (k, k, k), m.val (blackVertex p)), true)
  let f' : OrientedReferenceFace := ((matchingFaceCube m' p + (k' + K, k' + K, k' + K), m'.val (blackVertex p)), true)
  have he : f = f' := by
    change (⟨(matchingFaceCube m p + (k, k, k), m.val (blackVertex p)), true⟩ :
      OrientedReferenceFace) =
      ((matchingFaceCube m' p + (k' + K, k' + K, k' + K), m'.val (blackVertex p)), true)
    apply congrArg (fun g : Bond => (g, true))
    apply Prod.ext _ hc
    unfold matchingFaceCube
    rw [← hc]
    let u : Cube := if m.val (blackVertex p) = 0 then 0
      else if m.val (blackVertex p) = 1 then TiltedIsing.unitVec 0
        else TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1
    change (matchingCube p (matchingHeight m p) + u) + (k, k, k) =
      (matchingCube p (matchingHeight m' p) + u) + (k' + K, k' + K, k' + K)
    have hh' : matchingHeight m p + k = matchingHeight m' p + (k' + K) := hh
    have ht : matchingCube p (matchingHeight m p) + (k, k, k) =
        matchingCube p (matchingHeight m' p) + (k' + K, k' + K, k' + K) := by
      ext <;> simp [matchingCube, Prod.mk_add_mk] <;> omega
    calc
      _ = (matchingCube p (matchingHeight m p) + (k, k, k)) + u := add_right_comm _ _ _
      _ = (matchingCube p (matchingHeight m' p) + (k' + K, k' + K, k' + K)) + u := congrArg (· + u) ht
      _ = _ := add_right_comm _ _ _
  obtain ⟨hf, hproj⟩ := chartVolumeFace M p
  let ψ := sosMixedLiftTranslateReference K (interfaceReferenceSurface N)
  have hψ := sosMixedLiftTranslate_monotone K (interfaceReferenceSurface N)
    (sosPhysicalImageReference_monotone N)
  obtain ⟨hg, hproj'⟩ := chartVolumeFace N p
  let g : OrientedReferenceFace := ((matchingFaceCube m' p + (k', k', k'),
    m'.val (blackVertex p)), true)
  have hg' : sosMixedTranslateOrientedFace K g = f' := by
    have ht : (k', k', k') + sosMixedLiftTranslation K = (k' + K, k' + K, k' + K) := rfl
    simp only [sosMixedTranslateOrientedFace, g, f', add_assoc, ht]
  have hf' : f' ∈ orientedReferenceFaces ψ.1 := by
    change f' ∈ orientedReferenceFaces
      (sosMixedLiftTranslateConfiguration K (interfaceReferenceSurface N).1)
    rw [← sosMixedLiftTranslate_orientedReferenceFaces]
    exact ⟨g, hg, hg'⟩
  have htile : SosLocalPlanarHistory.faceTile f' = SosLocalPlanarHistory.faceTile g := by
    rw [← hg']
    exact sosMixedLiftTranslate_plaquetteEdge K g.1.1 g.1.2
  have hproj₀ : (SosLocalPlanarHistory.faceTile q).1 = (SosLocalPlanarHistory.faceTile f).1 :=
    hp.symm.trans (congrArg Prod.fst hproj).symm
  have hproj₁ : (SosLocalPlanarHistory.faceTile q).1 = (SosLocalPlanarHistory.faceTile f').1 :=
    hp.symm.trans (congrArg Prod.fst (htile.trans hproj')).symm
  constructor
  · intro h
    have eq := chartReference_orientedFace_eq_of_black _ (sosPhysicalImageReference_monotone M) h hf hproj₀
    exact (eq.trans he).symm ▸ hf'
  · intro h
    have eq := chartReference_orientedFace_eq_of_black ψ hψ h hf' hproj₁
    exact (eq.trans he.symm).symm ▸ hf

/-- A shared connected tiling patch, anchored at one triangle, determines
the same physical faces in the two volume-selected references. -/
theorem interfaceReferenceFaces_agree_of_rooted_tiling_patch
    {n a b n' a' b' : ℕ+}
    (M : RootingVolumeTorusTiling n a b) (N : RootingVolumeTorusTiling n' a' b')
    (S : Set HexVertex) (hS : (honeycomb.induce S).Connected) (root : S) :
    let m := physicalMatchingEquiv n a b M.1
    let m' := physicalMatchingEquiv n' a' b' N.1
    let k := diagonalTilingRootShift n a b M.1 M.2
    let k' := diagonalTilingRootShift n' a' b' N.1 N.2
    (∀ v ∈ S, m.val v = m'.val v) →
    matchingHeight m root.1.1 + k = matchingHeight m' root.1.1 + k' →
    ∀ q, (plaquetteEdge q.1.1 q.1.2).1 ∈ S →
      (q ∈ orientedReferenceFaces (interfaceReferenceSurface M).1 ↔
        q ∈ orientedReferenceFaces (interfaceReferenceSurface N).1) := by
  intro m m' k k' hchoice hroot q hq
  have hzero : sosMixedLiftTranslateReference 0 (interfaceReferenceSurface N) =
      interfaceReferenceSurface N := by
    apply Subtype.ext
    funext c
    change sosMixedLiftTranslateConfiguration 0 (interfaceReferenceSurface N).1 c =
      (interfaceReferenceSurface N).1 c
    rw [sosMixedLiftTranslateConfiguration_apply]
    exact congrArg (interfaceReferenceSurface N).1 (sub_zero c)
  simpa only [hzero] using interfaceReferenceFaces_agree_of_tiling_patch_after_shift M N
    S hS root 0 hchoice (by simpa only [add_zero] using hroot) q hq

end
end TiltedIsing.Impl.Interface
