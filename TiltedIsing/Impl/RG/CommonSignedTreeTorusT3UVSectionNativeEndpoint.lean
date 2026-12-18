-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionFieldGeometry
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceTransport
import Mathlib.Tactic

/-! # A small native pattern with owner lift in the ball is a kept endpoint

A small native pattern `P` whose registered planar lift has internal connecting length below half
the systole, and whose support vertices have their root-centred owner lifts in `uvSectionBall`, is
the projection of a kept planar input of every window containing the ball: the registered lift is
translated by a period so that its support is the owner lift of the support of `P` (the translation
is the same for every vertex since two period elements differing by less than the systole
coincide). Hence a native history with defined length below a quarter of the systole has every
endpoint in `uvSectionEndpoints`; this is the geometric half of the native omission
(Plan B).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer Weak51 PhysicalT3Successor

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) (∅ : Finset CoefficientRgEdge)

section Endpoint

variable {Ξ : Type} [TopologicalSpace Ξ]

/-- A vertex of the registered planar lift projects into the support of the torus pattern. -/
theorem uvSection_planarVertex_project_mem {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) (P : RGTorusPattern T)
    (hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ))
    {v : HexVertex} (hv : v ∈ rgPlanarPatternSupportFinset (D.planarLift T hT P hs)) :
    quotientHex (rgPeriodLattice T.basis) v ∈ rgTorusPatternSupport P := by
  obtain ⟨f, hf, hvf⟩ := Finset.mem_biUnion.mp hv
  have hfe : rgPlanarEdgeOrbit T f ∈ P.1 :=
    (D.planarLift_projects T hT P hs _).mpr ⟨f, (D.planarLift T hT P hs).2.1.mem_toFinset.mp hf, rfl⟩
  refine Finset.mem_biUnion.mpr ⟨rgPlanarEdgeOrbit T f, hfe, ?_⟩
  rw [torusFirstTrees_projectedEdge_support T f
    ((D.planarLift T hT P hs).1.2.1 f ((D.planarLift T hT P hs).2.1.mem_toFinset.mp hf))]
  rcases Finset.mem_insert.mp hvf with rfl | hvf
  · simp
  · rw [Finset.mem_singleton.mp hvf]
    simp

/-- The period `γ` carrying the registered planar lift to the owner lift of its support is the same
for every vertex: two periods of norm difference below the systole coincide. -/
theorem uvSection_ownerShift_const {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) (root : HexCoord) (P : RGTorusPattern T)
    (hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ))
    (hlen : vacuumInputConnectingLength (.inl (D.planarLift T hT P hs)) <
      vacuumTreeSystole T / 2)
    (hball : ∀ z ∈ rgTorusPatternSupport P,
      (uvSectionOwners T root z.1, z.2) ∈ uvSectionBall T root)
    {v v' : HexVertex} (hv : v ∈ rgPlanarPatternSupportFinset (D.planarLift T hT P hs))
    (hv' : v' ∈ rgPlanarPatternSupportFinset (D.planarLift T hT P hs)) :
    uvSectionOwners T root (v'.1 : X[T]) - v'.1 = uvSectionOwners T root (v.1 : X[T]) - v.1 := by
  set o := uvSectionOwners T root with ho
  have h1 := mem_uvSectionBall.mp (hball _ (uvSection_planarVertex_project_mem hT P hs hv))
  have h2 := mem_uvSectionBall.mp (hball _ (uvSection_planarVertex_project_mem hT P hs hv'))
  simp only [quotientHex] at h1 h2
  have hproj (x : HexCoord) : (o (x : X[T]) : X[T]) = (x : X[T]) :=
    physicalT3_uvMatchedSiteLift_project T root _
  have hz : (o (v'.1 : X[T]) - v'.1) - (o (v.1 : X[T]) - v.1) ∈ rgPeriodLattice T.basis := by
    rw [← QuotientAddGroup.eq_zero_iff]
    simp only [QuotientAddGroup.mk_sub, hproj]
    abel
  have hd := vacuumInputConnectingLength_dist_le (.inl (D.planarLift T hT P hs))
    ⟨v', hv'⟩ ⟨v, hv⟩
  rw [uvSection_dist_jetShellSite_eq] at hd
  have heq : rgIntegerDisplacement ((o (v'.1 : X[T]) - v'.1) - (o (v.1 : X[T]) - v.1)) =
      (rgIntegerDisplacement (o (v'.1 : X[T]) - root) +
        -rgIntegerDisplacement (o (v.1 : X[T]) - root)) +
      -rgIntegerDisplacement (v'.1 - v.1) := by
    simp only [rgIntegerDisplacement_sub']
    abel
  have hlt : momentumNorm (rgIntegerDisplacement
      ((o (v'.1 : X[T]) - v'.1) - (o (v.1 : X[T]) - v.1))) < vacuumTreeSystole T := by
    rw [heq]
    calc _ ≤ momentumNorm (rgIntegerDisplacement (o (v'.1 : X[T]) - root) +
          -rgIntegerDisplacement (o (v.1 : X[T]) - root)) +
          momentumNorm (-rgIntegerDisplacement (v'.1 - v.1)) := uvMomentumNorm_add_le _ _
      _ ≤ (momentumNorm (rgIntegerDisplacement (o (v'.1 : X[T]) - root)) +
          momentumNorm (-rgIntegerDisplacement (o (v.1 : X[T]) - root))) +
          momentumNorm (-rgIntegerDisplacement (v'.1 - v.1)) := by
        gcongr
        exact uvMomentumNorm_add_le _ _
      _ < vacuumTreeSystole T := by
        rw [uvMomentumNorm_neg, uvMomentumNorm_neg]
        linarith
  exact sub_eq_zero.mp (uvPeriod_eq_zero_of_norm_lt T hz hlt)

/-- A small native pattern whose registered planar lift has internal length below half the systole
and whose support has its owner lifts in `uvSectionBall` is the projection of a kept planar input
supported in the ball, hence an element of `uvSectionEndpoints` of every window containing the
ball. -/
theorem uvSection_nativePattern_mem_endpoints {D : RGAdmissible Ξ} {T : RGTorusShape}
    (hT : T ∈ D.tori) (root : HexCoord) (patch : Finset HexVertex)
    (hpatch : uvSectionBall T root ⊆ patch) (P : RGTorusPattern T)
    (hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ))
    (hlen : vacuumInputConnectingLength (.inl (D.planarLift T hT P hs)) <
      vacuumTreeSystole T / 2)
    (hball : ∀ z ∈ rgTorusPatternSupport P,
      (uvSectionOwners T root z.1, z.2) ∈ uvSectionBall T root) :
    (Sum.inl P : UVNativeFieldEndpoint T) ∈ uvSectionEndpoints D T root patch := by
  set A0 := D.planarLift T hT P hs with hA0
  have hinj0 : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset A0 : Set HexVertex) :=
    torusFirstTrees_canonicalLift_injective D T hT ⟨P, hs⟩
  obtain ⟨f, hf⟩ := A0.nonempty
  have hv0 : f.1 ∈ rgPlanarPatternSupportFinset A0 := by
    rw [← Finset.mem_coe, rgPlanarPatternSupportFinset_coe]
    exact ⟨f, hf, Or.inl rfl⟩
  set γ : HexCoord := uvSectionOwners T root (f.1.1 : X[T]) - f.1.1 with hγ
  have hγL : γ ∈ rgPeriodLattice T.basis := by
    have hproj : ((uvSectionOwners T root (f.1.1 : X[T]) : HexCoord) : X[T]) =
        (f.1.1 : X[T]) := physicalT3_uvMatchedSiteLift_project T root _
    rw [← QuotientAddGroup.eq_zero_iff]
    simp only [hγ, QuotientAddGroup.mk_sub, hproj, sub_self]
  have hshift : ∀ v ∈ rgPlanarPatternSupportFinset A0,
      uvSectionOwners T root (v.1 : X[T]) = v.1 + γ := fun v hv => by
    have := uvSection_ownerShift_const hT root P hs hlen hball hv0 hv
    rw [hγ, ← this]
    abel
  set A := firstBulkTranslatePattern γ A0 with hA
  have hAin : lastModeUVTranslateInput γ (.inl A0) = .inl A := rfl
  have hinj : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (TorusFirstTreesPlanarInput.support (Sum.inl A) : Set HexVertex) := by
    have := lastModeUVTranslateInput_injOn T ⟨γ, hγL⟩ (.inl A0) hinj0
    rwa [hAin] at this
  have hsupp : rgPlanarPatternSupportFinset A =
      (rgPlanarPatternSupportFinset A0).image (translateHex γ) :=
    firstBulkPlanarSupport_translate A0 A γ (firstBulkTranslatePattern_set γ A0)
  have hsub : rgPlanarPatternSupportFinset A ⊆ uvSectionBall T root := by
    intro w hw
    rw [hsupp] at hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    have h := hball _ (uvSection_planarVertex_project_mem hT P hs hv)
    simp only [quotientHex] at h
    rw [hshift v hv] at h
    exact h
  have hsize : (rgPlanarPatternSize A : ℝ) < D.cstar * (T.scale : ℝ) := by
    have h1 : rgPlanarPatternSize A = rgPlanarPatternSize A0 := by
      rw [← rgPlanarPatternEdges_card, ← rgPlanarPatternEdges_card]
      have he : rgPlanarPatternEdges A =
          (rgPlanarPatternEdges A0).image (rgTranslatePlanarEdge γ) :=
        firstBulkTranslatePattern_edges _ _
      rw [he]
      exact Finset.card_image_of_injective _ fun a b h =>
        Prod.ext (translateHex_injective γ (congrArg Prod.fst h))
          (translateHex_injective γ (congrArg Prod.snd h))
    rw [h1, ← D.planarLift_size T hT P hs]
    exact hs
  have hk : UVSectionKeep D T root (.inl A) := ⟨A, rfl, hsub, hsize⟩
  have hproj : (Sum.inl P : UVNativeFieldEndpoint T).map id Subtype.val =
      TorusFirstTreesPlanarInput.project T (Sum.inl A) hinj := by
    have h1 := lastModeUVTranslateInput_project T ⟨γ, hγL⟩ (.inl A0) hinj0
    have h2 := torusFirstTrees_project_canonicalLift D T hT ⟨P, hs⟩
    have h3 : TorusFirstTreesPlanarInput.project T (Sum.inl A) hinj =
        TorusFirstTreesPlanarInput.project T (Sum.inl A0) hinj0 := by
      exact h1
    rw [h3]
    exact congrArg Sum.inl h2.symm
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .inl A, ?_, hk, hinj, hproj⟩
  rw [mem_vacuumPlanarWindowInputs]
  exact hsub.trans hpatch

end Endpoint

section History

variable {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {k d : ℕ}

/-- Every primitive of a history with a defined length has a registered internal length, at most
the total length minus one. -/
theorem uvSectionFieldLength_primitive_le (D : RGAdmissible Ξ) (hT : T ∈ D.tori) (root : HexCoord)
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k) {L : ℝ}
    (hL : uvSectionFieldLength D hT root σ h = some L) (i : Fin (k+1)) :
    (uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i)).isSome ∧
      (uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i)).getD 0 ≤ L - 1 := by
  unfold uvSectionFieldLength at hL
  dsimp only at hL
  split_ifs at hL with hs
  obtain rfl := Option.some.inj hL
  refine ⟨hs i, ?_⟩
  have h1 : (uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i)).getD 0 ≤
      ∑ i, (uvNativeUnaryPrimitiveLength D hT (J := J[T]) (h.val.1 i)).getD 0 :=
    Finset.single_le_sum (f := fun i => (uvNativeUnaryPrimitiveLength D hT (J := J[T])
      (h.val.1 i)).getD 0) (fun i _ => uvNativeUnaryPrimitiveLength_getD_nonneg D hT _)
      (Finset.mem_univ i)
  have h2 : 0 ≤ (uvFieldHistoryTree h).selectedLength :=
    Finset.sum_nonneg fun _ _ => momentumNorm_nonneg _
  have h3 := uvSectionRootLegDisplacement_nonneg T root σ h
  linarith

/-- A native history of total length below a quarter of the systole has every endpoint in
`uvSectionEndpoints` of every window containing `uvSectionBall`. -/
theorem uvSectionFieldLength_endpoint_mem_of_lt (D : RGAdmissible Ξ) (hT : T ∈ D.tori)
    (root : HexCoord) (patch : Finset HexVertex) (hpatch : uvSectionBall T root ⊆ patch)
    (σ : Equiv.Perm (Fin d)) (h : UVNativeFieldHistory T k)
    (e : d = physicalT3OuterEmittedDegree h.val) (hd : 0 < d) {L : ℝ}
    (hL : uvSectionFieldLength D hT root σ h = some L) (hlt : L < vacuumTreeSystole T / 4)
    (i : Fin (k+1)) : h.val.1 i ∈ uvSectionEndpoints D T root patch := by
  obtain ⟨hsome, hle⟩ := uvSectionFieldLength_primitive_le D hT root σ h hL i
  have hsys := uvVacuumTreeSystole_pos T
  rcases hi : h.val.1 i with P | e'
  · rw [hi] at hsome hle
    have hs : (rgTorusPatternSize P : ℝ) < D.cstar * (T.scale : ℝ) := by
      by_contra hn
      simp [uvNativeUnaryPrimitiveLength, hn] at hsome
    simp only [uvNativeUnaryPrimitiveLength, hs, ↓reduceDIte, Option.getD_some] at hle
    refine uvSection_nativePattern_mem_endpoints hT root patch hpatch P hs (by linarith)
      (fun z hz => ?_)
    exact uvSectionFieldLength_mem_ball_of_lt D hT root σ h e hd hL (i := i) (z := z)
      (by rw [hi]; exact hz) hlt
  · obtain ⟨e'', he''⟩ := e'
    simp at he''

end History

end TiltedIsing.Impl.RG.Packet3
