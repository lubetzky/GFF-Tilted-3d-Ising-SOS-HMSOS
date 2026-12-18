-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSampledSourcePin
public import TiltedIsing.Impl.RG.RouteBReferenceCompactMixedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SpatialWord
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkSteiner
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight

/-! # Compare the mixed sample weight with the Item 5 endpoint weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference
open scoped ENNReal

private theorem routeB_coverLength_le_steinerTreeCost {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : Finset X) (hS : S.Nonempty) (T : SimpleGraph {x // x ∈ S})
    (hT : T.IsTree) : wickSpatialLength S ≤ referenceUV_steinerTreeCost S T := by
  classical
  obtain ⟨a, ha⟩ := hS
  let root : {x // x ∈ S} := ⟨a, ha⟩
  letI : Nonempty {x // x ∈ S} := ⟨root⟩
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
    (Fintype.card_ne_zero : Fintype.card {x // x ∈ S} ≠ 0)
  let E := Fintype.equivOfCardEq (Fintype.card_fin (n+1) |>.trans hn.symm)
  let U := T.comap E
  have hU : U.IsTree := (SimpleGraph.Iso.comap E T).isTree_iff.mpr hT
  obtain ⟨e, he, hp⟩ := jetKernelOneStep_tree_order U hU.connected (0 : Fin (n+1))
  let ev := jetKernelOneStepNonrootEquiv e 0 he
  let p (i : Fin n) := e.symm (renormalizedAnchorParent U hU.connected 0 (ev i))
  let x (i : Fin (n+1)) := (E (e i)).val
  have hp' (i : Fin n) : (p i).val ≤ i.val := by
    have h := hp (ev i)
    change (p i).val < (e.symm (e i.succ)).val at h
    simpa only [Equiv.symm_apply_apply, Fin.val_succ, Nat.lt_add_one_iff] using h
  have hUnion : Finset.univ.biUnion (fun i => {x i}) = S := by
    ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact (E (e i)).property
    · intro hy
      exact ⟨e.symm (E.symm ⟨y,hy⟩), by simp [x]⟩
  have h := wickSpatialLength_le_of_parent_before (fun i => {x i}) p hp'
    (fun i => x (p i)) (fun i => x i.succ) (fun _ => Finset.mem_singleton_self _)
    (fun _ => Finset.mem_singleton_self _)
  have hZero (y : X) : wickSpatialLength {y} = 0 := by
    rw [wickSpatialLength_eq_sqrt_diam _ (by simp), Finset.coe_singleton,
      Metric.diam_singleton, Real.sqrt_zero]
  simp only [hUnion, hZero, Finset.sum_const_zero, zero_add] at h
  refine h.trans_eq ?_
  let P := ev.trans (Equiv.ofBijective _ (renormalizedAnchorParentEdge_bijective U hU 0))
  let Q := P.trans (SimpleGraph.Iso.comap E T).mapEdgeSet
  calc
    _ = ∑ i : Fin n, referenceUV_steinerEdgeCost S (Q i).val := by
      apply Finset.sum_congr rfl
      intro i _
      have hpv := e.apply_symm_apply (renormalizedAnchorParent U hU.connected 0 (ev i))
      simp only [x, p, hpv]
      exact congrArg Real.sqrt (dist_comm _ _)
    _ = ∑ j : T.edgeSet, referenceUV_steinerEdgeCost S j.val := Q.sum_comp (fun j : T.edgeSet =>
      referenceUV_steinerEdgeCost S j.val)
    _ = _ := by
      unfold referenceUV_steinerTreeCost
      exact (Finset.sum_subtype (treeEdges S T) (fun e => by
        change e ∈ (treeEdges S T : Set _) ↔ e ∈ T.edgeSet
        rw [coe_treeEdges]) (referenceUV_steinerEdgeCost S)).symm

/-- Every finite extension used in the plane weight gives an Item 5
cover of the observed positions at the same square-root metric cost. -/
theorem routeB_coverLength_le_steinerLength {X : Type*} [PseudoMetricSpace X]
    [DecidableEq X] (S : Finset X) (hS : S.Nonempty) :
    wickSpatialLength S ≤ referenceUV_steinerLength S := by
  classical
  obtain ⟨a, ha⟩ := hS
  letI : Nonempty {x // x ∈ S} := ⟨⟨a, ha⟩⟩
  obtain ⟨T, _, hT⟩ := (SimpleGraph.connected_top (V := {x // x ∈ S})).exists_isTree_le
  unfold referenceUV_steinerLength
  apply le_csInf (show (referenceUV_steinerCosts S).Nonempty from ⟨_, S, le_rfl, T, hT, rfl⟩)
  rintro _ ⟨Y, hY, U, hU, rfl⟩
  exact (wickSpatialLength_mono hY).trans
    (routeB_coverLength_le_steinerTreeCost Y ⟨a, hY ha⟩ U hU)

/-- A fixed loss in the spatial rate transfers the sampled Steiner
weight to the spanning-tree weight of the pinned source endpoint. -/
theorem routeB_jointTreeWeight_le_sampledSteiner (f m : ℕ) (hf : 2 ≤ f)
    (x : Fin f → Pt) (z : Fin m → Pt) {κ τ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (hRate : 12 * κ * Real.sqrt s ≤ 2 * τ) :
    let E := nativeUVC3LatticeSlots f m hf
    let y i := Sum.elim x z (E i) - x ⟨0, by omega⟩
    ENNReal.ofReal (Real.exp (κ * conditionalRGPositionTreeLength s (Fin.append x z))) ≤
      referencePlanar_steinerWeight τ (fun i => rgIntegerDisplacement (y i)) := by
  classical
  intro E y
  let q : Fin (f+m) → Pt := Fin.append x z
  let q' (i : Fin (f+m)) := q i - x ⟨0, by omega⟩
  let S := Finset.univ.image (fun i => rgIntegerDisplacement (y i))
  have hS : S = wickSpatialSites 1 q' := by
    ext v
    simp only [S, wickSpatialSites, Finset.mem_image, Finset.mem_univ, true_and, one_smul]
    constructor
    · rintro ⟨i, rfl⟩
      rcases hi : E i with j | j
      · exact ⟨j.castAdd m, by simp [q', q, y, hi]⟩
      · exact ⟨j.natAdd f, by simp [q', q, y, hi]⟩
    · rintro ⟨i, rfl⟩
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · exact ⟨E.symm (.inl j), by simp [q', q, y]⟩
      · exact ⟨E.symm (.inr j), by simp [q', q, y]⟩
  have hTrans : wickSpatialLength (wickSpatialSites 1 q') =
      wickSpatialLength (wickSpatialSites 1 q) := by
    simpa only [q', sub_eq_add_neg] using
      wickSpatialLength_sites_translate 1 q (-x ⟨0, by omega⟩)
  have hNonempty : S.Nonempty := Finset.univ_nonempty.image _
  have hCover : wickSpatialLength (wickSpatialSites 1 q) ≤ referenceUV_steinerLength S := by
    rw [← hTrans, ← hS]
    exact routeB_coverLength_le_steinerLength S hNonempty
  have hScale : wickSpatialLength (wickSpatialSites s q) ≤
      Real.sqrt s * wickSpatialLength (wickSpatialSites 1 q) := by
    simpa only [div_one] using wickSpatialLength_sites_scale_le hs.le one_pos q
  have hTree := item5_jointPositionTreeLength_le_cover (by omega : 0 < f + m) s hs q
  have hExp : κ * conditionalRGPositionTreeLength s q ≤ 2 * τ * referenceUV_steinerLength S := calc
    _ ≤ κ * (12 * wickSpatialLength (wickSpatialSites s q)) :=
      mul_le_mul_of_nonneg_left hTree hκ
    _ ≤ κ * (12 * (Real.sqrt s * referenceUV_steinerLength S)) := by
      gcongr
      exact hScale.trans (mul_le_mul_of_nonneg_left hCover (Real.sqrt_nonneg _))
    _ = (12 * κ * Real.sqrt s) * referenceUV_steinerLength S := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hRate (referenceUV_steinerLength_nonneg S hNonempty)
  apply ENNReal.ofReal_le_ofReal
  refine (Real.exp_le_exp.mpr hExp).trans ?_
  change Real.exp _ ≤ (1 + Metric.diam (S : Set (ℝ × ℝ)))^2 * Real.exp _
  exact le_mul_of_one_le_left (Real.exp_pos _).le
    (by nlinarith [Metric.diam_nonneg (s := (S : Set (ℝ × ℝ)))])

/-- The physical endpoint conversion leaves one factor of the sampling
degree price per field and a fixed factor for the source order. -/
theorem routeB_endpointSeedPhysicalFactor_weight (G : AdaptedInfraredCutoffData)
    (f m : ℕ) (b : ℝ) :
    let s := infraredScale G.shell 0
    let width := packet7InitialRadius G / 2
    b^f * s^(-engineeringDimension f m) * packet7C3SeedPhysicalFactor G f =
      (width^2 * s^((m : ℝ)-2)) * (b*s/width)^f := by
  intro s width
  have hs : 0 < s := div_pos G.shell.dStar.property (by positivity)
  have hPower : s ^ (-engineeringDimension f m) =
      s ^ ((m : ℝ)-2) * (Real.sqrt s)^f := by
    rw [show -engineeringDimension f m = (m : ℝ)-2 + (1/2 : ℝ)*f by
      unfold engineeringDimension; ring]
    rw [Real.rpow_add hs, Real.rpow_mul_natCast hs.le, ← Real.sqrt_eq_rpow]
  have hFactors : b * Real.sqrt s * (Real.sqrt s / width) = b * s / width := by
    rw [← mul_div_assoc, mul_assoc, Real.mul_self_sqrt hs.le]
  rw [hPower, packet7C3SeedPhysicalFactor, ← hFactors, mul_pow, mul_pow]
  simp only [mul_assoc, mul_left_comm, mul_comm] <;> rfl

end TiltedIsing.Impl.RG.Packet3
