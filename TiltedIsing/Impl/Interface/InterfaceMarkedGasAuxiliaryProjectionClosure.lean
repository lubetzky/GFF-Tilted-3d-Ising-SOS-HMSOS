-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryProjectionCount
public import TiltedIsing.Impl.Interface.InterfaceMarkedGasAuxiliaryPrimitiveBounds
import TiltedIsing.Impl.Interface.InterfacePerturbedCylOldFootprints

/-! # Counting added reference lozenges on the auxiliary matching cylinder -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

variable {S : InterfaceMatchingSector}

local notation "Pₛ" => auxiliaryPeriodMap S
local notation "L" => diagonalLattice S.n S.Θ₁ S.Θ₂
local notation "ref" => auxiliaryReference S

private theorem auxiliaryMate_triangleOrbit_eq {v w : HexVertex}
    (h : quotientHex L v = quotientHex L w) :
    quotientHex L (S.planeMatching.mate v) = quotientHex L (S.planeMatching.mate w) := by
  obtain ⟨hp, hc⟩ := (quotientHex_eq_iff _ _ _).mp h
  let t := v.1 - w.1
  have he : v = translateHex t w := by
    apply Prod.ext
    · change v.1 = w.1 + (v.1 - w.1)
      abel
    · exact hc
  rw [he, S.planeMatching.mate_translate t hp]
  apply (quotientHex_eq_iff _ _ _).mpr
  constructor
  · change (S.planeMatching.mate w).1 + t - (S.planeMatching.mate w).1 ∈ L
    rwa [add_sub_cancel_left]
  · rfl

private theorem auxiliaryReferenceFaceOrbit_eq_of_triangleOrbit
    {q r : OrientedReferenceFace}
    (hq : q ∈ orientedReferenceFaces ref) (hr : r ∈ orientedReferenceFaces ref)
    {v w : HexVertex} (hv : v ∈ projectedPlaquetteTriangles q.1)
    (hw : w ∈ projectedPlaquetteTriangles r.1) (he : quotientHex L v = quotientHex L w) :
    cylOrientedFace Pₛ q = cylOrientedFace Pₛ r := by
  let m := S.planeMatching
  obtain ⟨hqTrue, hqSurf⟩ := orientedReferenceFace_positive_of_monotone ref
    (auxiliaryReference_isMonotone S) q hq
  obtain ⟨hrTrue, hrSurf⟩ := orientedReferenceFace_positive_of_monotone ref
    (auxiliaryReference_isMonotone S) r hr
  obtain ⟨p, hpj, hpc⟩ := matchingSurface_face m q.1.1 q.1.2 hqSurf
  obtain ⟨u, huj, huc⟩ := matchingSurface_face m r.1.1 r.1.2 hrSurf
  have hpEdge : plaquetteEdge q.1.1 q.1.2 = (blackVertex p, m.mate (blackVertex p)) := by
    rw [hpc, ← hpj, matchingFaceCube_edge]
  have huEdge : plaquetteEdge r.1.1 r.1.2 = (blackVertex u, m.mate (blackVertex u)) := by
    rw [huc, ← huj, matchingFaceCube_edge]
  have hcolor (x : HexCoord) : (m.mate (blackVertex x)).2 = false := by
    obtain ⟨j, hj⟩ := (honeycomb_adj_black_iff x _).mp (m.adjacent (blackVertex x))
    exact congrArg Prod.snd hj.symm
  have hv' : v = blackVertex p ∨ v = m.mate (blackVertex p) := by
    simpa [projectedPlaquetteTriangles, hpEdge] using hv
  have hw' : w = blackVertex u ∨ w = m.mate (blackVertex u) := by
    simpa [projectedPlaquetteTriangles, huEdge] using hw
  have hb : quotientHex L (blackVertex p) = quotientHex L (blackVertex u) := by
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact he
    · have hc := ((quotientHex_eq_iff _ _ _).mp he).2
      change true = (m.mate (blackVertex u)).2 at hc
      rw [hcolor u] at hc
      cases hc
    · have hc := ((quotientHex_eq_iff _ _ _).mp he).2
      change (m.mate (blackVertex p)).2 = true at hc
      rw [hcolor p] at hc
      cases hc
    · have hm := auxiliaryMate_triangleOrbit_eq (S := S) he
      rwa [S.planeMatching.involutive (blackVertex p), S.planeMatching.involutive (blackVertex u)] at hm
  have hdiff : p - u ∈ L := ((quotientHex_eq_iff _ _ _).mp hb).1
  let t : L := ⟨p - u, hdiff⟩
  have hp : u + t.val = p := by
    change u + (p - u) = p
    abel
  have hc : q.1.1 = r.1.1 + Pₛ t := by
    rw [hpc, huc, ← hp, matchingFaceCube_translate]
  have hj : q.1.2 = r.1.2 := by
    rw [← hpj, ← huj, ← hp]
    exact m.choice_translate t.val t.property (blackVertex u)
  apply Prod.ext
  · apply Prod.ext
    · apply QuotientAddGroup.eq_iff_sub_mem.mpr
      change q.1.1 - r.1.1 ∈ (auxiliaryPeriodMap S).range
      rw [hc, add_sub_cancel_left]
      exact ⟨t, rfl⟩
    · exact hj
  · exact hqTrue.trans hrTrue.symm

private theorem auxiliaryClosure_added_ncard_le (Q : Set OrientedReferenceFace)
    (hQ : Q ⊆ orientedReferenceFaces ref) (A : Set HexVertex) :
    ((cylOrientedFace Pₛ '' interfaceReferenceTilingClosure ref A) \
      (cylOrientedFace Pₛ '' Q)).ncard ≤
      ((quotientHex L '' A) \ (quotientHex L '' projectedFootprintTriangleSupport Q)).ncard := by
  let W := (cylOrientedFace Pₛ '' interfaceReferenceTilingClosure ref A) \ (cylOrientedFace Pₛ '' Q)
  let V := (quotientHex L '' A) \ (quotientHex L '' projectedFootprintTriangleSupport Q)
  have hw (q : CylOrientedFace Pₛ) (hq : q ∈ W) :
      ∃ r : OrientedReferenceFace, ∃ v : HexVertex,
        r ∈ orientedReferenceFaces ref ∧ cylOrientedFace Pₛ r = q ∧
          v ∈ projectedPlaquetteTriangles r.1 ∧ quotientHex L v ∈ V := by
    obtain ⟨⟨r, ⟨hr, v, hv, hA⟩, rfl⟩, hn⟩ := hq
    refine ⟨r, v, hr, rfl, hv, ⟨⟨v, hA, rfl⟩, ?_⟩⟩
    rintro ⟨w, ⟨d, hd, hwd⟩, he⟩
    exact hn ⟨d, hd,
      auxiliaryReferenceFaceOrbit_eq_of_triangleOrbit (hQ hd) hr
        (by simpa [projectedPlaquetteTriangles] using hwd) hv he⟩
  choose r v hv using hw
  let f (q : CylOrientedFace Pₛ) := if hq : q ∈ W then quotientHex L (v q hq)
    else quotientHex L (blackVertex 0)
  apply Set.ncard_le_ncard_of_injOn f
  · intro q hq
    change q ∈ W at hq
    change f q ∈ V
    dsimp only [f]
    rw [dite_eq_left hq]
    exact (hv q hq).2.2.2
  · intro q hq d hd he
    change q ∈ W at hq
    change d ∈ W at hd
    dsimp only [f] at he
    rw [dite_eq_left hq, dite_eq_left hd] at he
    have h := auxiliaryReferenceFaceOrbit_eq_of_triangleOrbit
      (hv q hq).1 (hv d hd).1 (hv q hq).2.2.1 (hv d hd).2.2.1 he
    exact (hv q hq).2.1.symm.trans (h.trans (hv d hd).2.1)

/-- Reclosing the three isolated stages in the matching tiling adds at most
three times the actual isolated excess in reference lozenge orbits
(the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]; Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]; Step 3 of the proof of Proposition 4.15 [`st:interface-completion-geometry`]). -/
theorem auxiliaryHistory_isolatedClosureBound
    (X : AuxiliaryInterfaceHistory S)
    (hS : 0 < lozengeCount S.n S.Θ₁ S.Θ₂ S.matching 2)
    (B : AuxiliaryHistoryBaseComponent X) :
    (((auxiliaryHistoryExpandedFootprint X B : Set _) \
      (cylOrientedFace Pₛ ''
        (cylInterfaceBaseFootprintComponents X.history.lower X.history.verticalDefects B).1)).ncard : ℝ) ≤
      3 * (auxiliaryRestrictedHistory X (· = B) hS).history.excess := by
  let H := X.history.lower
  let F := X.history.verticalDefects
  let keep := fun D => D = B
  let Q := (cylInterfaceBaseFootprintComponents H F B).1
  let A := projectCubeSet {c | cylInterfaceRestrictedIntermediate H F keep c ≠ ref c}
  let D := projectCubeSet {c | cylInterfaceRestrictedOutput H F keep c ≠ ref c}
  let I := projectCubeSet {c | cylInterfaceRestrictedInterface X.history keep c ≠ ref c}
  have h := auxiliaryClosure_added_ncard_le Q (cylInterfaceBaseFootprintComponents_subset H F B)
    (projectedFootprintTriangleSupport Q ∪ A ∪ D ∪ I)
  have h' := auxiliaryHistory_isolatedProjectedUnionBound X hS B
  dsimp only at h'
  change ((((quotientHex L '' A ∪ quotientHex L '' D ∪ quotientHex L '' I) \
    (quotientHex L '' projectedFootprintTriangleSupport Q)).ncard : ℕ) : ℝ) ≤ _ at h'
  simp only [Set.image_union, Set.union_sdiff_distrib, Set.diff_self, Set.empty_union] at h
  simp only [Set.union_sdiff_distrib] at h'
  rw [auxiliaryHistoryExpandedFootprint, Set.Finite.coe_toFinset]
  change (((cylOrientedFace Pₛ '' interfaceReferenceTilingClosure ref
      (projectedFootprintTriangleSupport Q ∪ A ∪ D ∪ I)) \ (cylOrientedFace Pₛ '' Q)).ncard : ℝ) ≤ _
  exact (Nat.cast_le.mpr h).trans h'

end
end TiltedIsing.Impl.Interface
