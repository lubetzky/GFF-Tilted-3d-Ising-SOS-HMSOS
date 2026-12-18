-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMark
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceKernel
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkIndex

/-! # Projection of a single ultraviolet mark in a joint lattice chart -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped Classical

private theorem rgPlanarEdgeOrbit_eq_of_joint_chart
    (T : RGTorusShape) {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (a b : HexVertex × HexVertex) (ha : honeycomb.Adj a.1 a.2)
    (hb : honeycomb.Adj b.1 b.2) (haB : a.1.2 = true) (hbB : b.1.2 = true)
    (haS : a.1 ∈ S) (hbS : b.1 ∈ S)
    (h : rgPlanarEdgeOrbit T a = rgPlanarEdgeOrbit T b) : a = b := by
  have hblack := congrArg (fun e : RGTorusEdgeOrbit T => e.1.val) h
  simp only [rgPlanarEdgeOrbit, haB, hbB, ite_true] at hblack
  have hfirst := hS haS hbS hblack
  have horient := congrArg Prod.snd h
  change edgeOrientation a.1 a.2 = edgeOrientation b.1 b.2 at horient
  apply Prod.ext hfirst
  rw [← lozengeNeighbor_edgeOrientation ha, ← lozengeNeighbor_edgeOrientation hb,
    horient, hfirst]

/-- For a mark and a pattern in the same injective chart, membership of
the projected mark in the quotient pattern is exactly planar incidence.
The black-first convention is the one used by the actual RG patterns
(the proof of Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_projectedMark_mem_iff
    (T : RGTorusShape) (P : RGPlanarPattern) (e : FirstSourceEdge)
    {S : Set HexVertex} (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (hPS : (rgPlanarPatternSupportFinset P : Set HexVertex) ⊆ S)
    (heS : (torusFirstStepSourceEdge e).1 ∈ S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) ∈
        (torusFirstTrees_projectPlanarPattern T P hi).1 ↔
      e ∈ movingSourcePatternEdges P := by
  classical
  change rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) ∈
      (rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T) ↔
    e ∈ movingSourcePatternEdges P
  rw [movingSourcePatternEdges, Finset.mem_preimage]
  constructor
  · intro h
    obtain ⟨f, hf, hfE⟩ := Finset.mem_image.mp h
    have hf' := P.2.1.mem_toFinset.mp hf
    have hfS : f.1 ∈ S := hPS (by
      rw [rgPlanarPatternSupportFinset_coe]
      exact ⟨f, hf', Or.inl rfl⟩)
    have he : honeycomb.Adj (torusFirstStepSourceEdge e).1 (torusFirstStepSourceEdge e).2 :=
      (honeycomb_adj_black_iff e.1 _).2 ⟨e.2, rfl⟩
    have hf_eq := rgPlanarEdgeOrbit_eq_of_joint_chart T hS f (torusFirstStepSourceEdge e)
      (P.1.2.1 f hf') he (P.blackFirst f hf') rfl hfS heS hfE
    exact hf_eq ▸ hf
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, rfl⟩


/-- Two bare-source labels with black endpoints in the same chart project
to the same quotient edge exactly when their physical labels agree.
Thus the degree-one bare-source factor also keeps its planar index
(§5.2 [`sec:grassmann-input`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem torusFirstStep_projectedSourceOrbit_eq_iff
    (T : RGTorusShape) {S : Set HexVertex}
    (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (e f : FirstSourceEdge) (heS : (torusFirstStepSourceEdge e).1 ∈ S)
    (hfS : (torusFirstStepSourceEdge f).1 ∈ S) :
    rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) =
        rgPlanarEdgeOrbit T (torusFirstStepSourceEdge f) ↔ e = f := by
  constructor
  · intro h
    apply torusFirstStepSourceEdge_injective
    exact rgPlanarEdgeOrbit_eq_of_joint_chart T hS _ _
      ((honeycomb_adj_black_iff e.1 _).2 ⟨e.2, rfl⟩)
      ((honeycomb_adj_black_iff f.1 _).2 ⟨f.2, rfl⟩) rfl rfl heS hfS h
  · rintro rfl
    rfl

/-- The degree-one finite source factor of a projected interaction
is the planar occurrence indicator on a joint chart. This equality
only concerns source multipliers and therefore precedes the
comparison of signed Gaussian terms. -/
theorem torusFirstStep_projectedPattern_hasDerivAt_singleMark
    (T : RGTorusShape) (P : RGPlanarPattern) (e : FirstSourceEdge)
    {S : Set HexVertex} (hS : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) S)
    (hPS : (rgPlanarPatternSupportFinset P : Set HexVertex) ⊆ S)
    (heS : (torusFirstStepSourceEdge e).1 ∈ S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    HasDerivAt (fun t : ℂ =>
      rgTorusPatternSourceMultiplier (torusFirstTrees_projectPlanarPattern T P hi)
        (fun f => if f = rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e) then t else 0))
      (if e ∈ movingSourcePatternEdges P then 1 else 0) 0 := by
  classical
  let E := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e)
  let a : RGTorusEdgeOrbit T → ℂ := fun f => if f = E then 1 else 0
  let p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) :=
    .inl (torusFirstTrees_projectPlanarPattern T P hi)
  have h := torusFirstTreesInputSourceFactor_hasDerivAt_zero a p
  have harg (t : ℂ) : (fun f => t * a f) = fun f => if f = E then t else 0 := by
    funext f
    by_cases hf : f = E <;> simp [a, hf]
  simp_rw [harg] at h
  have hm : E ∈ (torusFirstTrees_projectPlanarPattern T P hi).1 ↔
      e ∈ movingSourcePatternEdges P :=
    torusFirstStep_projectedMark_mem_iff T P e hS hPS heS hi
  simpa only [a, p, torusFirstTreesInputSourceEdges, torusFirstTreesInputSourceFactor,
    Finset.sum_ite_eq', hm] using h

/-- In the direction of one quotient edge, a marked slot contributes
exactly when it contains that edge and every other slot is an ordinary
interaction (the proof of Theorem 5.15 [`thm:torus-first-step`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem torusFirstTrees_singleMark_slotFactor
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r : ℕ}
    (p : Fin r → TorusFirstTreesInput T F) (v : Fin r) (E : RGTorusEdgeOrbit T) :
    (∏ j ∈ Finset.univ.erase v, torusFirstTreesInputSourceFactor 0 (p j)) *
        (∑ f ∈ torusFirstTreesInputSourceEdges (p v), if f = E then (1 : ℂ) else 0) =
      if E ∈ torusFirstTreesInputSourceEdges (p v) ∧ ∀ j ≠ v, (p j).isLeft
      then 1 else 0 := by
  classical
  have hzero (q : TorusFirstTreesInput T F) :
      torusFirstTreesInputSourceFactor 0 q = if q.isLeft then 1 else 0 := by
    cases q <;> simp [torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, Sum.isLeft]
  rw [Finset.sum_ite_eq']
  simp_rw [hzero]
  by_cases h : ∀ j ≠ v, (p j).isLeft
  · have hp : (∏ j ∈ Finset.univ.erase v, if (p j).isLeft then (1 : ℂ) else 0) = 1 := by
      apply Finset.prod_eq_one
      intro j hj
      exact ite_eq_left (h j (Finset.mem_erase.mp hj).1)
    simp only [hp, one_mul, and_iff_left h]
  · obtain ⟨j, hj⟩ := not_forall.mp h
    obtain ⟨hj, hjp⟩ := not_imp.mp hj
    have hp : (∏ k ∈ Finset.univ.erase v, if (p k).isLeft then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩) (ite_eq_right hjp)
    rw [hp, zero_mul, ite_eq_right (fun he => h he.2)]

end TiltedIsing.Impl.RG
