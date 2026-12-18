-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSourceIncidence
public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletRegularLift
import TiltedIsing.Impl.RG.FirstSourcesSpatialPatterns
import TiltedIsing.Impl.RG.TorusFirstStepFixedRootOutput
import TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns
import TiltedIsing.Impl.RG.TorusFirstTreesPlanarSplit
import Mathlib.Tactic

/-! # The physical support of a regular ultraviolet fibre -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Project the full support of an interaction or free input. The
black endpoint of a physical source in this support is eligible to
pin the lift (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastModeUV_projectInput_support
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesPlanarInput) (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = Sum.map id Subtype.val q) :
    p.support.image (quotientHex (rgPeriodLattice T.basis)) = torusFirstTreesInputSupport q := by
  have hs : torusFirstTreesInputSupport q =
      (torusFirstTreesInputSourceEdges q).biUnion rgTorusEdgeOrbitSupport := by
    cases q <;> simp [torusFirstTreesInputSupport, torusFirstTreesInputSourceEdges,
      rgTorusPatternSupport, rgTorusEdgeFamilySupport]
  have hp : p.support = p.edges.biUnion (fun e => {e.1, e.2}) := by
    cases p <;> simp [TorusFirstTreesPlanarInput.support, TorusFirstTreesPlanarInput.edges,
      rgPlanarPatternSupportFinset]
  rw [hs, ← lastModeUV_projectInput_sourceEdges p q hi hq, hp, Finset.image_biUnion,
    Finset.biUnion_image]
  apply Finset.biUnion_congr rfl
  intro e he
  rw [torusFirstTrees_projectedEdge_support T e (p.edges_spec he).1,
    Finset.image_insert, Finset.image_singleton]

/-- Fourier coordinates used by the moving ultraviolet tree envelope. -/
@[expose] noncomputable def lastModeUVModeSupportEquiv (T : RGTorusShape) :
    QuotientHexVertex (rgPeriodLattice T.basis) ≃
      QuotientHexVertex (torusFirstStepModePeriodLattice T) :=
  ((Equiv.neg _).trans (torusFirstStepModeQuotientEquiv T).toEquiv).prodCongr (Equiv.refl Bool)

/-- Move a selected chart's tree support to the quotient.
Both thin and fat charts use the same physical input support. -/
theorem lastModeUV_chartSupport_eq_modeSupport
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesPlanarInput) (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = Sum.map id Subtype.val q)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (b : FirstTreeCanonicalInput)
    (hb : rgPlanarPatternSupportFinset b.1 = p.support) :
    (firstTreePatchSupport (firstTreeCanonicalInputData L M b).2.2).image
        (quotientHex (torusFirstStepModePeriodLattice T)) =
      (torusFirstTreesInputSupport q).image (lastModeUVModeSupportEquiv T) := by
  rw [firstTreeCanonicalInputData_support, hb, ← lastModeUV_projectInput_support p q hi hq,
    Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro x _
  apply Prod.ext
  · change ((firstTreePatchVertexEquiv x).1 : HexCoord ⧸ torusFirstStepModePeriodLattice T) =
      torusFirstStepModeQuotientEquiv T (-(x.1 : HexCoord ⧸ rgPeriodLattice T.basis))
    rw [← QuotientAddGroup.mk_neg, torusFirstStepModeQuotientEquiv_mk]
    rfl
  · rfl

/-- A physical source endpoint in the quotient support provides the
specific cell at which the planar input is pinned. -/
theorem lastModeUV_sourceCell_mem_projectedCells
    {T : RGTorusShape} {S : Finset (RGTorusEdgeOrbit T)}
    (p : TorusFirstTreesPlanarInput) (q : TorusFirstTreesInput T S)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex))
    (hq : p.project T hi = Sum.map id Subtype.val q)
    (x : HexVertex) (hx : quotientHex (rgPeriodLattice T.basis) x ∈ torusFirstTreesInputSupport q) :
    QuotientAddGroup.mk' (rgPeriodLattice T.basis) x.1 ∈
      (p.support.image Prod.fst).image (QuotientAddGroup.mk' (rgPeriodLattice T.basis)) := by
  rw [← lastModeUV_projectInput_support p q hi hq] at hx
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨v.1, Finset.mem_image_of_mem Prod.fst hv, congrArg Prod.fst he⟩

/-- Take the registered small lift for an interaction and an original
physical representative for a free edge. The buffered chart and size
checks are available before inspecting any amplitudes or twists. -/
theorem lastModeUV_regularInput_exists_lift
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (E : Finset FirstSourceEdge)
    (a : ℝ) (ha : a ≤ min F.cstar (18 * F.shapeConstant)⁻¹)
    (q : TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hsmall : ∀ P, q = Sum.inl P → (rgTorusPatternSize P : ℝ) < a * (T.scale : ℝ)) :
    ∃ (p : TorusFirstTreesPlanarInput)
      (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex)),
      p.project T hi = Sum.map id Subtype.val q ∧
      ∀ P, p = Sum.inl P →
        (rgPlanarPatternSize P : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
        Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
          (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord) := by
  cases q with
  | inl Q =>
    have hsize := (hsmall Q rfl).trans_le (mul_le_mul_of_nonneg_right ha (by positivity))
    obtain ⟨P, hi, hP, _, hsize', hchart⟩ := lastMode_movingVacuum_regularLift_of_small F hT Q hsize
    exact ⟨.inl P, hi, congrArg Sum.inl hP, fun P' h => Sum.inl.inj h ▸ ⟨hsize', hchart⟩⟩
  | inr q =>
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp q.property
    let p : TorusFirstTreesPlanarInput := .inr (torusFirstTreesPlanarSourceEquiv.symm e)
    have hs : p.support = { (torusFirstStepSourceEdge e).1, (torusFirstStepSourceEdge e).2 } := rfl
    have hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (p.support : Set HexVertex) := by
      intro x hx y hy hxy
      rw [hs] at hx hy
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
      have hc := ((quotientHex_eq_iff _ _ _).mp hxy).2
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · rfl
      · change true = false at hc
        cases hc
      · change false = true at hc
        cases hc
      · rfl
    refine ⟨p, hi, congrArg Sum.inr he, ?_⟩
    intro P h
    change (Sum.inr (torusFirstTreesPlanarSourceEquiv.symm e) : TorusFirstTreesPlanarInput) =
      Sum.inl P at h
    cases h

end TiltedIsing.Impl.Transfer
