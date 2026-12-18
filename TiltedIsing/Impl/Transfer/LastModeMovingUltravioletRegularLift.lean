-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
public import TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumProjection
import Mathlib.Tactic

/-! # The common regular cutoff for the rooted ultraviolet comparison -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Below one uniform linear threshold, the registered planar lift of a
torus input is both coefficient-matched and embedded through its
neighbour chart. The projection uses the original torus pattern and
preserves its size (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_regularLift_of_small
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (P : RGTorusPattern T)
    (hsmall : (rgTorusPatternSize P : ℝ) <
      min A.cstar ((18 * A.shapeConstant)⁻¹) * (T.scale : ℝ)) :
    ∃ (p : RGPlanarPattern)
      (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
        (rgPlanarPatternSupportFinset p : Set HexVertex)),
      torusFirstTrees_projectPlanarPattern T p hi = P ∧
      rgPlanarPatternSize p = rgTorusPatternSize P ∧
      (rgPlanarPatternSize p : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) ∧
      Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
        (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset p) : Set HexCoord) := by
  have hN : 0 ≤ (T.scale : ℝ) := by positivity
  have hc : (rgTorusPatternSize P : ℝ) < A.cstar * (T.scale : ℝ) :=
    hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hN)
  let Q : TorusFirstTreesSmallPattern A T := ⟨P, hc⟩
  let p := A.planarLift T hT Q.val Q.property
  have hpc : rgPlanarPatternSize p = rgTorusPatternSize P :=
    (A.planarLift_size T hT Q.val Q.property).symm
  have hps : (rgPlanarPatternSize p : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ) := by
    rw [hpc]
    exact hsmall.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hN)
  refine ⟨p, torusFirstTrees_canonicalLift_injective A T hT Q,
    torusFirstTrees_project_canonicalLift A T hT Q, hpc, hps, ?_⟩
  apply torusFirstStep_injOn_of_jetShellSite_lt A hT
  intro x hx y hy
  have hd := torusFirstStep_planarPattern_liftChart_diameter p x y hx hy
  have hp : 1 ≤ (rgPlanarPatternSize p : ℝ) := by
    rw [← rgPlanarPatternEdges_card p]
    obtain ⟨e, he⟩ := p.nonempty
    exact_mod_cast (Finset.card_pos.mpr ⟨e, p.2.1.mem_toFinset.mpr he⟩)
  have hA := A.shapeConstant_pos
  have h := hps
  rw [← div_eq_inv_mul, lt_div_iff₀ (by positivity : 0 < 18 * A.shapeConstant)] at h
  rw [lt_div_iff₀ (by positivity : 0 < 6 * A.shapeConstant)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hA.le, mul_le_mul_of_nonneg_right hd
    (show 0 ≤ 6 * A.shapeConstant by positivity)]

/-- A root of a projected tuple is the projection of a cell of some
actual input. This selects the same single input root for the torus
tuple and all of its embedded planar lifts (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_projectedRoot_exists
    {T : RGTorusShape} {m : ℕ} (p : Fin (m + 1) → FirstTreeCanonicalInput)
    (hi : ∀ i, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p i).1 : Set HexVertex))
    (x : HexCoord) :
    let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
    q x ∈ witnessFirstStepVacuumCells (torusFirstStepCanonicalTupleProject T ⟨m, p⟩ hi) ↔
      ∃ i, q x ∈ ((rgPlanarPatternSupportFinset (p i).1).image Prod.fst).image q := by
  intro q
  rw [witnessFirstStepVacuumCells_project]
  unfold witnessFirstStepPlanarVacuumCells
  simp only [Finset.biUnion_image, Finset.mem_biUnion, Finset.mem_univ, true_and, q]

/-- The support used by the moving BBF majorant is the physical torus
support carried into the Fourier coordinates. The support cardinality
and the rooted incidences remain the original ones (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_projectedSupport
    (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    let Γ := torusFirstStepModePeriodLattice T
    let mode (v : QuotientHexVertex (rgPeriodLattice T.basis)) : QuotientHexVertex Γ :=
      (torusFirstStepModeQuotientEquiv T (-v.1), v.2)
    ((rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv).image (quotientHex Γ) =
      (rgTorusPatternSupport (torusFirstTrees_projectPlanarPattern T P hi)).image mode := by
  intro Γ mode
  have hsupport : rgTorusPatternSupport (torusFirstTrees_projectPlanarPattern T P hi) =
      (rgPlanarPatternSupportFinset P).image (quotientHex (rgPeriodLattice T.basis)) := by
    rw [rgTorusPatternSupport, torusFirstStep_projectPlanarPattern_edges]
    simp only [rgPlanarPatternSupportFinset, rgTorusEdgeFamilySupport, Finset.biUnion_image,
      Finset.image_biUnion]
    apply Finset.biUnion_congr rfl
    intro e he
    rw [torusFirstTrees_projectedEdge_support T e (P.1.2.1 e (P.2.1.mem_toFinset.mp he))]
    simp only [Finset.image_insert, Finset.image_singleton]
  rw [hsupport, Finset.image_image, Finset.image_image]
  apply Finset.image_congr
  intro v _
  apply Prod.ext
  · change ((firstTreePatchVertexEquiv v).1 : HexCoord ⧸ Γ) =
      torusFirstStepModeQuotientEquiv T (-(v.1 : HexCoord ⧸ rgPeriodLattice T.basis))
    rw [← QuotientAddGroup.mk_neg, torusFirstStepModeQuotientEquiv_mk]
    rfl
  · rfl

end TiltedIsing.Impl.Transfer
