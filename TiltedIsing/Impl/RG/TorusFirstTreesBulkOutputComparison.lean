-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputBall
import Mathlib.Tactic

/-! # Identifying the actual effective kernels in finite common charts -/

public section
open Classical Filter
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG
open Lozenge Grassmann Dimers

/-- The actual effective torus coefficient in any ordered quotient
listing. The field-degree factor is already in the exterior vectors. -/
@[expose] noncomputable def torusFirstTreesBulkTorusEffective
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (A : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) (source : RGTorusEdgeOrbit T → ℂ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (U : Finset (Fin (2*d))) : ℂ :=
  ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T Finset.univ),
    torusFirstTreesTorusKernelTerm A β ξ hT cut y c source out U i

/-- Unit phase removing the twist and aligning the physical color
convention in a fixed output window. -/
@[expose] noncomputable def torusFirstTreesBulkPhase {d : ℕ} (y : Fin 3 → ℂ)
    (p : Fin (2*d) → HexVertex) (U : Finset (Fin (2*d))) : ℂ :=
  (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
    (∏ j ∈ U, torusFirstTreesLocalOutputGauge y (p j))⁻¹

theorem torusFirstTrees_bulkPhase_norm {d : ℕ} (y : Fin 3 → ℂ)
    (p : Fin (2*d) → HexVertex) (U : Finset (Fin (2*d))) :
    ‖torusFirstTreesBulkPhase y p U‖ = 1 :=
  torusFirstTrees_localPhase_norm y p U

/-- A full quotient listing computes the same coefficient at the
embedded output labels as its restriction to the common ordered chart. -/
theorem torusFirstTrees_bulkTorusEffective_restrict
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} (A : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (hT : T ∈ A.tori) (cut : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (c : ℝ) (source : RGTorusEdgeOrbit T → ℂ)
    {d e : ℕ} (out : Fin (2*e) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin (2*d) ↪o Fin (2*e)) (U : Finset (Fin (2*d))) :
    torusFirstTreesBulkTorusEffective A β ξ hT cut y c source (out ∘ j) U =
      torusFirstTreesBulkTorusEffective A β ξ hT cut y c source out (U.image j) := by
  unfold torusFirstTreesBulkTorusEffective
  apply tsum_congr
  intro i
  unfold torusFirstTreesTorusKernelTerm
  rw [torusFirstTrees_actualSiteTupleCoefficient_restrict]

/-- On every physical rooted output in a fixed chart, the actual signed
torus kernel tends uniformly to the global planar coefficient. -/
theorem torusFirstTrees_bulkWindowKernel_uniform
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (cut : TorusFirstStepCutoff) (c ρ₀ : ℝ)
    {z : HexCoord} (hfixed : TorusFirstTreesBulkFixedOutputAt A β ξ cut c ρ₀ z)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ A.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    (F : Finset TorusFirstTreesPlanarSourceEdge) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρmax : ρ ≤ ρ₀)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (d : ℕ)
    (S : Finset FieldOccurrence) (hS : S ⊆ firstTreeWindowSupport sites d)
    (b : Bool) (hb : torusFirstTreesBulkOccurrence (z,b) ∈ S) :
    let H := firstTreeWindowSite sites d
    let p := torusFirstTreesBulkOutput H
    let U := firstTreeWindowLabels sites d S
    (∀ (y : TorusFirstTreesBulkParameters F ρ), Summable
      (fun i => ‖torusFirstTreesPlanarKernelTerm A β ξ cut L M F y.2.val c H U i‖)) ∧
    TendstoUniformly (fun n (y : TorusFirstTreesBulkParameters F ρ) =>
      torusFirstTreesBulkPhase y.1.val p U *
        torusFirstTreesBulkTorusEffective A β ξ (hT n) cut y.1.val c
          (torusFirstTreesProjectedSource (T n) F y.2.val)
          (quotientHex (rgPeriodLattice (T n).basis) ∘ p) U)
      (fun y => torusFirstTreesBulkPlanarEffective A β ξ cut L M F y.2.val c sites S) atTop := by
  intro H p U
  have hU : (z,b) ∈ U.image p := by
    have hh : U.image p = S.image torusFirstTreesBulkField := by
      change U.image (torusFirstTreesBulkOutput H) = _
      rw [torusFirstTrees_bulkOutput_window, ← Finset.image_image, firstTreeWindowLabels_image _ _ _ hS]
    rw [hh]
    exact Finset.mem_image.mpr ⟨_,hb,torusFirstTrees_bulkField_occurrence _⟩
  have h := (hfixed T hT hscale F ρ hρ hρmax L M d H U
    (torusFirstTrees_bulkOutput_window_inj sites d) b hU)
  refine ⟨h.1,?_⟩
  simp only [torusFirstTrees_bulkPlanarEffective_eq_window A β ξ cut L M F _ c sites d S hS,
    torusFirstTreesBulkTorusEffective, ← tsum_mul_left, torusFirstTreesBulkPhase]
  exact h.2

end TiltedIsing.Impl.RG
