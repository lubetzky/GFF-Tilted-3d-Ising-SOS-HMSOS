-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepTwistedKernels
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkLimitMajorant
import Mathlib.Tactic

/-! # Torus contraction-edge row bound from twisted kernel envelopes

The row carrier is the actual quotient honeycomb `QuotientHexVertex Γ`. A row has precisely
the opposite color, so its weighted sum is one quotient-lattice weighted norm rather than a
two-color overcount. The source envelope is the twisted periodization bound in
`TorusFirstStepTwistedKernels.lean` (the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- The nonnegative spatial envelope for one quotient displacement. -/
@[expose] noncomputable def torusFirstTreesKernelDisplacementWeight
    (Γ : AddSubgroup (ℤ × ℤ)) (a : ℝ) (kernel : (ℤ × ℤ) ⧸ Γ → ℂ)
    (q : (ℤ × ℤ) ⧸ Γ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (Real.exp (a * Real.sqrt (infraredTorusDistance Γ q)) * ‖kernel q‖)

/-- Symmetric edge envelope on the quotient honeycomb. The covariance is always evaluated in
white-minus-black orientation, regardless of which endpoint is used as the row. -/
@[expose] noncomputable def torusFirstTreesKernelEdge
    (Γ : AddSubgroup (ℤ × ℤ)) (a : ℝ)
    (kernel : (ℤ × ℤ) ⧸ Γ → ℂ)
    (x y : QuotientHexVertex Γ) : ℝ≥0∞ :=
  if x.2 then
    if y.2 then 0 else torusFirstTreesKernelDisplacementWeight Γ a kernel (y.1 - x.1)
  else
    if y.2 then torusFirstTreesKernelDisplacementWeight Γ a kernel (x.1 - y.1) else 0

/-- A fixed row of the quotient honeycomb edge envelope is exactly the weighted torus norm.
This is the finite-group change of variables `q = white - black`. -/
theorem torusFirstTrees_kernelEdge_row_eq
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (a : ℝ) (kernel : (ℤ × ℤ) ⧸ Γ → ℂ)
    (x : QuotientHexVertex Γ) :
    (∑' y : QuotientHexVertex Γ, torusFirstTreesKernelEdge Γ a kernel x y) =
      ∑ q : (ℤ × ℤ) ⧸ Γ, torusFirstTreesKernelDisplacementWeight Γ a kernel q := by
  rcases x with ⟨p, b⟩
  rw [tsum_fintype, Fintype.sum_prod_type]
  cases b with
  | false =>
    simp [torusFirstTreesKernelEdge]
    exact Fintype.sum_equiv (Equiv.subLeft p) _ _ (fun _ => rfl)
  | true =>
    simp [torusFirstTreesKernelEdge]
    exact Fintype.sum_equiv (Equiv.subRight p) _ _ (fun _ => rfl)

/-- The actual twisted fast covariance kernel has a uniform quotient-honeycomb row bound by its
planar weighted norm. `hphase` is exactly the unitary boundary-character condition used by the
twisted-kernel envelope. -/
theorem torusFirstTrees_actualFastKernel_edge_row_bound
    (D : FirstIntegrationCutoff)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (a : ℝ) (ha : 0 ≤ a)
    (hfast : Summable (fun z : ℤ × ℤ =>
      firstIntegrationSpatialWeight a z * ‖firstIntegrationFastKernel D z‖)) :
    ∀ x : QuotientHexVertex Γ,
      (∑' y : QuotientHexVertex Γ,
        torusFirstTreesKernelEdge Γ a
          (torusFirstStepFastKernel Γ (fun γ : Γ => τ γ.val) D) x y) ≤
        ENNReal.ofReal (firstStepPlanarWeightedNorm a
          (firstIntegrationFastKernel D)) := by
  have hnorm := torusFirstStep_twistedKernel_weightedNorms Γ
    (fun γ : Γ => τ γ.val) (fun γ => hτ γ.val) a ha
    (firstIntegrationFastKernel D) hfast
  have hconvert :
      (∑ q : (ℤ × ℤ) ⧸ Γ, torusFirstTreesKernelDisplacementWeight Γ a
        (torusFirstStepFastKernel Γ (fun γ : Γ => τ γ.val) D) q) =
        ENNReal.ofReal (firstStepTorusWeightedNorm Γ a
          (torusFirstStepFastKernel Γ (fun γ : Γ => τ γ.val) D)) := by
    unfold torusFirstTreesKernelDisplacementWeight firstStepTorusWeightedNorm
    rw [← ENNReal.ofReal_sum_of_nonneg (fun q _ => by positivity)]
  intro x
  rw [torusFirstTrees_kernelEdge_row_eq, hconvert]
  have hnorm' : firstStepTorusWeightedNorm Γ a
      (torusFirstStepFastKernel Γ (fun γ : Γ => τ γ.val) D) ≤
        firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D) := by
    change firstStepTorusWeightedNorm Γ a
      (infraredTwistedPeriodization Γ (fun γ : Γ => τ γ.val)
        (firstIntegrationFastKernel D)) ≤ _
    exact hnorm
  exact ENNReal.ofReal_le_ofReal hnorm'

/-- The planar fast-kernel decay theorem supplies a positive spatial exponent and a finite
row constant. The twisted-periodization estimate then gives the same quotient-honeycomb row
bound for every finite torus and every unitary boundary character. -/
theorem torusFirstTrees_fastKernelUniformRowData
    (D : FirstIntegrationCutoff)
    (hD : D.d.val < firstIntegrationBoundaryScale D.weights) :
    ∃ a G : ℝ, 0 < a ∧ 0 < G ∧
      Summable (fun z : ℤ × ℤ =>
        firstIntegrationSpatialWeight a z * ‖firstIntegrationFastKernel D z‖) ∧
      firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D) ≤ G ∧
      ∀ (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
        (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
        (x : QuotientHexVertex Γ),
        (∑' y : QuotientHexVertex Γ,
          torusFirstTreesKernelEdge Γ a
            (torusFirstStepFastKernel Γ (fun γ : Γ => τ γ.val) D) x y) ≤
          ENNReal.ofReal G := by
  obtain ⟨a, ha, hfast⟩ :=
    firstIntegrationFastKernel_weightedSummable D hD
  let N : ℝ := firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D)
  let G : ℝ := N + 1
  have hN : 0 ≤ N := by
    dsimp [N, firstStepPlanarWeightedNorm]
    apply tsum_nonneg
    intro z
    exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hG : 0 < G := by dsimp [G]; linarith
  have hbound : firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D) ≤ G := by
    dsimp [G, N]
    linarith
  refine ⟨a, G, ha, hG, hfast, hbound, ?_⟩
  intro Γ hΓ τ hτ x
  exact (torusFirstTrees_actualFastKernel_edge_row_bound D Γ τ hτ a ha.le hfast x).trans
    (ENNReal.ofReal_le_ofReal hbound)

/-- Assemble the generic rooted-kernel criterion from the actual twisted fast-kernel envelope
and finite real thin/fat rates. The kernel envelope supplies the row sum and positive spatial
scale; the explicit small-rate inequality supplies convergence of the rooted tree recursion. -/
theorem torusFirstTrees_rootedCriterion_of_fastKernelEnvelope
    {T : RGTorusShape}
    (activity thin fat : RGTorusPattern T → ℝ≥0∞)
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (D : FirstIntegrationCutoff) (a G u δthin δfat : ℝ)
    (ha : 0 ≤ a)
    (hfast : Summable (fun z : ℤ × ℤ =>
      firstIntegrationSpatialWeight a z * ‖firstIntegrationFastKernel D z‖))
    (hG : 0 ≤ G)
    (hplanar : firstStepPlanarWeightedNorm a (firstIntegrationFastKernel D) ≤ G)
    (hu : 0 < u) (hthinNonneg : 0 ≤ δthin) (hfatNonneg : 0 ≤ δfat)
    (hsmallReal : 4 * (G * (δthin + δfat) / u) < 1)
    (hnode : TorusFirstTreesThinFatNodeBounds activity thin fat
      (ENNReal.ofReal u) (ENNReal.ofReal δthin) (ENNReal.ofReal δfat)) :
    ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (firstTreePatternSeries rgTorusPatternSupport activity
        (torusFirstTreesKernelEdge (rgPeriodLattice T.basis) a
          (torusFirstStepFastKernel (rgPeriodLattice T.basis)
            (fun γ : {γ // γ ∈ rgPeriodLattice T.basis} => τ γ.val) D)) x ≤
          (ENNReal.ofReal δthin + ENNReal.ofReal δfat) /
            (1 - 4 * (ENNReal.ofReal G *
              (ENNReal.ofReal δthin + ENNReal.ofReal δfat) / ENNReal.ofReal u)) ∧
        firstTreePatternSeries rgTorusPatternSupport activity
          (torusFirstTreesKernelEdge (rgPeriodLattice T.basis) a
            (torusFirstStepFastKernel (rgPeriodLattice T.basis)
              (fun γ : {γ // γ ∈ rgPeriodLattice T.basis} => τ γ.val) D)) x ≠ ⊤) := by
  let Gₑ : ℝ≥0∞ := ENNReal.ofReal G
  let δₑ : ℝ≥0∞ := ENNReal.ofReal δthin + ENNReal.ofReal δfat
  have hrow : ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' y : QuotientHexVertex (rgPeriodLattice T.basis),
        torusFirstTreesKernelEdge (rgPeriodLattice T.basis) a
          (torusFirstStepFastKernel (rgPeriodLattice T.basis)
            (fun γ : {γ // γ ∈ rgPeriodLattice T.basis} => τ γ.val) D) x y) ≤ Gₑ := by
    intro x
    have hkernel := torusFirstTrees_actualFastKernel_edge_row_bound D
      (rgPeriodLattice T.basis) τ hτ a ha hfast x
    dsimp [Gₑ]
    exact hkernel.trans (ENNReal.ofReal_le_ofReal hplanar)
  have hδfinite : δₑ ≠ ⊤ := by
    dsimp [δₑ]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
  have hidentity : ENNReal.ofReal (4 * (G * (δthin + δfat) / u)) =
      4 * (ENNReal.ofReal G *
        (ENNReal.ofReal δthin + ENNReal.ofReal δfat) / ENNReal.ofReal u) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
      ENNReal.ofReal_div_of_pos hu,
      ENNReal.ofReal_mul hG,
      ENNReal.ofReal_add hthinNonneg hfatNonneg]
    norm_num
  have hsmall : 4 * (Gₑ * δₑ / ENNReal.ofReal u) < 1 := by
    have hsmall' : ENNReal.ofReal (4 * (G * (δthin + δfat) / u)) < 1 := by
      simpa using
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mpr hsmallReal
    rw [← hidentity, show 1 = ENNReal.ofReal 1 by norm_num]
    simpa using hsmall'
  have hnode' : TorusFirstTreesThinFatNodeBounds activity thin fat
      (ENNReal.ofReal u) (ENNReal.ofReal δthin) (ENNReal.ofReal δfat) := hnode
  exact torusFirstTrees_uniformRootedMajorant_of_thinFatNodeBounds
    activity thin fat
    (torusFirstTreesKernelEdge (rgPeriodLattice T.basis) a
      (torusFirstStepFastKernel (rgPeriodLattice T.basis)
        (fun γ : {γ // γ ∈ rgPeriodLattice T.basis} => τ γ.val) D))
    u Gₑ (ENNReal.ofReal δthin) (ENNReal.ofReal δfat)
    hu hrow hsmall hδfinite hnode'

/-! ## Statements

### Quotient row identity

Lean statement, verbatim: `torusFirstTrees_kernelEdge_row_eq` above.

- Torus carrier: `Γ` and its finite quotient define the source quotient honeycomb.
- Spatial exponent and kernel: `a` and `kernel` define the displacement envelope.
- Root: `x` is an arbitrary black or white quotient vertex.
- Conclusion: summing the symmetric opposite-color edge envelope over all neighbors equals the
  weighted quotient-kernel norm exactly.

### Actual fast-kernel row bound

Lean statement, verbatim: `torusFirstTrees_actualFastKernel_edge_row_bound` above.

- Fast covariance: `D` is the actual first-integration cutoff and `Γ` the finite torus lattice.
- Twist: `τ` and `hτ` are the ambient boundary character and its unit-modulus condition.
- Kernel envelope: `a`, `ha`, and `hfast` are the spatial exponent and the actual planar fast
  kernel's weighted summability from `#twisted-kernels`.
- Conclusion: every quotient-honeycomb row of the actual twisted fast kernel is bounded by the
  planar weighted norm, uniformly in its root and twist.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
- Limitation: this supplies `hrow`; the separate smallness criterion still requires the
  quantitative thin/fat rooted rates, since the bare kernel envelope places no upper bound on
  node activities.

### Uniform fast-kernel row data

Lean statement, verbatim: `torusFirstTrees_fastKernelUniformRowData` above.

- Cutoff: `hD` is the proved first-integration boundary condition for the fast-kernel decay node.
- Uniform constants: the result chooses a positive spatial exponent `a` and finite row constant
  `G` from the planar weighted summability bound.
- Torus and twist: the final clause gives `hrow` for every finite quotient, every unitary phase,
  and every quotient-honeycomb root.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

/-! ### Rooted criterion assembly

Lean statement, verbatim: `torusFirstTrees_rootedCriterion_of_fastKernelEnvelope` above.

- Thin/fat activity bounds: `hnode` is the exact rooted estimate on the chosen activity with
  finite real bounds `δthin` and `δfat`.
- Kernel envelope: `hfast` and `hplanar` supply the actual twisted-kernel row bound, while
  `ha` is the positive spatial exponent used by the edge envelope.
- Smallness: `hsmallReal` is the quantitative consequence of the thin/fat rate estimates needed
  for the geometric tree recursion; it is not inferred from the kernel bound.
- Conclusion: the full support-tree series is finite and has the stated rooted bound.
- Source: the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

end TiltedIsing.Impl.RG
