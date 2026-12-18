-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageInputPhase
public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
public import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import Mathlib.Tactic

/-! # The coefficient of one projected canonical input (part of step (c))

For a regular torus input (a small pattern `P'` projected from a planar pattern
`Q` with embedded support), the torus BBF expansion carries the factor
`coef / det K` with `K` the projected torus patch matrix at twist `y`, while the
planar BBF expansion of every lift of `Q` carries `coefP / det M` with `M` the
planar selected matrix and the coefficient at unit twist. This file proves:

* `firstTreeCanonicalInputCoefficient_twist`: the canonical coefficient at twist
  `y` is the one at unit twist times the dimer twists `∏ y(r_e)`;
* `torusFirstStep_canonicalInput_coefficientPhase`: for each thin/fat label,
  `(coef_y / det K) · (slot phases) = coef_1 / det M` — the determinant gauge
  (`torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small`) and the
  dimer twists cancel against the slot phases
  (`torusFirstStep_canonicalInput_slotPhase_edgeTwist`);
* `torusFirstStepImageTorusBase_projected`: the source-free torus coefficient
  of the projected pattern is `(-1)^{|Q|}` times the sum over the two labels of
  the canonical coefficients at twist `y` (common bulk coefficients below
  `c_* n`, `torusFirstStep_canonicalInputCoefficient_labelSum`).

These are proof-structure lemmas for the proof of Lemma 5.36 [`lem:finite-size-source-kernels`], not source statements.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge

/-- The canonical coefficient at twist `y` is the one at unit twist times the
twists of the dimers. -/
theorem firstTreeCanonicalInputCoefficient_twist
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (p : FirstTreeCanonicalInput) :
    firstTreeCanonicalInputCoefficient Q w y p =
      firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p *
        ∏ e ∈ rgPlanarPatternEdges p.1, y (edgeOrientation e.1 e.2) := by
  unfold firstTreeCanonicalInputCoefficient rgPlanarBerezinEdgeCoefficient
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  simp only [mul_one]

/-- The algebra of `torusFirstStep_canonicalInput_coefficientPhase`: a diagonal
gauge of the matrix and a compensating phase of the coefficient. -/
theorem torusFirstStep_coefficientPhase_aux {n : ℕ} (K Mx : Matrix (Fin n) (Fin n) ℂ)
    (gB gW : Fin n → ℂ) (cy c1 Y C : ℂ)
    (hK : K = Matrix.diagonal gB * Mx * Matrix.diagonal gW)
    (hgB : ∀ i, gB i ≠ 0) (hgW : ∀ j, gW j ≠ 0)
    (hcy : cy = c1 * Y) (hCY : C * Y = (∏ i, gB i) * ∏ j, gW j) :
    cy / K.det * C = c1 / Mx.det := by
  have hG : (∏ i, gB i) * ∏ j, gW j ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hgB i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hgW j)
  rw [hK, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hcy]
  calc c1 * Y / ((∏ i, gB i) * Mx.det * ∏ j, gW j) * C
      = c1 * Mx.det⁻¹ * ((C * Y) * ((∏ i, gB i) * ∏ j, gW j)⁻¹) := by
        rw [div_eq_mul_inv, mul_inv, mul_inv, mul_inv]
        ring
    _ = c1 / Mx.det := by
        rw [hCY, mul_inv_cancel₀ hG, mul_one, div_eq_mul_inv]

/-- **Coefficient over determinant, torus versus planar.** For a canonical input
`p` whose planar pattern embeds in the quotient and is below `n / (18 C)`, the
canonical coefficient at twist `y` over the determinant of the projected torus
patch matrix, times the slot phases of `p` at the zero lift, is the canonical
coefficient at unit twist over the determinant of the planar selected matrix. -/
theorem torusFirstStep_canonicalInput_coefficientPhase
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) :
    let S := (firstTreeCanonicalInputData L M p).2.2
    let ST := torusFirstStepCanonicalProjectedPatch T L M p hi
    let K := rgTorusPatchMatrix ST (torusEntropyPatches_actualBerezinPatchKernel T w y)
    (firstTreeCanonicalInputCoefficient Q w y p / K.det) *
        (∏ i, torusFirstStepSlotPhase y S 0 i true * torusFirstStepSlotPhase y S 0 i false) =
      firstTreeCanonicalInputCoefficient Q w (fun _ => 1) p / (selectedPatchMatrix S w).det := by
  dsimp only
  have hK := torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small F T hT L M p hi hsmall
    w y hy0 hy1 hy2
  have hIP := torusFirstStep_canonicalInput_slotPhase_edgeTwist L M p y hy0 hy1 hy2
  dsimp only at hK hIP
  have hμ : torusFirstStepModeGauge y ≠ 0 := Complex.exp_ne_zero _
  have hloc (x : HexCoord) : rgTorusLocalTwistGauge y x ≠ 0 := by
    rw [torusFirstTrees_localGauge_eq_orientationCharacter y hy0 hy1 hy2]
    exact norm_ne_zero_iff.mp (by rw [torusFirstStepOrientationCharacter_norm]; exact one_ne_zero)
  refine torusFirstStep_coefficientPhase_aux _ _ _ _ _ _ _ _ hK ?_ ?_
    (firstTreeCanonicalInputCoefficient_twist Q w y p) hIP
  · intro i
    split_ifs
    · exact one_ne_zero
    · exact mul_ne_zero (inv_ne_zero hμ) (inv_ne_zero (hloc _))
  · intro j
    split_ifs
    · exact one_ne_zero
    · exact hloc _

/-- **The torus base of a projected pattern.** For a planar pattern `Q` with
embedded chart and support whose projection `P'` is below `c_* n`, the
source-free torus coefficient of `P'` (with its patch input sign and zero
source) is `(-1)^{|Q|}` times the sum over the thin/fat labels of the canonical
coefficients of `Q` at twist `y`. -/
theorem torusFirstStepImageTorusBase_projected
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} (hβ : β ∈ F.betaRange) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange)
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : RGPlanarPattern)
    (hchart : Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (torusFirstTreesLiftChart (rgPlanarPatternSupportFinset P) : Set HexCoord))
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex))
    (hsmall : (rgTorusPatternSize (torusFirstTrees_projectPlanarPattern T P hi) : ℝ) <
      F.cstar * (T.scale : ℝ)) :
    let p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) :=
      Sum.inl (torusFirstTrees_projectPlanarPattern T P hi)
    torusFirstStepImageTorusBase F β ξ hT w y p * torusFirstTreesInputSourceFactor 0 p =
      (-1 : ℂ) ^ rgPlanarPatternSize P *
        ∑ b : Bool, firstTreeCanonicalInputCoefficient Q w y (P, b) := by
  intro p
  rw [torusFirstStep_canonicalInputCoefficient_labelSum hβ hξ Q w y hT P hchart hi hsmall]
  unfold torusFirstStepImageTorusBase
  simp only [p, torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
    torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier, rgTorusLabelledCoefficient,
    torusFirstTreesPatchInputSign, Pi.zero_apply, Complex.exp_zero, Finset.prod_const_one,
    mul_one, torusFirstStep_projectPlanarPattern_size]
  rw [torusFirstStep_projectPlanarPattern_edges,
    Finset.prod_image (torusFirstStep_planarEdgeOrbit_injOn T P hi)]
  congr 2

/-- **The input prefactors of a regular tuple, torus versus planar.** For a
canonical tuple `p` of embedded patterns below `n / (18 C)`, the input prefactor of
the torus BBF expansion with the explicit word phases
(`torusFirstStep_projectedCanonicalPatch_coordinate_eq_bbfSum_canonicalPhase`, with
the torus coefficient `(-1)^{|Q|} coef_y` of each label), times the slot phases of
all inputs at the zero lift, is the input prefactor of the planar BBF expansion of
every lift (`torusFirstStepBulkLiftedBBFSum`). -/
theorem torusFirstStep_canonicalTuple_prefactor
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (p v).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (p v).1 : ℝ) < (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1) :
    let n v := (firstTreeCanonicalInputData L M (p v)).1
    let Sc v := (firstTreeCanonicalInputData L M (p v)).2.2
    let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p v) (hi v))
      (torusEntropyPatches_actualBerezinPatchKernel T w y)
    (∏ v, ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
          (K v).det)) *
      (∏ v, ∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
        torusFirstStepSlotPhase y (Sc v) 0 k false) =
      ∏ v, firstTreeCanonicalWordPhase L M (p v) *
        (firstTreeCanonicalInputCoefficient Q w (fun _ => 1) (p v) /
          (selectedPatchMatrix (Sc v) w).det) := by
  intro n Sc K
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have h := torusFirstStep_canonicalInput_coefficientPhase F T hT Q L M (p v) (hi v) (hsmall v)
    w y hy0 hy1 hy2
  dsimp only at h
  have hn : n v = rgPlanarPatternSize (p v).1 := firstTreeCanonicalInputData_size L M (p v)
  have hsq : (-1 : ℂ) ^ n v * (-1 : ℂ) ^ rgPlanarPatternSize (p v).1 = 1 := by
    rw [hn, ← pow_add, ← two_mul, pow_mul]
    norm_num
  rw [← h]
  calc ((-1 : ℂ) ^ n v * firstTreeCanonicalWordPhase L M (p v)) *
        (((-1 : ℂ) ^ rgPlanarPatternSize (p v).1 * firstTreeCanonicalInputCoefficient Q w y (p v)) /
          (K v).det) * (∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
            torusFirstStepSlotPhase y (Sc v) 0 k false)
      = ((-1 : ℂ) ^ n v * (-1 : ℂ) ^ rgPlanarPatternSize (p v).1) *
          (firstTreeCanonicalWordPhase L M (p v) *
            (firstTreeCanonicalInputCoefficient Q w y (p v) / (K v).det *
              ∏ k, torusFirstStepSlotPhase y (Sc v) 0 k true *
                torusFirstStepSlotPhase y (Sc v) 0 k false)) := by ring
    _ = _ := by rw [hsq, one_mul]

end TiltedIsing.Impl.RG

/-! ## Statements

Proof structure for the unit-phase bookkeeping of `lem:finite-size-source-kernels`
at the first integration (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; Theorem 5.15 [`thm:torus-first-step`]).
None is a source node; no premise of a source statement is involved.

* `firstTreeCanonicalInputCoefficient_twist` — `coef_y(p) = coef_1(p) · ∏_{e∈P} y(r_e)`
  (definition of the planar Berezin edge coefficient).
* `torusFirstStep_canonicalInput_coefficientPhase` — premises: `T` in the family,
  the support of `p.1` embeds, `|p.1| < n/(18C)` (so the neighbour chart embeds and
  `torusFirstStep_projectedCanonicalPatch_matrix_gauge_of_small` applies), unit
  twist `y`. Conclusion, for either label:
  `(coef_y / det K) · ∏_i slot(i,white) slot(i,black) = coef_1 / det M`.
  Computation: `det K = ∏gB · det M · ∏gW`, `coef_y = coef_1 · Y`, and
  `(slot phases) · Y = ∏gB · ∏gW` (`torusFirstStep_canonicalInput_slotPhase_edgeTwist`);
  the gauges are units. Valid also when `det M = 0` (both sides vanish).
* `torusFirstStepImageTorusBase_projected` — premises: embedded chart and support,
  projected size `< c_* n` (common bulk coefficients, `def:rg-admissible`).
  Conclusion: `base(P') · sourceFactor₀(P') = (-1)^{|Q|} Σ_b coef_y(Q, b)`.
* `torusFirstStep_canonicalTuple_prefactor` — premises as
  `torusFirstStep_canonicalInput_coefficientPhase`, for every input of the tuple.
  Conclusion:
  `(∏_v (-1)^{n_v} cwp_v · ((-1)^{|Q_v|} coef_y(p_v)) / det K_v) · ∏_v (slot phases of v)
     = ∏_v cwp_v · coef_1(p_v) / det M_v`,
  i.e. the torus input prefactor of the explicit-phase expansion times the slot phases
  is the planar input prefactor of `torusFirstStepBulkLiftedBBFSum` (`n_v = |Q_v|`).
-/
