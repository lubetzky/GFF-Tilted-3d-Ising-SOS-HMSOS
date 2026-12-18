-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageWindowChart
public import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
public import TiltedIsing.Impl.RG.TorusFirstTreesActualSpatialWords
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFSelectedCumulant
import Mathlib.Tactic

/-! # The gauged torus row in a local window chart

The gauged torus row of `TorusFirstStepCommonBBFImageIdentification` is an
ordered coefficient in the site basis of the whole torus. A local window
chart, as in the fixed-piece comparison `torusFirstTrees_actualCommonPiece_uniform`,
labels the outputs by a finite window. This file proves that the two ordered
coefficients agree: the site-basis ordered coefficient of every actual
tuple is the ordered window coordinate of the same tuple with the window
chart. Together with the vertex phases this expresses the gauged torus row
as a series of window coordinates.
-/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- The colour-linear generator map with Kronecker coefficients is the identity. -/
theorem firstStepGaussianLinearGeneratorMap_kronecker (n : ℕ) :
    firstStepGaussianLinearGeneratorMap (n := n) (m := n)
      (fun i k => if i = k then 1 else 0) (fun i k => if i = k then 1 else 0) =
      LinearMap.id := by
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro j
  unfold firstStepGaussianLinearGeneratorMap
  rw [Module.Basis.constr_basis]
  simp only [LinearMap.id_apply, Pi.basisFun_apply]
  split_ifs with h
  · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    unfold blackVector
    congr 1
  · simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    unfold whiteVector
    congr 1
    apply Fin.ext
    simp only
    omega

/-- The actual Gaussian cumulant commutes with every linear map of the
external generators alone. -/
theorem gaussianCovarianceJointCumulant_externalMap {n d e : ℕ} {I : Type*} [Fintype I]
    [LinearOrder I] (C : Matrix (Fin n) (Fin n) ℂ)
    (t : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e) (X : I → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (LinearMap.id.prodMap t) (X i)) =
      ExteriorAlgebra.map t (gaussianCovarianceJointCumulant C X) := by
  have h := gaussianCovarianceJointCumulant_colourLinear_naturality C
    (fun i k => if i = k then 1 else 0) (fun i k => if i = k then 1 else 0) t X
  rw [firstStepGaussianLinearGeneratorMap_kronecker] at h
  rw [h]
  congr 2
  ext i j
  simp [ite_mul, mul_ite, Finset.sum_ite_eq]

/-- A physical site vector in a composed output chart is the external
pullback of the site vector in the original chart. -/
theorem torusFirstTreesPhysicalSiteVector_comp (T : RGTorusShape) (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) {N d : ℕ}
    (out : Fin (2 * N) → QuotientHexVertex (rgPeriodLattice T.basis))
    (ι : Fin (2 * d) → Fin (2 * N))
    (p : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) × Fin 2) :
    torusFirstTreesPhysicalSiteVector T D y rB rW (out ∘ ι) p =
      (LinearMap.id.prodMap (torusFirstStepGeneratorPullback ι))
        (torusFirstTreesPhysicalSiteVector T D y rB rW out p) := by
  unfold torusFirstTreesPhysicalSiteVector
  split_ifs <;> rfl

/-- A physical site input in a composed output chart is the external
pullback of the input in the original chart. -/
theorem torusFirstTreesPhysicalSiteInput_comp {T : RGTorusShape} (D : TorusFirstStepCutoff)
    (y : Fin 3 → ℂ) (rB rW : ℝ) {N d : ℕ}
    (out : Fin (2 * N) → QuotientHexVertex (rgPeriodLattice T.basis))
    (ι : Fin (2 * d) → Fin (2 * N)) (P : RGTorusPattern T) (coef : ℂ) :
    torusFirstTreesPhysicalSiteInput D y rB rW (out ∘ ι) P coef =
      ExteriorAlgebra.map (LinearMap.id.prodMap (torusFirstStepGeneratorPullback ι))
        (torusFirstTreesPhysicalSiteInput D y rB rW out P coef) := by
  unfold torusFirstTreesPhysicalSiteInput
  rw [map_smul, map_list_prod, List.map_map]
  congr 2
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply, ExteriorAlgebra.map_apply_ι,
    torusFirstTreesPhysicalSiteVector_comp]

/-- The ordered coefficient of an actual torus tuple is the same in the site
chart and in any injective window chart of its outputs. -/
theorem torusFirstTreesActualSiteTupleCoefficient_window
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)} {r N d k : ℕ}
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    (out : Fin (2 * N) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin r → TorusFirstTreesInput T F) (base : TorusFirstTreesInput T F → ℂ)
    (A : RGTorusEdgeOrbit T → ℂ)
    (ι : Fin (2 * d) → Fin (2 * N)) (hι : Function.Injective ι)
    (w : Fin k → Fin (2 * d)) (hw : Function.Injective w) :
    (monomialBasis d).coord (Finset.univ.image w)
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (w i) 1)) *
      torusFirstTreesActualSiteTupleCoefficient D y c (out ∘ ι) p base A
        (Finset.univ.image w) =
    (monomialBasis N).coord (Finset.univ.image (ι ∘ w))
        (ExteriorAlgebra.ιMulti ℂ k (fun i => Pi.single (ι (w i)) 1)) *
      torusFirstTreesActualSiteTupleCoefficient D y c out p base A
        (Finset.univ.image (ι ∘ w)) := by
  unfold torusFirstTreesActualSiteTupleCoefficient
  simp_rw [torusFirstTreesPhysicalSiteInput_comp D y _ _ out ι]
  rw [gaussianCovarianceJointCumulant_externalMap]
  exact torusFirstStep_pullback_orderedCoord ι hι w hw _

/-- The product of vertex phases of the standard lift is the colour signs,
the root-gauge correction and the raw twist gauge. -/
theorem torusFirstStepImage_vertexPhase_prod_eq (T : RGTorusShape) (y : Fin 3 → ℂ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) :
    (∏ i, torusFirstStepImageVertexPhase y
        (torusFirstStepImageLift (rgPeriodLattice T.basis) n q i, q.1 i)) =
      ((∏ i, torusFirstStepImageColourSign (q.1 i)) *
        (torusFirstStepLocalGauge y (0, q.1 0) *
          (torusFirstStepLocalGauge y
            (infraredTorusImageEquiv (rgPeriodLattice T.basis) (0, 0), q.1 0))⁻¹)) *
      ∏ i, torusFirstStepLocalGauge y (infraredTorusImageEquiv (rgPeriodLattice T.basis)
        ((Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2) i, 0), q.1 i) := by
  have hne := torusFirstStepLocalGauge_ne_zero y
    (infraredTorusImageEquiv (rgPeriodLattice T.basis) (0, 0), q.1 0)
  simp only [Fin.prod_univ_succ (n := n + 1), Fin.cons_zero, Fin.cons_succ,
    torusFirstStepImageLift, torusFirstStepImageVertexPhase, Finset.prod_mul_distrib]
  field_simp

/-- The gauged torus row of the actual source-free series, as a series of
ordered window coordinates: each actual tuple contributes its window
coordinate with the window ordering sign, multiplied by the vertex phases
of the standard lift. The window chart is any injective relabelling of the
site labels which carries the window word to the row. -/
theorem torusFirstStep_gaugedTorusRow_hasSum_window
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {T : RGTorusShape} (β : ℝ) (ξ : Ξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n) {d : ℕ}
    (ι : Fin (2 * d) → Fin (2 * torusFirstStepSiteCount T)) (hι : Function.Injective ι)
    (w : Fin (n + 2) → Fin (2 * d)) (hw : Function.Injective w)
    (hv : ∀ i, ι (w i) = torusFirstStepImageSiteIndex T
      ((Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2) i) (q.1 i)) :
    let E : Finset (RGTorusEdgeOrbit T) := ∅
    let out := torusFirstStepImageSiteEquiv T
    let base (p : TorusFirstTreesInput T E) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar F β ξ hT D.cutoff.weights y p
    let X (p : TorusFirstTreesInput T E) := torusFirstTreesPhysicalSiteInput D y
      (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1)
      out (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor 0 p)
    let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let terms := firstSourceOrdinaryLogCoefficient f
    let x := Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2
    let v := fun i => torusFirstStepImageSiteIndex T (x i) (q.1 i)
    let U := Finset.univ.image v
    let W := Finset.univ.image w
    let phase := ∏ i, torusFirstStepImageVertexPhase y
      (torusFirstStepImageLift (rgPeriodLattice T.basis) n q i, q.1 i)
    let sign := (monomialBasis d).coord W
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (w i) 1))
    let term (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T E)) :=
      torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base 0 U /
        ((p.1 + 1).factorial : ℂ)
    let window (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T E)) :=
      torusFirstTreesActualSiteTupleCoefficient D y 1 (out ∘ ι) p.2 base 0 W /
        ((p.1 + 1).factorial : ℂ)
    Summable (fun p => ‖term p‖) →
    HasSum (fun p => phase * sign * window p)
      (torusFirstStepImageGaugedTorusRow T y terms n q) := by
  intro E out base X C f terms x v U W phase sign term window hs
  have hraw := torusFirstStep_imageTorusRow_eq_actualSiteTupleSeries β ξ hT D y n q hs
  dsimp only at hraw
  have hιw : ι ∘ w = v := funext hv
  set Fc := (∏ i, torusFirstStepImageColourSign (q.1 i)) *
    (torusFirstStepLocalGauge y (0, q.1 0) *
      (torusFirstStepLocalGauge y
        (infraredTorusImageEquiv (rgPeriodLattice T.basis) (0, 0), q.1 0))⁻¹) with hFc
  have hrow := torusFirstStepImageGaugedTorusRow_eq T y terms n q
  rw [← hFc] at hrow
  rw [hrow]
  have hphase := torusFirstStepImage_vertexPhase_prod_eq T y n q
  rw [← hFc] at hphase
  set G := ∏ i, torusFirstStepLocalGauge y
    (infraredTorusImageEquiv (rgPeriodLattice T.basis) (x i, 0), q.1 i) with hG
  have hterm (p : FirstTreeInputTupleIndex (TorusFirstTreesInput T E)) :
      phase * sign * window p = Fc * (G *
        (monomialBasis (torusFirstStepSiteCount T)).coord U
          (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1)) * term p) := by
    have key : sign * torusFirstTreesActualSiteTupleCoefficient D y 1 (out ∘ ι) p.2 base 0 W =
        (monomialBasis (torusFirstStepSiteCount T)).coord U
          (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1)) *
        torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base 0 U := by
      have hw' := torusFirstTreesActualSiteTupleCoefficient_window D y 1 out p.2 base 0 ι hι w hw
      rw [hιw] at hw'
      simp only [hv] at hw'
      exact hw'
    have hp : phase = Fc * G := hphase
    change phase * sign * (torusFirstTreesActualSiteTupleCoefficient D y 1 (out ∘ ι) p.2 base 0 W /
        ((p.1 + 1).factorial : ℂ)) = Fc * (G * (monomialBasis (torusFirstStepSiteCount T)).coord U
      (ExteriorAlgebra.ιMulti ℂ (n + 2) (fun i => Pi.single (v i) 1)) *
      (torusFirstTreesActualSiteTupleCoefficient D y 1 out p.2 base 0 U /
        ((p.1 + 1).factorial : ℂ)))
    rw [hp]
    linear_combination (Fc * G / ((p.1 + 1).factorial : ℂ)) * key
  simp_rw [hterm]
  exact hraw.mul_left Fc

end TiltedIsing.Impl.RG
