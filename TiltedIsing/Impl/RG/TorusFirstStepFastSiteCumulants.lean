-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepFastSitePairing
public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
import Mathlib.Tactic

/-! # Two-sided fast covariance pullback for connected coefficients

Black and white fast fields have different Fourier normalizations.
Pulling both colours back at once keeps all exterior coefficients and
works even when some diagonal fast covariances are zero.
-/

@[expose] public section
open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

/-- A pullback of the scalar Gaussian functional also pulls back its
external-valued extension, with the external generators held fixed. -/
theorem torusFirstStep_fastFunctional_naturality_of_fast {n m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (C' : Matrix (Fin n) (Fin n) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (hL : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map L).toLinearMap =
      gaussianCovarianceFunctional C') :
    (externalCovarianceFunctional (d := d) C).comp
      (ExteriorAlgebra.map (L.prodMap LinearMap.id)).toLinearMap =
      externalCovarianceFunctional C' := by
  let J := L.prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  have hinl (F : Algebra n) :
      ExteriorAlgebra.map J
        (ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace d))
        (ExteriorAlgebra.map L F) := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    rfl
  have hinr (F : Algebra d) :
      ExteriorAlgebra.map J
        (ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) F) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d)) F := by
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
    have h : J.comp (LinearMap.inr ℂ (GeneratorSpace n) (GeneratorSpace d)) =
        LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace d) := by
      apply LinearMap.ext
      intro x
      change (L 0, x) = (0, x)
      rw [map_zero]
    rw [h]
  apply LinearMap.ext_on (gaussianExternalWordsOn_univ_span n d)
  rintro _ ⟨r, s, t, u, v, e, _, _, rfl⟩
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
  change externalCovarianceFunctional C (ExteriorAlgebra.map J (gaussianExternalWord u v e)) = _
  rw [gaussianExternalWord, map_mul, hinl, hinr,
    externalCovarianceFunctional_separated, externalCovarianceFunctional_separated]
  congr 1
  exact LinearMap.congr_fun hL _

/-- An identity of scalar Gaussian functionals transports exterior-valued
connected cumulants while keeping the external algebra fixed. -/
theorem torusFirstStep_fastCumulant_naturality_of_functional
    {n m d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin m) (Fin m) ℂ) (C' : Matrix (Fin n) (Fin n) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m)
    (hL : (gaussianCovarianceFunctional C).comp (ExteriorAlgebra.map L).toLinearMap =
      gaussianCovarianceFunctional C')
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map (L.prodMap LinearMap.id) (X i)) =
      gaussianCovarianceJointCumulant C' X := by
  let J := L.prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  have h (S : Finset V) :
      externalCovarianceFunctional C
        ((S.sort (· ≤ ·)).map (fun i => ExteriorAlgebra.map J (X i))).prod =
      externalCovarianceFunctional C'
        ((S.sort (· ≤ ·)).map X).prod := by
    change externalCovarianceFunctional C
      ((S.sort (· ≤ ·)).map (ExteriorAlgebra.map J ∘ X)).prod = _
    rw [← List.map_map, ← map_list_prod]
    exact LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_fast (d := d) C C' L hL) _
  unfold gaussianCovarianceJointCumulant gaussianJointCumulant
  simp_rw [gaussianOccurrenceLift_jointMoment]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  apply Finset.sum_congr rfl
  intro f _
  by_cases hf : Function.Surjective f
  · rw [if_pos hf, if_pos hf]
    exact congrArg List.prod (congrArg List.ofFn (funext fun j =>
      h (Finset.univ.filter fun i => f i = j)))
  · simp only [hf, ite_false]

/-- Connected coefficients for independently substituted black and white
fast generators equal the coefficients with the pulled-back covariance.
The same external vectors occur on both sides. -/
theorem torusFirstStep_fastColourCumulant_naturality
    {n m d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (C : Matrix (Fin m) (Fin m) ℂ) (B W : Fin n → Fin m → ℂ)
    (X : V → GaussianExternalAlgebra n d) :
    gaussianCovarianceJointCumulant C
      (fun i => ExteriorAlgebra.map
        ((firstStepGaussianLinearGeneratorMap B W).prodMap LinearMap.id) (X i)) =
      gaussianCovarianceJointCumulant
        (Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b) X := by
  exact torusFirstStep_fastCumulant_naturality_of_functional C _
    (firstStepGaussianLinearGeneratorMap B W)
    (firstStepGaussianLinearFunctional_naturality C B W) X

/-- Exact covariance pullback for the fast part of the site generators.
The two-colour coefficient factors are those of the actual Fourier
equivalence. The site covariance retains the white-generator gauge. -/
theorem torusFirstStep_actualFastSiteCovariance_pullback
    {T : RGTorusShape} (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let B (i : Fin n) := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y) (blackVector i))).1
    let W (j : Fin n) := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y) (whiteVector j))).2
    (Matrix.of fun i j => ∑ a, ∑ b, B i a * torusFirstTreesActualFastModeCovariance D y a b *
      W j b) =
      (Matrix.of fun i j => torusFirstStepModeGauge y *
        torusFirstStepActualFastQuotientValue D y
          ((torusFirstStepWhiteModeIndex T).symm j - (torusFirstStepBlackModeIndex T).symm i)) := by
  intro n B W
  ext i j
  simp only [Matrix.of_apply]
  have hp := torusFirstStep_actualFastSitePairing_eq D y
    ((torusFirstStepBlackModeIndex T).symm i) ((torusFirstStepWhiteModeIndex T).symm j)
  dsimp only at hp
  simp only [Equiv.apply_symm_apply] at hp
  rw [← hp]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single a]
  · intro b _ hba
    simp [torusFirstTreesActualFastModeCovariance, Matrix.diagonal_apply_ne _ (Ne.symm hba)]
  · simp

private theorem colourwise_map_eq_model {n : ℕ}
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    torusFirstStepColorwiseGeneratorMap b w =
      firstStepGaussianLinearGeneratorMap (fun i => b (Pi.single i 1)) (fun i => w (Pi.single i 1)) := by
  have hb (i : Fin n) :
      torusFirstStepColorwiseGeneratorMap b w (blackVector i) =
        ∑ a, b (Pi.single i 1) a • blackVector a := by
    apply (ExteriorAlgebra.ι_inj ℂ _ _).mp
    simpa only [psiB, blackVector, ExteriorAlgebra.map_apply_ι, map_sum, map_smul] using
      torusFirstStepColorwiseExteriorMap_psiB b w i
  have hw (i : Fin n) :
      torusFirstStepColorwiseGeneratorMap b w (whiteVector i) =
        ∑ a, w (Pi.single i 1) a • whiteVector a := by
    apply (ExteriorAlgebra.ι_inj ℂ _ _).mp
    simpa only [psiW, whiteVector, ExteriorAlgebra.map_apply_ι, map_sum, map_smul] using
      torusFirstStepColorwiseExteriorMap_psiW b w i
  apply (Pi.basisFun ℂ (Fin (2*n))).ext
  intro j
  rw [Pi.basisFun_apply]
  by_cases hj : j.val < n
  · let i : Fin n := ⟨j.val, hj⟩
    have he : Pi.single j (1 : ℂ) = blackVector i := by
      unfold blackVector
      congr 1
    rw [he, hb, firstStepGaussianLinearGeneratorMap_black]
  · let i : Fin n := ⟨j.val - n, by omega⟩
    have he : Pi.single j (1 : ℂ) = whiteVector i := by
      unfold whiteVector
      congr 1
      apply Fin.ext
      change j.val = n + (j.val - n)
      omega
    rw [he, hw, firstStepGaussianLinearGeneratorMap_white]

/-- The matrix model of the two-sided linear substitution uses exactly
the two colours of the actual site Fourier equivalence. -/
theorem torusFirstStep_actualFourier_eq_linearGeneratorMap
    {T : RGTorusShape} (y : Fin 3 → ℂ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let B (i : Fin n) := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y) (blackVector i))).1
    let W (j : Fin n) := (torusFirstStepGeneratorColorEquiv n
      ((torusFirstStepActualGrassmannFourierEquiv T y) (whiteVector j))).2
    (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap =
      firstStepGaussianLinearGeneratorMap B W := by
  intro n B W
  let b := (torusFirstStepBlackFourierCoordinates T).toLinearMap
  let w := (torusFirstStepWhiteFourierCoordinates T y).toLinearMap
  have hmap : (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap =
      torusFirstStepColorwiseGeneratorMap b w :=
    torusFirstStepActualGrassmannFourierEquiv_eq_colorwise y
  have hB : B = fun i => b (Pi.single i 1) := by
    funext i j
    have hi := torusFirstStepColorwiseGeneratorMap_black b w i
    have hh := congrArg (fun v : GeneratorSpace n => (torusFirstStepGeneratorColorEquiv n v).1 j) hi
    change ((torusFirstStepGeneratorColorEquiv n)
      ((torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap (blackVector i))).1 j = _
    rw [hmap]
    have hj : j.val < Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := j.isLt
    simpa [blackVector, torusFirstStepGeneratorColorEquiv, hj] using hh
  have hW : W = fun i => w (Pi.single i 1) := by
    funext i j
    have hi := torusFirstStepColorwiseGeneratorMap_white b w i
    have hh := congrArg (fun v : GeneratorSpace n => (torusFirstStepGeneratorColorEquiv n v).2 j) hi
    change ((torusFirstStepGeneratorColorEquiv n)
      ((torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap (whiteVector i))).2 j = _
    rw [hmap]
    have hj : ¬ Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) + j.val <
        Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) := by omega
    simpa [whiteVector, torusFirstStepGeneratorColorEquiv, n, hj] using hh
  rw [hmap, hB, hW]
  exact colourwise_map_eq_model b w

/-- The actual torus fast cumulant in site variables equals the cumulant
in the shifted Fourier basis before extracting any external coefficient.
This identifies the covariance entrywise while preserving all external
fields, including at singular twists. -/
theorem torusFirstStep_actualFastSiteCumulant_eq {T : RGTorusShape}
    (D : FirstIntegrationCutoff) (y : Fin 3 → ℂ)
    {d : ℕ} {V : Type*} [Fintype V] [LinearOrder V]
    (X : V → GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) :
    gaussianCovarianceJointCumulant (torusFirstTreesActualFastModeCovariance D y)
      (fun i => ExteriorAlgebra.map
        ((torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap.prodMap LinearMap.id) (X i)) =
      gaussianCovarianceJointCumulant
        (Matrix.of fun i j => torusFirstStepModeGauge y *
          torusFirstStepActualFastQuotientValue D y
            ((torusFirstStepWhiteModeIndex T).symm j - (torusFirstStepBlackModeIndex T).symm i)) X := by
  rw [torusFirstStep_actualFourier_eq_linearGeneratorMap y,
    torusFirstStep_fastColourCumulant_naturality,
    torusFirstStep_actualFastSiteCovariance_pullback]

/-- The displacement of a physical pair in the Fourier pullback is
the reflected difference of its original site coordinates. Orientation
2 is the zero displacement in the frozen convention. -/
theorem torusFirstStep_actualPairDisplacement {T : RGTorusShape}
    (b w : HexCoord ⧸ rgPeriodLattice T.basis) :
    (torusFirstStepWhiteModeIndex T).symm ((rgBerezinCoordinateIndex T).symm w) -
        (torusFirstStepBlackModeIndex T).symm ((rgBerezinCoordinateIndex T).symm b) =
      torusFirstStepModeQuotientEquiv T (w - b) := by
  have hz : QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset 2) = 0 := by
    rw [show honeycombOffset (2 : Fin 3) = (0 : HexCoord) from rfl, map_zero]
  simp [torusFirstStepBlackModeIndex, torusFirstStepWhiteModeIndex, torusFirstStepTranslateEquiv,
    hz, map_sub]

end TiltedIsing.Impl.RG
