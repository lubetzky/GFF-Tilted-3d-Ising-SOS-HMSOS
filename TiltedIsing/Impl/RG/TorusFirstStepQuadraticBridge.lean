-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepActualBerezin
import Mathlib.Tactic

/-! # The actual Gaussian under the torus mode change

The Fourier coefficient identity is expressed here at the level of the exterior quadratic form
used by `rgBerezin` (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]).
-/

@[expose] public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Lozenge

/-- The inverse Fourier coordinate of a single mode is its actual quotient-character basis
function. -/
theorem torusFirstStepModeFourierEquiv_symm_single {T : RGTorusShape}
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    (torusFirstStepModeFourierEquiv T).symm (Pi.single η (1 : ℂ)) =
      rgBerezinModeFourierBasis (T := T) η := by
  apply (torusFirstStepModeFourierEquiv T).injective
  simp [torusFirstStepModeFourierEquiv, torusFirstStepFinsuppFunctionEquiv]

/-- The dual Fourier map sends a site vector to the pairing with the inverse-Fourier mode
vector. This is the white-generator transpose identity. -/
theorem torusFirstStepModeFourierDualEquiv_apply {T : RGTorusShape}
    (f : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepModeFourierDualEquiv T f η =
      ∑ q, f q * rgBerezinModeFourierBasis (T := T) η q := by
  let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
  let Χ := AddChar Q ℂ
  let p := torusFirstStepModeFourierEquiv T
  let dQ := dotProductEquiv ℂ Q
  let dΧ := dotProductEquiv ℂ Χ
  have hdual : dΧ (torusFirstStepModeFourierDualEquiv T f) =
      p.symm.dualMap (dQ f) := by
    change dΧ (dΧ.symm (p.symm.dualMap (dQ f))) = _
    exact dΧ.apply_symm_apply _
  have heval := congrArg (fun φ : Module.Dual ℂ (Χ → ℂ) => φ (Pi.single η (1 : ℂ))) hdual
  rw [LinearEquiv.dualMap_apply, torusFirstStepModeFourierEquiv_symm_single] at heval
  simpa [dQ, dΧ, dotProductEquiv, dotProduct, Pi.single_apply,
    rgBerezinModeFourierBasis_apply] using heval

/-- The black and white site-to-mode equivalence is precisely the colorwise coefficient map
whose basis columns are the source Fourier coordinates. -/
theorem torusFirstStepActualGrassmannFourierEquiv_eq_colorwise {T : RGTorusShape}
    (y : Fin 3 → ℂ) :
    (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap =
      torusFirstStepColorwiseGeneratorMap
        (torusFirstStepBlackFourierCoordinates T).toLinearMap
        (torusFirstStepWhiteFourierCoordinates T y).toLinearMap := by
  ext v j
  by_cases hj : j.val < Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  · simp [torusFirstStepActualGrassmannFourierEquiv,
      torusFirstStepColorwiseGeneratorMap, torusFirstStepGeneratorColorEquiv, hj]
  · simp [torusFirstStepActualGrassmannFourierEquiv,
      torusFirstStepColorwiseGeneratorMap, torusFirstStepGeneratorColorEquiv, hj]

/-- Matrix of the quadratic form after independent black and white linear changes. -/
noncomputable def torusFirstStepColorwiseKernelTransform {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ)
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) : Matrix (Fin n) (Fin n) ℂ :=
  fun a c => ∑ i, ∑ j, K i j * b (Pi.single i (1 : ℂ)) a *
    w (Pi.single j (1 : ℂ)) c

private theorem torusFirstStepColorwiseExteriorMap_pair {n : ℕ}
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) (i j : Fin n) :
    ExteriorAlgebra.map (torusFirstStepColorwiseGeneratorMap b w) (pair i j) =
      ∑ a, ∑ c, (b (Pi.single i (1 : ℂ)) a * w (Pi.single j (1 : ℂ)) c) •
        pair a c := by
  rw [pair, map_mul, torusFirstStepColorwiseExteriorMap_psiB,
    torusFirstStepColorwiseExteriorMap_psiW]
  rw [Fintype.sum_mul_sum]
  simp [smul_mul_assoc, mul_smul_comm, smul_smul, pair, mul_comm]

private theorem torusFirstStepFourSum_reorder {n : ℕ}
    (f : Fin n → Fin n → Fin n → Fin n → Algebra n) :
    (∑ i, ∑ j, ∑ a, ∑ c, f i j a c) =
      ∑ a, ∑ c, ∑ i, ∑ j, f i j a c := by
  calc
    _ = ∑ i, ∑ a, ∑ j, ∑ c, f i j a c := by
      apply Fintype.sum_congr
      intro i
      exact Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ c, f i j a c := Finset.sum_comm
    _ = ∑ a, ∑ i, ∑ c, ∑ j, f i j a c := by
      apply Fintype.sum_congr
      intro a
      apply Fintype.sum_congr
      intro i
      exact Finset.sum_comm
    _ = ∑ a, ∑ c, ∑ i, ∑ j, f i j a c := by
      apply Fintype.sum_congr
      intro a
      exact Finset.sum_comm

/-- Exterior-algebra substitution sends the original quadratic form to the matrix transform
`b K wᵀ`, with all coefficients retained. -/
theorem torusFirstStepColorwiseExteriorMap_bilinearForm {n : ℕ}
    (K : Matrix (Fin n) (Fin n) ℂ)
    (b w : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) :
    ExteriorAlgebra.map (torusFirstStepColorwiseGeneratorMap b w)
        (bilinearForm n K) =
      bilinearForm n (torusFirstStepColorwiseKernelTransform K b w) := by
  classical
  have hterm (i j : Fin n) :
      ExteriorAlgebra.map (torusFirstStepColorwiseGeneratorMap b w)
          (K i j • pair i j) =
        ∑ a, ∑ c,
          (K i j * b (Pi.single i (1 : ℂ)) a *
            w (Pi.single j (1 : ℂ)) c) • pair a c := by
    rw [map_smul, torusFirstStepColorwiseExteriorMap_pair]
    simp [Finset.smul_sum, smul_smul, mul_assoc]
  have hmap :
      ExteriorAlgebra.map (torusFirstStepColorwiseGeneratorMap b w)
          (bilinearForm n K) =
        ∑ i, ∑ j, ∑ a, ∑ c,
          (K i j * b (Pi.single i (1 : ℂ)) a *
            w (Pi.single j (1 : ℂ)) c) • pair a c := by
    unfold bilinearForm
    rw [map_sum]
    apply Fintype.sum_congr
    intro i
    rw [map_sum]
    apply Fintype.sum_congr
    intro j
    exact hterm i j
  rw [hmap]
  unfold bilinearForm torusFirstStepColorwiseKernelTransform
  calc
    (∑ i, ∑ j, ∑ a, ∑ c,
        (K i j * b (Pi.single i (1 : ℂ)) a * w (Pi.single j (1 : ℂ)) c) •
          pair a c) =
      ∑ a, ∑ c, ∑ i, ∑ j,
        (K i j * b (Pi.single i (1 : ℂ)) a * w (Pi.single j (1 : ℂ)) c) •
          pair a c := torusFirstStepFourSum_reorder _
    _ = ∑ a, ∑ c,
        (∑ i, ∑ j, K i j * b (Pi.single i (1 : ℂ)) a *
          w (Pi.single j (1 : ℂ)) c) • pair a c := by
            simp [Finset.sum_smul, mul_assoc]

/-- The quadratic form of the actual `rgBerezin` integrand transforms by the actual site-to-mode
Grassmann equivalence; its coefficient matrix is the finite black-white Fourier transform of the
actual labelled-orbit kernel. -/
theorem torusFirstStep_rgBerezin_actualQuadratic_change
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (rgBerezinTorusKernel w y)) =
      bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (torusFirstStepColorwiseKernelTransform (rgBerezinTorusKernel w y)
          (torusFirstStepBlackFourierCoordinates T).toLinearMap
          (torusFirstStepWhiteFourierCoordinates T y).toLinearMap) := by
  rw [torusFirstStepActualGrassmannFourierEquiv_eq_colorwise y]
  exact torusFirstStepColorwiseExteriorMap_bilinearForm _ _ _

private theorem torusFirstStepBlackFourier_single_apply {T : RGTorusShape}
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepBlackFourierCoordinates T
      (Pi.single (torusFirstStepBlackModeIndex T q) (1 : ℂ))
      (torusFirstStepCharacterModeIndex T η) =
      (torusFirstStepModeFourierEquiv T
        (Pi.single q (1 : ℂ))) η := by
  simp only [torusFirstStepBlackFourierCoordinates, LinearEquiv.trans_apply,
    torusFirstStepFunctionReindex]
  have hvec : (fun b : HexCoord ⧸ torusFirstStepModePeriodLattice T =>
      ((Pi.single (torusFirstStepBlackModeIndex T q) (1 : ℂ) :
        Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ)
      (torusFirstStepBlackModeIndex T b))) =
      (Pi.single q (1 : ℂ) :
        (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) := by
    ext r
    by_cases h : q = r
    · subst r
      simp
    · have heq : torusFirstStepBlackModeIndex T q ≠
          torusFirstStepBlackModeIndex T r := by
        intro he
        exact h ((torusFirstStepBlackModeIndex T).injective he)
      simp [Pi.single_apply, h, heq]
  have hfun := congrArg (fun v => torusFirstStepModeFourierEquiv T v η) hvec
  simpa [torusFirstStepBlackFourierCoordinates, torusFirstStepFunctionReindex] using hfun

private theorem torusFirstStepWhiteFourier_single_apply {T : RGTorusShape}
    (y : Fin 3 → ℂ)
    (q : HexCoord ⧸ torusFirstStepModePeriodLattice T)
    (η : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepWhiteFourierCoordinates T y
      (Pi.single (torusFirstStepWhiteModeIndex T q) (1 : ℂ))
      (torusFirstStepCharacterModeIndex T η) =
      torusFirstStepModeGauge y * rgBerezinModeFourierBasis (T := T) η q := by
  have hvec : (fun b : HexCoord ⧸ torusFirstStepModePeriodLattice T =>
      ((Pi.single (torusFirstStepWhiteModeIndex T q) (1 : ℂ) :
        Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ)
      (torusFirstStepWhiteModeIndex T b))) =
      (Pi.single q (1 : ℂ) :
        (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) := by
    ext r
    by_cases h : q = r
    · subst r
      simp
    · have heq : torusFirstStepWhiteModeIndex T q ≠
          torusFirstStepWhiteModeIndex T r := by
        intro he
        exact h ((torusFirstStepWhiteModeIndex T).injective he)
      simp [Pi.single_apply, h, heq]
  have hfun := congrArg (fun v => torusFirstStepModeFourierDualEquiv T v η) hvec
  have hmode : torusFirstStepModeFourierDualEquiv T
      (Pi.single q (1 : ℂ)) η = rgBerezinModeFourierBasis (T := T) η q := by
    rw [torusFirstStepModeFourierDualEquiv_apply]
    simp [Pi.single_apply]
  have hbase : torusFirstStepWhiteFourierCoordinatesBase T
      (Pi.single (torusFirstStepWhiteModeIndex T q) (1 : ℂ))
      (torusFirstStepCharacterModeIndex T η) =
        rgBerezinModeFourierBasis (T := T) η q := by
    change torusFirstStepModeFourierDualEquiv T
        (fun b : HexCoord ⧸ torusFirstStepModePeriodLattice T =>
          ((Pi.single (torusFirstStepWhiteModeIndex T q) (1 : ℂ) :
            (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) → ℂ))
              (torusFirstStepWhiteModeIndex T b)))
          ((torusFirstStepCharacterModeIndex T).symm
            (torusFirstStepCharacterModeIndex T η)) = _
    rw [Equiv.symm_apply_apply]
    exact hfun.trans hmode
  change torusFirstStepModeGauge y *
      torusFirstStepWhiteFourierCoordinatesBase T
        (Pi.single (torusFirstStepWhiteModeIndex T q) (1 : ℂ))
        (torusFirstStepCharacterModeIndex T η) = _
  rw [hbase]

private theorem torusFirstStepModeCoefficient_sum {T : RGTorusShape}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η θ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepFourierKernelCoefficient w y η θ =
      ∑ q, ∑ r, rgBerezinModeKernel w y q r *
        (torusFirstStepModeFourierEquiv T (Pi.single q (1 : ℂ))) η *
        rgBerezinModeFourierBasis (T := T) θ r := by
  classical
  let p := torusFirstStepModeFourierEquiv T
  let g := rgBerezinModeFourierBasis (T := T) θ
  have hdecomp (u : (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) :
      u = ∑ q, u q • (Pi.single q (1 : ℂ) :
        (HexCoord ⧸ torusFirstStepModePeriodLattice T) → ℂ) := by
    funext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single q]
    · simp
    · intro x hx hxne
      simp [Pi.single_apply, Ne.symm hxne]
    · simp
  have hcoeff : torusFirstStepFourierKernelCoefficient w y η θ =
      p (rgBerezinModeKernelOperator w y g) η := by
    rfl
  rw [hcoeff, hdecomp (rgBerezinModeKernelOperator w y g)]
  calc
    p (∑ q, rgBerezinModeKernelOperator w y g q • Pi.single q (1 : ℂ)) η =
        ∑ q, rgBerezinModeKernelOperator w y g q * p (Pi.single q (1 : ℂ)) η := by
          have hlin := map_sum p.toLinearMap
            (fun q => rgBerezinModeKernelOperator w y g q • Pi.single q (1 : ℂ))
            Finset.univ
          have hpoint := congrArg (fun v => v η) hlin
          simpa [map_smul, Pi.smul_apply, smul_eq_mul] using hpoint
    _ = ∑ q, ∑ r, rgBerezinModeKernel w y q r *
          p (Pi.single q (1 : ℂ)) η * g r := by
          apply Fintype.sum_congr
          intro q
          change (∑ r, rgBerezinModeKernel w y q r * g r) *
            p (Pi.single q (1 : ℂ)) η = _
          rw [Finset.sum_mul]
          apply Fintype.sum_congr
          intro r
          simp [p, g, mul_assoc, mul_comm, mul_left_comm]

private theorem torusFirstStepColorwiseKernelTransform_eq_modeCoefficient
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η θ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepColorwiseKernelTransform (rgBerezinTorusKernel w y)
        (torusFirstStepBlackFourierCoordinates T).toLinearMap
        (torusFirstStepWhiteFourierCoordinates T y).toLinearMap
        (torusFirstStepCharacterModeIndex T η)
        (torusFirstStepCharacterModeIndex T θ) =
      torusFirstStepFourierKernelCoefficient w y η θ := by
  classical
  let eB := torusFirstStepBlackModeIndex T
  let eW := torusFirstStepWhiteModeIndex T
  have hK (q r : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
      torusFirstStepModeGauge y * rgBerezinTorusKernel w y (eB q) (eW r) =
        rgBerezinModeKernel w y q r := by
    change torusFirstStepModeGauge y * rgBerezinTorusKernel w y
      ((rgBerezinCoordinateIndex T).symm (torusFirstStepBlackSite T q))
      ((rgBerezinCoordinateIndex T).symm (torusFirstStepWhiteSite T r)) =
      rgBerezinModeKernel w y q r
    rfl
  calc
    _ = ∑ q, ∑ r, rgBerezinModeKernel w y q r *
          (torusFirstStepModeFourierEquiv T (Pi.single q (1 : ℂ))) η *
          rgBerezinModeFourierBasis (T := T) θ r := by
        unfold torusFirstStepColorwiseKernelTransform
        apply Fintype.sum_equiv eB.symm
        intro i
        apply Fintype.sum_equiv eW.symm
        intro j
        let q := eB.symm i
        let r := eW.symm j
        have hi : eB q = i := Equiv.apply_symm_apply eB i
        have hj : eW r = j := Equiv.apply_symm_apply eW j
        have hk : torusFirstStepModeGauge y * rgBerezinTorusKernel w y i j =
            rgBerezinModeKernel w y q r := by
          simpa [q, r, hi, hj] using hK q r
        have hb := torusFirstStepBlackFourier_single_apply (T := T) q η
        rw [hi] at hb
        have hw := torusFirstStepWhiteFourier_single_apply (T := T) y r θ
        rw [hj] at hw
        calc
          _ = (torusFirstStepModeGauge y * rgBerezinTorusKernel w y i j) *
              ((torusFirstStepModeFourierEquiv T (Pi.single q (1 : ℂ))) η) *
              rgBerezinModeFourierBasis (T := T) θ r := by
                change rgBerezinTorusKernel w y i j *
                    torusFirstStepBlackFourierCoordinates T (Pi.single i (1 : ℂ))
                      (torusFirstStepCharacterModeIndex T η) *
                    torusFirstStepWhiteFourierCoordinates T y (Pi.single j (1 : ℂ))
                      (torusFirstStepCharacterModeIndex T θ) = _
                rw [hb, hw]
                ring
          _ = _ := by rw [hk]
    _ = torusFirstStepFourierKernelCoefficient w y η θ :=
      (torusFirstStepModeCoefficient_sum w y η θ).symm

/-- The actual Grassmann quadratic form is diagonal after the actual site-to-mode substitution;
its character-indexed coefficients are exactly the diagonal coefficient identity for the actual
`rgBerezinTorusKernel` (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_rgBerezin_actualQuadratic_modeMatrix_diagonal
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (η θ : AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ) :
    torusFirstStepColorwiseKernelTransform (rgBerezinTorusKernel w y)
        (torusFirstStepBlackFourierCoordinates T).toLinearMap
        (torusFirstStepWhiteFourierCoordinates T y).toLinearMap
        (torusFirstStepCharacterModeIndex T η)
        (torusFirstStepCharacterModeIndex T θ) =
      if η = θ then rgBerezinModeSymbol w y θ else 0 := by
  rw [torusFirstStepColorwiseKernelTransform_eq_modeCoefficient,
    torusFirstStepFourierKernelCoefficient_eq_diagonal]

/-- The exterior quadratic form in the actual `rgBerezin` exponent becomes the diagonal
quotient-character quadratic form under the site-to-mode Grassmann substitution. -/
theorem torusFirstStep_rgBerezin_actualQuadratic_eq_characterDiagonal
    {T : RGTorusShape} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) :
    ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
          (rgBerezinTorusKernel w y)) =
      bilinearForm (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
        (Matrix.diagonal fun i =>
          rgBerezinModeSymbol w y
            ((torusFirstStepCharacterModeIndex T).symm i)) := by
  rw [torusFirstStep_rgBerezin_actualQuadratic_change]
  apply congrArg (bilinearForm (Fintype.card
    (HexCoord ⧸ rgPeriodLattice T.basis)))
  ext i j
  have hdiag := torusFirstStep_rgBerezin_actualQuadratic_modeMatrix_diagonal w y
    ((torusFirstStepCharacterModeIndex T).symm i)
    ((torusFirstStepCharacterModeIndex T).symm j)
  simp only [Equiv.apply_symm_apply] at hdiag
  by_cases hij : i = j
  · subst j
    simpa using hdiag
  · have hηθ : (torusFirstStepCharacterModeIndex T).symm i ≠
        (torusFirstStepCharacterModeIndex T).symm j := by
      intro heq
      apply hij
      have h := congrArg (torusFirstStepCharacterModeIndex T) heq
      simpa only [Equiv.apply_symm_apply] using h
    simpa [hηθ, hij] using hdiag

end TiltedIsing.Impl.RG

end
