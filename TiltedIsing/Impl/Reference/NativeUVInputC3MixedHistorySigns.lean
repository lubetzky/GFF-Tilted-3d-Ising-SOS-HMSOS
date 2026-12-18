-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BandSplit
public import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
import all TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import all TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import all TiltedIsing.Impl.RG.ReferencePlanarHistorySigns

/-! # Image signs for the native tree expansion with torus residual entries -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem shellOccurrence_add_images {q : ℕ} (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (a b : Fin q → ℤ × ℤ) :
    nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => x i + referenceUV_imageDisplacement L (a i))
      (fun j => y j + referenceUV_imageDisplacement L (b j)) =
      twistMatrix (referenceDensityTorusImageSign ∘ a) (referenceDensityTorusImageSign ∘ b)
        (nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ x y) := by
  ext i j
  simp only [nativeUVC3ShellOccurrenceCovariance, twistMatrix, Function.comp_apply, Matrix.of_apply]
  split_ifs
  · have hd : x i + referenceUV_imageDisplacement L (a i) -
        (y j + referenceUV_imageDisplacement L (b j)) =
        (x i - y j) + referenceUV_imageDisplacement L (a i-b j) := by
      rw [imageDisplacement_sub]
      abel
    rw [hd]
    change -nativeUVC3FiniteShellKernel L hL M h (χ i)
        ((x i-y j) + (L * (((a i-b j).1 : ℤ) : ℝ), L * (((a i-b j).2 : ℤ) : ℝ))) = _
    rw [nativeUVC3FiniteShell_add_image, imageSign_sub]
    ring
  · simp

/-- In the selected-line expansion the edge characters transfer to the
shifted torus residual determinant and the wrapped output test. The matrix
`P` gives the selected line values at the shifted configuration. -/
theorem nativeUVC3MixedHistory_wrap_absorbs_images
    {V : Type*} [Fintype V] [LinearOrder V] {q n : ℕ}
    (a : GaussianOccurrenceFamily V (q+q+n)) (ha : ∀ v, Even (a.words v).length)
    (hn : Even n) (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ) (γ : V → ℤ × ℤ)
    (j : Fin n ⊕ Fin 0) (out : (Fin n ⊕ Fin 0) → ℝ × ℝ)
    (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) (P : Matrix (Fin q) (Fin q) ℂ) :
    let A (i : Fin q) := γ (a.blackVertex i)
    let B (i : Fin q) := γ (a.whiteVertex i)
    let τ := Sum.elim (fun i : Fin n => γ (a.owner (Fin.natAdd (q+q) i))) Fin.elim0
    let out' := fun i => out i + referenceUV_imageDisplacement L (τ i)
    let C := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ x y
    let C' := nativeUVC3ShellOccurrenceCovariance L hL h M χ ψ
      (fun i => x i + referenceUV_imageDisplacement L (A i))
      (fun i => y i + referenceUV_imageDisplacement L (B i))
    let D := Matrix.of fun i k => referenceDensityTorusImageSign (A i - B k) * P i k
    let test := fun z => referenceUV_liftSign (referenceUV_wrapImages L j z) *
      F (referenceUV_wrapReanchor L j z)
    let J (K : Matrix (Fin q) (Fin q) ℂ) := ∫ s in
      Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix S a.blackVertex a.whiteVertex K s H).det
    test out' * (contractionCovarianceProduct P H * J C') =
      test out * (contractionCovarianceProduct D H * J C) := by
  intro A B τ out' C C' D test J
  let u := referenceDensityTorusImageSign ∘ A
  let v := referenceDensityTorusImageSign ∘ B
  have hCs : C' = twistMatrix u v C := shellOccurrence_add_images L hL M h χ ψ x y A B
  have hPs : twistMatrix u v D = P := by
    ext i k
    simp only [D, twistMatrix, u, v, Matrix.of_apply, Function.comp_apply, imageSign_sub]
    calc
      _ = (referenceDensityTorusImageSign (A i))^2 *
            (referenceDensityTorusImageSign (B k))^2 * P i k := by ring
      _ = _ := by simp [referenceUV_imageSign_sq]
  have hfactor : contractionCovarianceProduct P H * J C' =
      ((∏ i, u i) * ∏ k, v k) * (contractionCovarianceProduct D H * J C) := by
    unfold J
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    rw [← hPs, hCs]
    have hres : wickResidualMatrix S a.blackVertex a.whiteVertex (twistMatrix u v C) s H =
        twistMatrix (u ∘ contractionResidualBlack H) (v ∘ contractionResidualWhite H)
          (wickResidualMatrix S a.blackVertex a.whiteVertex C s H) := by
      ext i k
      simp only [wickResidualMatrix, twistMatrix, Matrix.of_apply, Function.comp_apply]
      ring
    dsimp only
    rw [hres]
    exact contraction_twist H u v D (wickResidualMatrix S a.blackVertex a.whiteVertex C s H)
  have hsign : referenceUV_liftSign τ * ((∏ i, u i) * ∏ k, v k) = 1 := by
    have h := completeVertexSigns_eq_one a ha γ
    rw [Fin.prod_univ_add, Fin.prod_univ_add (a := q) (b := q)] at h
    rw [mul_comm]
    exact h
  have hpos := referenceUV_wrapReanchor_add_images L j out 0 τ
  have hw := referenceUV_wrapSign_add_images_of_even L hn j out 0 τ
  simp only [add_zero] at hpos hw
  change referenceUV_wrapReanchor L j out' = referenceUV_wrapReanchor L j out at hpos
  change referenceUV_liftSign (referenceUV_wrapImages L j out') =
    referenceUV_liftSign τ * referenceUV_liftSign (referenceUV_wrapImages L j out) at hw
  unfold test
  rw [hpos, hw, hfactor]
  calc
    _ = (referenceUV_liftSign τ * ((∏ i, u i) * ∏ k, v k)) *
        ((referenceUV_liftSign (referenceUV_wrapImages L j out) *
          F (referenceUV_wrapReanchor L j out)) *
          (contractionCovarianceProduct D H * J C)) := by ring
    _ = _ := by rw [hsign, one_mul]

end TiltedIsing.Impl.Reference
