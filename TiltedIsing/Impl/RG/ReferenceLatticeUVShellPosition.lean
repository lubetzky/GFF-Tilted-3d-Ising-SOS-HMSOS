-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVPositionReadout
public import TiltedIsing.Impl.RG.ReferenceLatticeShellTelescope
public import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
import Mathlib.Tactic

/-! # Position-space ultraviolet shells -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The carrier shell covariance is the periodized position kernel, with the Fourier sign
corresponding to the chosen position probe. -/
theorem referenceLatticeUVSpatialBand_shell_eq_image (χ : ReferenceLatticeProfile)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (ω : Bool) (x : ℝ × ℝ) :
    referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h) ω x =
      referenceLatticeTorusShellImageKernel χ B h ω (-x) := by
  classical
  let T := (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset
  have hs : (∑ k : ReferenceLatticeCarrierMode (referenceLatticeDatum χ B hB N),
      Complex.exp (referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) k.1 x) *
        referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k.1) =
      ∑ k ∈ T, referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h ω k *
        Complex.exp (-Complex.I * (momentumPairing (referenceLatticeModeMomentum B k) (-x) : ℝ)) := by
    rw [Finset.sum_subtype (p := (· ∈ referenceLatticeRetainedModeSet χ B N)) T
      (fun _ => (referenceLatticeRetainedModeSet_finite χ B hB N).mem_toFinset)]
    apply Finset.sum_congr rfl
    intro k hk
    have hp : referenceLatticeUVRawPhase (referenceLatticeModeMomentum B) k.1 x =
        -Complex.I * (momentumPairing (referenceLatticeModeMomentum B k.1) (-x) : ℝ) := by
      simp only [referenceLatticeUVRawPhase, momentumPairing, Prod.fst_neg, Prod.snd_neg,
        ]
      push_cast
      ring
    rw [hp, mul_comm]
  unfold referenceLatticeUVSpatialBand
  change (referenceLatticeVolume B : ℂ)⁻¹ * _ = _
  rw [hs]
  rw [← referenceLattice_shell_finite_poisson_normalized χ B hB N h hh ω (-x)]
  dsimp only [T]
  ring

/-- A finite shell interval reconstructs the difference of its endpoint position bands. -/
theorem referenceLatticeUVSpatialBand_shell_interval (D : ReferenceLatticeCarrierDatum)
    (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (h₀ : ℤ) (n : ℕ)
    (ω : Bool) (x : ℝ × ℝ) :
    (∑ i ∈ Finset.range n, referenceLatticeUVSpatialBand D q
      (referenceLatticeShellPropagator χ q (h₀ + (i : ℤ))) ω x) =
    referenceLatticeUVSpatialBand D q (referenceLatticeScalePropagator χ q
      (h₀ + (n : ℤ) - 1)) ω x -
    referenceLatticeUVSpatialBand D q (referenceLatticeScalePropagator χ q (h₀ - 1)) ω x := by
  classical
  simp only [referenceLatticeUVSpatialBand, ← Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← mul_sub]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.mul_sum, referenceLatticeShellPropagator_sum_eq_sub_scalePropagator]

/-- A finite interval of image kernels is the difference of the endpoint carrier bands. -/
theorem referenceLatticeUVSpatialBand_interval_eq_images
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (N : ℕ) (h₀ : ℤ) (n : ℕ) (hbound : ∀ i ∈ Finset.range n, h₀ + (i : ℤ) ≤ N)
    (ω : Bool) (x : ℝ × ℝ) :
    (∑ i ∈ Finset.range n, referenceLatticeTorusShellImageKernel χ B
      (h₀ + (i : ℤ)) ω (-x)) =
    referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) (h₀ + (n : ℤ) - 1)) ω x -
    referenceLatticeUVSpatialBand (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B) (referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) (h₀ - 1)) ω x := by
  calc
    _ = ∑ i ∈ Finset.range n, referenceLatticeUVSpatialBand
        (referenceLatticeDatum χ B hB N) (referenceLatticeModeMomentum B)
        (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B)
          (h₀ + (i : ℤ))) ω x := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (referenceLatticeUVSpatialBand_shell_eq_image χ B hB N _ (hbound i hi) ω x).symm
    _ = _ := referenceLatticeUVSpatialBand_shell_interval _ χ _ h₀ n ω x

/-- A shell occurrence covariance is the periodized kernel at the probe displacement. -/
theorem referenceLatticeUVOccurrenceCovariance_shell_eq_image
    {r qn : ℕ} (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h : ℤ) (hh : h ≤ N)
    (c c' : ReferenceUVBareSlot r qn → Bool)
    (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn) :
    referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h) c c' x y i j =
    if c i = c' j then referenceLatticeTorusShellImageKernel χ B h (c i) (y j - x i)
      else 0 := by
  unfold referenceLatticeUVOccurrenceCovariance
  simp only [Matrix.of_apply]
  split_ifs with hc
  · rw [referenceLatticeUVSpatialBand_shell_eq_image χ B hB N h hh]
    congr 1
    exact neg_sub _ _
  · rfl

/-- The covariance of a finite shell band is the corresponding sum of
periodized kernels at each occurrence displacement. -/
theorem referenceLatticeUVOccurrenceCovariance_interval_eq_images
    {r qn : ℕ} (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h₀ : ℤ) (n : ℕ)
    (hbound : ∀ i ∈ Finset.range n, h₀ + (i : ℤ) ≤ N)
    (c c' : ReferenceUVBareSlot r qn → Bool)
    (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) (i j : ReferenceUVBareSlot r qn) :
    referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B)
        (h₀ + (n : ℤ) - 1)) c c' x y i j -
    referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B) (h₀ - 1))
        c c' x y i j =
    if c i = c' j then
      ∑ k ∈ Finset.range n, referenceLatticeTorusShellImageKernel χ B
        (h₀ + (k : ℤ)) (c i) (y j - x i)
    else 0 := by
  classical
  simp only [referenceLatticeUVOccurrenceCovariance, Matrix.of_apply]
  split_ifs with hc
  · rw [← referenceLatticeUVSpatialBand_interval_eq_images χ B hB N h₀ n hbound
        (c i) (x i - y j)]
    simp only [neg_sub]
  · simp

/-- The occurrence covariance of the ultraviolet band has periodized
shell rows, suitable for substitution in the selected cumulant expansion. -/
theorem referenceLatticeUVOccurrenceCovariance_band_eq_images
    {r qn : ℕ} (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h₀ : ℤ) (n : ℕ)
    (hbound : ∀ i ∈ Finset.range n, h₀ + (i : ℤ) ≤ N)
    (c c' : ReferenceUVBareSlot r qn → Bool)
    (x y : ReferenceUVBareSlot r qn → ℝ × ℝ) :
    referenceLatticeUVOccurrenceCovariance (referenceLatticeDatum χ B hB N)
      (referenceLatticeModeMomentum B)
      (fun ω k => referenceLatticeScalePropagator χ (referenceLatticeModeMomentum B)
        (h₀ + (n : ℤ) - 1) ω k - referenceLatticeScalePropagator χ
        (referenceLatticeModeMomentum B) (h₀ - 1) ω k) c c' x y =
    Matrix.of (fun i j => if c i = c' j then
      ∑ k ∈ Finset.range n, referenceLatticeTorusShellImageKernel χ B
        (h₀ + (k : ℤ)) (c i) (y j - x i) else 0) := by
  classical
  ext i j
  simp only [Matrix.of_apply]
  rw [← referenceLatticeUVOccurrenceCovariance_interval_eq_images χ B hB N h₀ n hbound c c' x y i j]
  simp only [referenceLatticeUVOccurrenceCovariance, Matrix.of_apply]
  split_ifs
  · simp only [referenceLatticeUVSpatialBand, mul_sub, Finset.sum_sub_distrib]
  · simp

/-- The selected position-space cumulants for a shell band use the
periodized shell kernels directly as their occurrence covariance. -/
theorem referenceLatticeUV_bareBandCumulant_coord_eq_imageSelections
    {r qn d : ℕ} [Nonempty (Fin (r+qn))]
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (N : ℕ) (h₀ : ℤ) (n : ℕ)
    (hbound : ∀ i ∈ Finset.range n, h₀ + (i : ℤ) ≤ N)
    (c c' : ReferenceUVBareSlot r qn → Bool)
    (x y : ReferenceUVBareSlot r qn → ℝ × ℝ)
    (E : ReferenceUVBareSlot r qn → Grassmann.GeneratorSpace d)
    (u : Finset (Fin (2*d))) :
    let D := referenceLatticeDatum χ B hB N
    let q := referenceLatticeModeMomentum B
    let m := fun ω k => referenceLatticeScalePropagator χ q (h₀ + (n : ℤ) - 1) ω k -
      referenceLatticeScalePropagator χ q (h₀ - 1) ω k
    let C := referenceLatticeCarrierDiagonalCovariance D m
    let F := (firstStepGaussianLinearGeneratorMap
      (fun i => referenceLatticeUVPositionProbe D q (c i) (x i))
      (fun i => referenceLatticeUVPositionProbe D q (c' i) (-y i))).prodMap
        (LinearMap.id : Grassmann.GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r qn)
    let v := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r qn) id id +
      (fun i => (0,E i))
    (Grassmann.monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (a.insertion (F ∘ v))) =
    ∑ s ∈ referenceUV_bareSelections r qn u.card,
      (Grassmann.monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (Matrix.of (fun i j => if c i = c' j then
          ∑ k ∈ Finset.range n, referenceLatticeTorusShellImageKernel χ B
            (h₀ + (k : ℤ)) (c i) (y j - x i) else 0))
        (a.insertion (firstTreeRoleVectors (referenceUV_bareRole s) id id E))) := by
  dsimp only
  rw [referenceLatticeUV_barePositionCumulant_coord_eq_selections]
  rw [referenceLatticeUVOccurrenceCovariance_band_eq_images χ B hB N h₀ n hbound]

end TiltedIsing.Impl.RG
