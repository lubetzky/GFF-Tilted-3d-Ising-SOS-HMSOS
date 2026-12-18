-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthFamily
import TiltedIsing.Impl.RG.ReferencePlanarChiralHomogeneity
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # First-order cancellation before the quadratic local readout -/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

private theorem singleVertex_site_eq_of_chirality
    (b w : JetKernelOneStepInputSlots (referenceUV_bareDegree 1 0))
    (h : referenceUV_bareChirality Fin.elim0 b = referenceUV_bareChirality Fin.elim0 w) :
    referenceUV_bareSite b = referenceUV_bareSite w := by
  have hb := b.1.isLt
  have hw := w.1.isLt
  have hb₁ : b.1.val < 1 := by omega
  have hw₁ : w.1.val < 1 := by omega
  have hb₂ := b.2.isLt
  have hw₂ := w.2.isLt
  simp only [referenceUV_bareDegree, ite_eq_left hb₁, ite_eq_left hw₁] at hb₂ hw₂
  simp only [referenceUV_bareChirality, dite_eq_left hb₁, dite_eq_left hw₁] at h
  apply Fin.ext
  simp only [referenceUV_bareSite, dite_eq_left hb₁, dite_eq_left hw₁, Fin.val_mk]
  by_cases hB : 2 ≤ b.2.val <;> by_cases hW : 2 ≤ w.2.val <;>
    simp [hB, hW] at h <;> omega

private theorem firstOrderQuadratic_bandLogDensity_zero
    (s : {s // s ∈ referenceUV_bareSelections 1 0 2}) (j : Fin 2 ⊕ Fin 0)
    (K : Bool → ℝ × ℝ → ℂ) (hK : ∀ ω, K ω 0 = 0)
    (x : ReferenceUVBarePositions 1 0) :
    (referencePlanar_bareSelection Fin.elim0 s j).bandLogDensity K x = 0 := by
  let a := referencePlanar_bareSelection Fin.elim0 s j
  have hcount : a.contractedPairs = 1 := by
    have hc := referenceUV_bareSelectedCoefficient_count 1 (fun _ => 0) Fin.elim0 s j
    change 2*a.contractedPairs + 2 = 4*1+2*0 at hc
    omega
  have hc : referenceUV_bandOccurrenceCovariance K a.blackChirality a.whiteChirality
      (a.blackPosition x) (a.whitePosition x) = 0 := by
    ext i k
    simp only [referenceUV_bandOccurrenceCovariance, Matrix.of_apply, Matrix.zero_apply]
    split_ifs with hch
    · have hp : a.blackPosition x i = a.whitePosition x k := by
        dsimp only [a, referencePlanar_bareSelection, referenceUV_bareSelectedCoefficient] at hch ⊢
        apply congrArg x
        exact singleVertex_site_eq_of_chirality _ _ hch
      rw [hp, sub_self, hK, neg_zero]
    · rfl
  have hc₀ : referenceUV_bandOccurrenceCovariance (fun ω z => (0 : ℂ) * K ω z)
      a.blackChirality a.whiteChirality (a.blackPosition x) (a.whitePosition x) = 0 := by
    ext i k
    simp [referenceUV_bandOccurrenceCovariance]
  change a.bandLogDensity K x = 0
  have he : a.bandLogDensity K x = a.bandLogDensity (fun ω z => (0 : ℂ) * K ω z) x := by
    simp only [ReferenceUVSelectedCoefficient.bandLogDensity, hc, hc₀]
  rw [he, a.bandLogDensity_chiral_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    hcount, pow_one, zero_mul]

/-- Every first-order quadratic coefficient of the actual finite-torus
interaction vanishes as a measure. The only possible contraction is between
occurrences of one chirality at the same density site, and its covariance is
zero there. In particular the first-displacement test also vanishes. -/
theorem referencePlanar_p115_torusFirstOrderQuadratic_eq_zero
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 0) :
    referenceUV_torusCoefficient (r := 1) L hL v Fin.elim0 α M h n j = 0 := by
  have hzero (ω : Bool) : referenceUV_spatialBand L hL M h n ω 0 = 0 := by
    unfold referenceUV_spatialBand
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range.mp hk
    have hs : h + 1 + (k : ℤ) ≤ M := by omega
    rw [referenceTorus_finiteShell_eq_image L hL M _ hs]
    have he := referenceDensityTorusShellImageKernel_eq_neg_unreflected L hL
      (h + 1 + (k : ℤ)) ω 0
    have he' : referenceDensityTorusShellImageKernel L hL (h + 1 + (k : ℤ)) ω 0 =
        -referenceDensityTorusShellImageKernel L hL (h + 1 + (k : ℤ)) ω 0 := by
      simpa [referenceDensityTorusShellImageKernel] using he
    exact neg_eq_self.mp he'.symm
  have hz (χ : Fin 0 → Bool) (β : Fin 2 → Bool × Bool) (a : Fin 2 ⊕ Fin 0) :
      referenceUV_torusOrderedCoefficient (r := 1) L hL v χ β M h n a = 0 := by
    have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
    subst χ
    unfold referenceUV_torusOrderedCoefficient referenceUV_anchoredCoefficient
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro s _
    have hd : (referenceUV_bareSelectedCoefficient L v Fin.elim0 s a).logDensity L hL M h n = 0 := by
      funext x
      rw [ReferenceUVSelectedCoefficient.logDensity_eq_band,
        referencePlanar_bareSelection_bandLogDensity]
      exact firstOrderQuadratic_bandLogDensity_zero s a _ hzero x
    simp only [ReferenceUVSelectedCoefficient.anchoredLog, hd, VectorMeasure.withDensity_zero,
      VectorMeasure.map_zero]
  unfold referenceUV_torusCoefficient referenceUV_symmetrizeCoefficient
  simp only [hz, VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]

private theorem vectorMeasure_eq_zero_of_variation_univ_le_zero
    {X : Type*} [MeasurableSpace X] (μ : VectorMeasure X ℂ)
    (hμ : μ.variation Set.univ ≤ 0) : μ = 0 := by
  ext s hs
  rw [zero_apply]
  apply enorm_eq_zero.mp
  exact le_antisymm ((VectorMeasure.enorm_measure_le_variation μ s).trans
    ((measure_mono (Set.subset_univ s)).trans hμ)) bot_le

/-- The same exact cancellation holds for the width-`w` planar
coefficient on the full pinned measure chart. -/
theorem referencePlanar_p115_planarFirstOrderQuadratic_eq_zero
    (w : ℝ) (h : ℤ) (n : ℕ)
    (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 0) :
    referencePlanar_widthCoefficient (r := 1) w Fin.elim0 α h n j = 0 := by
  have hzero (ω : Bool) : referencePlanar_spatialBand h n ω 0 = 0 := by
    unfold referencePlanar_spatialBand
    apply Finset.sum_eq_zero
    intro k _
    have he := shellInverseFourierInterpolation_odd_of_odd _
      (referenceDensityShellProfilePropagator_odd (h + 1 + (k : ℤ)) ω) 0
    rw [neg_zero] at he ⊢
    exact neg_eq_self.mp he.symm
  have hz (χ : Fin 0 → Bool) (β : Fin 2 → Bool × Bool) (a : Fin 2 ⊕ Fin 0) :
      referencePlanar_widthOrderedCoefficient (r := 1) w χ β h n a = 0 := by
    have hχ : χ = Fin.elim0 := Subsingleton.elim _ _
    subst χ
    unfold referencePlanar_widthOrderedCoefficient
    apply smul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro s _
    have hd : referencePlanar_widthSelectedDensity w Fin.elim0 s a h n = 0 := by
      funext x
      simp only [referencePlanar_widthSelectedDensity,
        firstOrderQuadratic_bandLogDensity_zero s a _ hzero x, mul_zero, Pi.zero_apply]
    simp only [referencePlanar_widthSelectedLog, hd, withDensityᵥ_zero, VectorMeasure.map_zero]
  unfold referencePlanar_widthCoefficient referenceUV_symmetrizeCoefficient
  simp only [hz, VectorMeasure.map_zero, smul_zero, Finset.sum_const_zero]

/-- Both UV-removed first-order quadratic coefficients vanish on the actual
measure chart. This removes order one from every quadratic local readout,
including the slope, when the pinned cutoff limits have been constructed. -/
theorem referencePlanar_p115_firstOrderQuadratic_eq_zero_of_cutoffLimits
    (w L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (h : ℤ) (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin 0)
    (μP μT : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hP : Tendsto (fun N : ℕ => (μP - referencePlanar_widthCoefficient (r := 1)
      w Fin.elim0 α h N j).variation Set.univ) atTop (𝓝 0))
    (hT : Tendsto (fun N : ℕ => (μT - referenceUV_torusCoefficient (r := 1) L hL v
      Fin.elim0 α (h+N).toNat h N j).variation Set.univ) atTop (𝓝 0)) :
    μP = 0 ∧ μT = 0 := by
  have hM (N : ℕ) : h + (N : ℤ) ≤ ((h+N).toNat : ℕ) := Int.self_le_toNat _
  constructor
  · apply vectorMeasure_eq_zero_of_variation_univ_le_zero μP
    apply ge_of_tendsto hP
    filter_upwards with N
    rw [referencePlanar_p115_planarFirstOrderQuadratic_eq_zero, sub_zero]
  · apply vectorMeasure_eq_zero_of_variation_univ_le_zero μT
    apply ge_of_tendsto hT
    filter_upwards with N
    rw [referencePlanar_p115_torusFirstOrderQuadratic_eq_zero (hM := hM N), sub_zero]

end TiltedIsing.Impl.RG
