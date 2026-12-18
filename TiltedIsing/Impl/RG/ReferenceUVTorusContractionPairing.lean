-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
public import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellTwist
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusShellPoisson
import Mathlib.Tactic

/-! # Fourier pairing of one reference shell contraction

A shell on two lifted slots expands as a finite sum of
a phase in each of the incoming measures. The test may contain
collision diagonals through either measure.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

private theorem rawPhase_sub (L : ℝ) (k : ℤ × ℤ) (x y : ℝ × ℝ) :
    referenceDensityTorusRawFourierPhase L k (x-y) =
      referenceDensityTorusRawFourierPhase L k x -
        referenceDensityTorusRawFourierPhase L k y := by
  simp only [referenceDensityTorusRawFourierPhase, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

private theorem continuous_rawPhase (L : ℝ) (k : ℤ × ℤ) :
    Continuous (referenceDensityTorusRawFourierPhase L k) := by
  unfold referenceDensityTorusRawFourierPhase
  fun_prop

private theorem norm_exp_rawPhase (L : ℝ) (k : ℤ × ℤ) (x : ℝ × ℝ) :
    ‖Complex.exp (referenceDensityTorusRawFourierPhase L k x)‖ = 1 := by
  rw [Complex.norm_exp]
  simp [referenceDensityTorusRawFourierPhase, Complex.mul_re]

/-- Fourier factors of the finite shell evaluated on a displacement
between points in the common lift. -/
theorem referenceUV_torusShell_expansion (L : ℝ) (hL : 0 < L) (N : ℕ)
    (h : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    referenceDensityFiniteTorusShellKernel L hL N h ω (x-y) =
      ∑ k : ReferenceDensityRetainedMode L hL N,
        (((L : ℂ) ^ 2)⁻¹ * referenceDensityShellPropagator L h ω k.1 *
          Complex.exp (referenceDensityTorusRawFourierPhase L k.1 x)) *
        Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (-y)) := by
  unfold referenceDensityFiniteTorusShellKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [rawPhase_sub, sub_eq_add_neg]
  have hz : referenceDensityTorusRawFourierPhase L k.1 0 = 0 := by
    simp [referenceDensityTorusRawFourierPhase]
  have hn : referenceDensityTorusRawFourierPhase L k.1 (-y) =
      -referenceDensityTorusRawFourierPhase L k.1 y := by
    simpa [hz] using rawPhase_sub L k.1 0 y
  rw [← hn, Complex.exp_add]
  ring

/-- Pairing the shell contraction on a common lift equals the formal
mode contraction of the two incoming pairings. The test decomposes
as a product of the surviving-slot tests of each coefficient. -/
theorem referenceUV_torusShell_contract_pair_of_product
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (ω : Bool)
    (μ : VectorMeasure X ℂ) (ν : VectorMeasure Y ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (x₀ : X → ℝ × ℝ) (y₀ : Y → ℝ × ℝ) (hx : Measurable x₀) (hy : Measurable y₀)
    (keep : X × Y → Z) (hkeep : Measurable keep)
    (g : Z → ℝ) (hg : Measurable g) (R : ℝ) (hR : ∀ z, ‖g z‖ ≤ R)
    (a : X → ℝ) (b : Y → ℝ) (ha : Measurable a) (hb : Measurable b)
    (A D : ℝ) (hA : ∀ x, ‖a x‖ ≤ A) (hD : ∀ y, ‖b y‖ ≤ D)
    (ht : ∀ x y, g (keep (x,y)) = a x * b y) :
    let C := fun p : X × Y => referenceDensityFiniteTorusShellKernel L hL N h ω
      (x₀ p.1 - y₀ p.2)
    let d := fun k : ReferenceDensityRetainedMode L hL N =>
      ((L : ℂ) ^ 2)⁻¹ * referenceDensityShellPropagator L h ω k.1
    (∫ᵛ z, g z ∂•(referenceUV_contractCoefficients μ ν C keep)) =
      ∑ k : ReferenceDensityRetainedMode L hL N,
        (∫ᵛ x, (a x • (d k * Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (x₀ x))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) *
        (∫ᵛ y, (b y • Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (-y₀ y)))
          ∂[ContinuousLinearMap.mul ℝ ℂ; ν]) := by
  let d := fun k : ReferenceDensityRetainedMode L hL N =>
    ((L : ℂ) ^ 2)⁻¹ * referenceDensityShellPropagator L h ω k.1
  let F := fun (k : ReferenceDensityRetainedMode L hL N) (x : X) =>
    Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (x₀ x))
  let G := fun (k : ReferenceDensityRetainedMode L hL N) (y : Y) =>
    Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (-y₀ y))
  let C := fun p : X × Y => referenceDensityFiniteTorusShellKernel L hL N h ω (x₀ p.1 - y₀ p.2)
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hC (p : X × Y) : C p = ∑ k, (d k * F k p.1) * G k p.2 :=
    referenceUV_torusShell_expansion L hL N h ω _ _
  have hF (k) : Measurable (F k) := (Complex.continuous_exp.comp (continuous_rawPhase L k.1)).measurable.comp hx
  have hG (k) : Measurable (G k) := (Complex.continuous_exp.comp (continuous_rawPhase L k.1)).measurable.comp hy.neg
  have nF (k) (x) : ‖F k x‖ = 1 := norm_exp_rawPhase _ _ _
  have nG (k) (y) : ‖G k y‖ = 1 := norm_exp_rawPhase _ _ _
  have hCi : (μ.prod ν B).Integrable C := by
    rw [funext hC]
    apply VectorMeasure.Integrable.fun_finsetSum
    intro k _
    apply Integrable.of_bound
      ((((hF k).comp measurable_fst).const_mul (d k)).mul ((hG k).comp measurable_snd)).aestronglyMeasurable
      ‖d k‖
    filter_upwards [] with p
    change ‖(d k * F k p.1) * G k p.2‖ ≤ ‖d k‖
    simp [nF, nG]
  dsimp only
  refine referenceUV_contractCoefficients_pair_of_separated μ ν C hCi keep hkeep g hg R hR
    Finset.univ (fun k x => a x • (d k * F k x)) (fun k y => b y • G k y) ?_ ?_ ?_
  · intro k _
    apply Integrable.of_bound (ha.smul ((hF k).const_mul (d k))).aestronglyMeasurable (A * ‖d k‖)
    filter_upwards [] with x
    simpa [norm_smul, norm_mul, nF] using mul_le_mul_of_nonneg_right (hA x) (norm_nonneg (d k))
  · intro k _
    apply Integrable.of_bound (hb.smul (hG k)).aestronglyMeasurable D
    filter_upwards [] with y
    simpa [norm_smul, nG] using hD y
  · intro x y
    rw [hC, ht, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [Complex.real_smul, Complex.ofReal_mul]
    ring

/-- At fixed ambient cutoff the existing Fourier interaction loses
some nonzero even potential directions. Its formal log therefore
cannot by itself identify unrestricted spatial coefficient kernels. -/
theorem referenceUV_finiteInteraction_invisible_evenPotential
    (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ∃ vHat : (ℤ × ℤ) → ℂ, vHat ≠ 0 ∧ (∀ p, vHat (-p) = vHat p) ∧
      ∀ g, referenceDensityTorusInteraction L hL N g vHat = 0 := by
  classical
  let S := referenceDensityTorusDifferenceSet L hL N
  obtain ⟨p, hp⟩ := (S ∪ S.image (fun k => -k)).exists_notMem
  have hp₁ : p ∉ S := fun h => hp (Finset.mem_union_left _ h)
  have hp₂ : -p ∉ S := fun h =>
    hp (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨-p, h, neg_neg _⟩))
  let vHat : (ℤ × ℤ) → ℂ := fun k => if k = p ∨ k = -p then 1 else 0
  refine ⟨vHat, ?_, ?_, ?_⟩
  · intro h
    have hh := congrFun h p
    simp [vHat] at hh
  · intro k
    have h : -k = p ∨ -k = -p ↔ k = p ∨ k = -p := by
      simp [neg_eq_iff_eq_neg, or_comm]
    simp only [vHat, h]
  · intro g
    unfold referenceDensityTorusInteraction
    apply Finset.sum_eq_zero
    intro k hk
    have h₁ : k ≠ p := fun he => hp₁ (he ▸ hk)
    have h₂ : k ≠ -p := fun he => hp₂ (he ▸ hk)
    simp [vHat, h₁, h₂]

/-- Enlarging the Fourier probe carrier above the upper end of the
integrated band preserves the actual position coefficient measures.
This permits adding test modes without integrating any new modes. -/
theorem referenceUV_torusCoefficient_eq_of_ambient
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M M' : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (hM' : h + (n : ℤ) ≤ M') (j : Fin f ⊕ Fin q) :
      referenceUV_torusCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusCoefficient (r := r) L hL v χ α M' h n j := by
  have hband (ω : Bool) (x : ℝ × ℝ) :
      referenceUV_spatialBand L hL M h n ω x =
      referenceUV_spatialBand L hL M' h n ω x := by
    unfold referenceUV_spatialBand
    apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [referenceTorus_finiteShell_eq_reflected_image L hL M _ (by omega) ω,
      referenceTorus_finiteShell_eq_reflected_image L hL M' _ (by omega) ω]
  have hCov {p : ℕ} (c d : Fin p → Bool) (x y : Fin p → ℝ × ℝ) :
      referenceUV_torusOccurrenceCovariance L hL M h n c d x y =
      referenceUV_torusOccurrenceCovariance L hL M' h n c d x y := by
    ext i k
    simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hband]
  have hLog
      (a : ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
        (ℝ × ℝ) (Fin f ⊕ Fin q) (Fin (r+q))) :
      a.logDensity L hL M h n = a.logDensity L hL M' h n := by
    funext x
    unfold ReferenceUVSelectedCoefficient.logDensity
    rw [hCov]
  simp only [referenceUV_torusCoefficient, referenceUV_symmetrizeCoefficient,
    referenceUV_torusOrderedCoefficient, referenceUV_anchoredCoefficient,
    ReferenceUVSelectedCoefficient.anchoredLog, hLog]

end TiltedIsing.Impl.RG
