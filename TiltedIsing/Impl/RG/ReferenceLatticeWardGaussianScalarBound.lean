-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianSobolev
import TiltedIsing.Impl.RG.ReferenceLatticeChiralCubicEstimate
import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianExponentialBound
import TiltedIsing.Impl.RG.ReferenceLatticeArbitraryTraceDilation
import Mathlib.Tactic

/-! # A cutoff-uniform scalar Ward bound from the chiral determinant estimate -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The source cost of the two chiralities, in integral Fourier normalization.
This uses the full finite source, so the cost is independent of the fermion cutoff. -/
@[expose] noncomputable def referenceLatticeWardSourceCost
    (B : Matrix (Fin 2) (Fin 2) ℝ) (J : ReferenceDensityTorusSource) : ℝ :=
  (∑ p ∈ J.image (fun j => j.momentum), referenceLatticeWardSobolevWeight B p *
    (‖referenceLatticeWardSourceCoefficient J true p‖ ^ 2 +
      ‖referenceLatticeWardSourceCoefficient J false p‖ ^ 2)) / referenceLatticeVolume B

private noncomputable def referenceLatticeWardProjectSource (D : ReferenceLatticeCarrierDatum)
    (A : (ℤ × ℤ) → ℂ) : (ℤ × ℤ) →₀ ℂ :=
  Finsupp.onFinset (referenceLatticeCarrierDifferenceSet D)
    (fun p => if p ∈ referenceLatticeCarrierDifferenceSet D then A p / D.volume else 0)
    (fun p h => by by_contra hp; exact h (ite_eq_right hp))

private theorem referenceLatticeWardProjectSource_chiralPartition
    (D : ReferenceLatticeCarrierDatum) (ω : Bool) (A : (ℤ × ℤ) → ℂ) :
    referenceLatticeCarrierChiralPartition D ω A =
      referenceLatticeCarrierChiralPartition D ω
        (fun p => D.volume * referenceLatticeWardProjectSource D A p) := by
  rw [referenceLatticeCarrierChiralPartition_eq_det, referenceLatticeCarrierChiralPartition_eq_det]
  have hM : referenceLatticeCarrierMultiplicationMatrix D A =
      referenceLatticeCarrierMultiplicationMatrix D (fun p => D.volume *
        referenceLatticeWardProjectSource D A p) := by
    ext i j
    let k := referenceLatticeCarrierEnumeration D i
    let l := referenceLatticeCarrierEnumeration D j
    have h : k.val - l.val ∈ referenceLatticeCarrierDifferenceSet D :=
      Finset.mem_image.mpr ⟨(k, l), Finset.mem_univ _, rfl⟩
    change D.densityNorm * A (k.val - l.val) =
      D.densityNorm * (D.volume * referenceLatticeWardProjectSource D A (k.val - l.val))
    simp only [referenceLatticeWardProjectSource, Finsupp.onFinset_apply, ite_eq_left h]
    exact congrArg (D.densityNorm * ·) (mul_div_cancel₀ _ D.volume_ne_zero).symm
  rw [hM]

private theorem referenceLatticeWardProjectSource_h2_eq (D : ReferenceLatticeCarrierDatum)
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hV : 0 < referenceLatticeVolume B)
    (hD : D.volume = (referenceLatticeVolume B : ℂ)) (A : (ℤ × ℤ) → ℂ) :
    referenceLatticeSourceH2Sq B (referenceLatticeWardProjectSource D A) =
      (∑ p ∈ referenceLatticeCarrierDifferenceSet D, referenceLatticeWardSobolevWeight B p *
        ‖A p‖ ^ 2) / referenceLatticeVolume B := by
  unfold referenceLatticeSourceH2Sq
  have hsub : (referenceLatticeWardProjectSource D A).support ⊆
      referenceLatticeCarrierDifferenceSet D := Finsupp.support_onFinset_subset
  rw [Finsupp.sum_of_support_subset _ hsub _ (fun _ _ => by simp)]
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  simp only [referenceLatticeWardProjectSource, Finsupp.onFinset_apply, ite_eq_left hp, hD, norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hV, div_pow, referenceLatticeWardSobolevWeight]
  field_simp

private theorem referenceLatticeWardSourceCost_restrict_le
    (D : ReferenceLatticeCarrierDatum) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hV : 0 < referenceLatticeVolume B) (J : ReferenceDensityTorusSource) :
    (∑ p ∈ referenceLatticeCarrierDifferenceSet D, referenceLatticeWardSobolevWeight B p *
        (‖referenceLatticeWardSourceCoefficient J true p‖ ^ 2 +
          ‖referenceLatticeWardSourceCoefficient J false p‖ ^ 2)) / referenceLatticeVolume B ≤
      referenceLatticeWardSourceCost B J := by
  let f := fun p => referenceLatticeWardSobolevWeight B p *
    (‖referenceLatticeWardSourceCoefficient J true p‖ ^ 2 +
      ‖referenceLatticeWardSourceCoefficient J false p‖ ^ 2)
  apply div_le_div_of_nonneg_right _ hV.le
  calc
    ∑ p ∈ referenceLatticeCarrierDifferenceSet D, f p =
        ∑ p ∈ referenceLatticeCarrierDifferenceSet D ∩ J.image (fun j => j.momentum), f p := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun p hp hnot => ?_
      have hn : p ∉ J.image (fun j => j.momentum) :=
        fun hj => hnot (Finset.mem_inter.mpr ⟨hp, hj⟩)
      have hz (ω : Bool) : referenceLatticeWardSourceCoefficient J ω p = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        have hjp : j.momentum ≠ p := fun hm => hn (Finset.mem_image.mpr ⟨j, hj, hm⟩)
        simp [hjp]
      simp [f, hz]
    _ ≤ ∑ p ∈ J.image (fun j => j.momentum), f p :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun p _ _ => by
        dsimp [f, referenceLatticeWardSobolevWeight]
        positivity

private theorem referenceLatticeWard_norm_add_sq_le (z w : ℂ) :
    ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  have h := pow_le_pow_left₀ (norm_nonneg (z + w)) (norm_add_le z w) 2
  nlinarith [sq_nonneg (‖z‖ - ‖w‖)]

/-- The scalar generating function has a common bare-coupling disc for all unit physical shifts
and periods in the compact shape family. Its prefactor uses the full periodic Gaussian covariance
trace at the fixed torus, which is independent of the cutoff. -/
theorem referenceLatticeWardGeneratingPolynomial_norm_le_of_covarianceBound
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1)
    (Q : ℝ) (hQ : 0 < Q) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ S ∈ K, ∀ V : ℝ, 1 ≤ V →
    let B := Real.sqrt V • S
    ∀ (hB : B.det ≠ 0) (s : ℤ × ℤ → ℝ), (∀ p, 0 ≤ s p) →
    let w := fun p => referenceLatticeWardSobolevWeight B p * s p
    (∀ p, w p ≤ Q) → Summable w →
    ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ → ∀ J : ReferenceDensityTorusSource,
      ‖referenceLatticeTorusPartition χ B hB N g (fun p => (s p : ℂ)) J‖ ≤
      Real.exp (2 * C * referenceLatticeWardSourceCost B J + 2 * C * V +
        8 * C * γ * ∑' p, w p) := by
  obtain ⟨C, hC, hdet⟩ := referenceLatticeChiralPartition_le_exp_H2 χ K hK hvol
  let γ : ℝ := (8 * (C + 1) * Q)⁻¹
  have hγ : 0 < γ := by dsimp [γ]; positivity
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro S hS V hV B hB s hs w hwQ hsum N g hg J
  have hv : 0 < V := by linarith
  have hVB : referenceLatticeVolume B = V := referenceLatticeVolume_sqrt_area S (hvol S hS) V hv.le
  have hvB : 0 < referenceLatticeVolume B := hVB.symm ▸ hv
  let D := referenceLatticeDatum χ B hB N
  have hw (p : ℤ × ℤ) : 0 ≤ w p := mul_nonneg (sq_nonneg _) (hs p)
  obtain ⟨α, rfl⟩ := IsAlgClosed.exists_pow_nat_eq g zero_lt_two
  let p := fun i => (referenceLatticeWardDifferenceEnumeration D i).val
  let t (i : ReferenceLatticeWardGaussianCoordinate D) : ℝ :=
    i.elim (fun j => 2 * C * ‖α ^ 2‖ * w (p j)) (fun j => 2 * C * ‖α ^ 2‖ * w (p j))
  let E := fun x : ReferenceLatticeWardGaussianCoordinate D → ℝ =>
    ∑ i, w (p i) / 2 * (x (.inl i) ^ 2 + x (.inr i) ^ 2)
  have ht₀ (i : ReferenceLatticeWardGaussianCoordinate D) : 0 ≤ t i := by
    cases i <;> exact mul_nonneg (by positivity) (hw _)
  have ht₁ (i : ReferenceLatticeWardGaussianCoordinate D) : t i ≤ 1 / 4 := by
    cases i <;>
      change 2 * C * ‖α ^ 2‖ * w (p _) ≤ _
    all_goals
      calc
        _ ≤ 2 * C * γ * Q :=
          mul_le_mul (mul_le_mul_of_nonneg_left hg.le (by positivity)) (hwQ _) (hw _) (by positivity)
        _ ≤ _ := by dsimp [γ]; field_simp; linarith
  have hE (x : ReferenceLatticeWardGaussianCoordinate D → ℝ) :
      4 * C * ‖α ^ 2‖ * E x = ∑ i, t i * x i ^ 2 := by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    dsimp [E, t]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  let A := fun x ω p => -(referenceLatticeWardSourceCoefficient J ω p +
    α * referenceLatticeWardAuxiliaryCoefficient D V s x ω p)
  let f := fun x => referenceLatticeCarrierChiralPartition D true (A x true) *
    referenceLatticeCarrierChiralPartition D false (A x false)
  let c := 2 * C * referenceLatticeWardSourceCost B J + 2 * C * V
  have hgauss := referenceLatticeCarrierPartition_eq_gaussian_chiralDeterminants
    D V hv.le (congrArg Complex.ofReal hVB) s hs α J
  have hcost (x : ReferenceLatticeWardGaussianCoordinate D → ℝ) :
      referenceLatticeSourceH2Sq B (referenceLatticeWardProjectSource D (A x true)) +
        referenceLatticeSourceH2Sq B (referenceLatticeWardProjectSource D (A x false)) ≤
      2 * referenceLatticeWardSourceCost B J + 4 * ‖α ^ 2‖ * E x := by
    let H := referenceLatticeWardSobolevWeight B
    let U := referenceLatticeWardAuxiliaryCoefficient D V s x
    let T := referenceLatticeWardSourceCoefficient J
    have haux (ω : Bool) :
        (∑ p ∈ referenceLatticeCarrierDifferenceSet D, H p * ‖U ω p‖ ^ 2) /
          referenceLatticeVolume B = E x := by
      rw [hVB]
      exact referenceLatticeWardAuxiliary_sobolevCost_eq D B V hv s hs x ω
    have hcost₀ (ω : Bool) :
        referenceLatticeSourceH2Sq B (referenceLatticeWardProjectSource D (A x ω)) ≤
          2 * ((∑ p ∈ referenceLatticeCarrierDifferenceSet D, H p * ‖T ω p‖ ^ 2) /
            referenceLatticeVolume B) + 2 * ‖α ^ 2‖ * E x := by
      rw [referenceLatticeWardProjectSource_h2_eq D B hvB rfl, ← haux ω]
      simp only [← mul_div_assoc, ← add_div]
      apply div_le_div_of_nonneg_right _ hvB.le
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, A, norm_neg, norm_pow]
      apply Finset.sum_le_sum
      intro q _
      simp only [← mul_assoc]
      calc
        _ ≤ H q * (2 * (‖T ω q‖ ^ 2 + ‖α * U ω q‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (referenceLatticeWard_norm_add_sq_le _ _) (sq_nonneg _)
        _ = _ := by rw [norm_mul, mul_pow]; ring
    have hJ := referenceLatticeWardSourceCost_restrict_le D B hvB J
    simp only [mul_add, Finset.sum_add_distrib, add_div] at hJ
    nlinarith [hcost₀ true, hcost₀ false]
  have hpoint (x : ReferenceLatticeWardGaussianCoordinate D → ℝ) :
      ‖f x‖ ≤ Real.exp c * Real.exp (∑ i, t i * x i ^ 2) := by
    have hω (ω : Bool) := hdet S hS V hV hB N ω (referenceLatticeWardProjectSource D (A x ω))
    have hω' (ω : Bool) :
        ‖referenceLatticeCarrierChiralPartition D ω (A x ω)‖ ≤
          Real.exp (C * referenceLatticeSourceH2Sq B (referenceLatticeWardProjectSource D (A x ω)) +
            C * V) := by
      rw [referenceLatticeWardProjectSource_chiralPartition]
      have hD : D.volume = (V : ℂ) := congrArg Complex.ofReal hVB
      rw [hD]
      exact hω ω
    dsimp only [f]
    rw [norm_mul, ← Real.exp_add, ← hE x]
    refine (mul_le_mul (hω' true) (hω' false) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [c]; nlinarith [mul_le_mul_of_nonneg_left (hcost x) hC])
  have hExp := referenceLatticeWardGaussian_integral_exp_weighted_sq_le t ht₀ ht₁
  dsimp only at hExp
  have htSum : 2 * ∑ i, t i ≤ 8 * C * γ * ∑' q, w q := by
    rw [Fintype.sum_sum_type]
    simp only [t, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum]
    have htrace : ∑ i, w (p i) ≤ ∑' q, w q := by
      rw [(referenceLatticeWardDifferenceEnumeration D).sum_comp (fun q => w q.val)]
      have hr := Finset.sum_subtype (p := (· ∈ referenceLatticeCarrierDifferenceSet D))
        (F := inferInstanceAs (Fintype (ReferenceLatticeWardDifference D)))
        (referenceLatticeCarrierDifferenceSet D) (fun _ => Iff.rfl) w
      rw [← hr]
      exact hsum.sum_le_tsum _ (fun q _ => hw q)
    have htrace0 : 0 ≤ ∑ i, w (p i) := Finset.sum_nonneg fun i _ => hw _
    have htemp : ‖α ^ 2‖ * (∑ i, w (p i)) ≤ γ * ∑' q, w q :=
      mul_le_mul hg.le htrace htrace0 hγ.le
    nlinarith [mul_le_mul_of_nonneg_left htemp hC]
  change ‖referenceLatticeCarrierPartition D (α ^ 2) (fun p => (s p : ℂ)) J‖ ≤ _
  rw [hgauss.2]
  calc
    _ ≤ ∫ x, ‖f x‖ ∂referenceLatticeWardGaussianMeasure _ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, Real.exp c * Real.exp (∑ i, t i * x i ^ 2) ∂referenceLatticeWardGaussianMeasure _ :=
      integral_mono hgauss.1.norm (hExp.1.const_mul _) hpoint
    _ ≤ _ := by
      rw [integral_const_mul]
      refine (mul_le_mul_of_nonneg_left hExp.2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (add_le_add_right htSum c)

/-- Scalar bound for the unit-width Gaussian with a physical shift of length at most one. -/
theorem referenceLatticeWardGeneratingPolynomial_norm_le_of_unitShift
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hvol : ∀ S ∈ K, referenceLatticeVolume S = 1) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ S ∈ K, ∀ V : ℝ, 1 ≤ V →
    let B := Real.sqrt V • S
    ∀ (hB : B.det ≠ 0) (a : ℝ × ℝ), a.1 ^ 2 + a.2 ^ 2 ≤ 1 →
    let w := fun p => referenceLatticeWardSobolevWeight B p *
      referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B p)
    ∀ (N : ℕ) (g : ℂ), ‖g‖ < γ → ∀ J : ReferenceDensityTorusSource,
      ‖referenceLatticeTorusPartition χ B hB N g
        (fun p => (referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B p) : ℂ)) J‖ ≤
      Real.exp (2 * C * referenceLatticeWardSourceCost B J + 2 * C * V +
        8 * C * γ * ∑' p, w p) := by
  let Q : ℝ := 1024 * Real.exp 2
  obtain ⟨C, γ, hC, hγ, h⟩ :=
    referenceLatticeWardGeneratingPolynomial_norm_le_of_covarianceBound χ K hK hvol Q
      (by dsimp [Q]; positivity)
  refine ⟨C, γ, hC, hγ, ?_⟩
  intro S hS V hV B hB a ha w
  let s := fun p => referenceLatticeWardGaussianWeight a (referenceLatticePeriodicMomentum B p)
  refine h S hS V hV hB s (fun _ => (Real.exp_pos _).le) (fun p => ?_)
    (referenceLatticeWardGaussianSobolevWeight_summable B hB a)
  refine (referenceLatticeWardGaussianSobolevWeight_le B a p).trans ?_
  have he : Real.exp (-(momentumNorm (referenceLatticePeriodicMomentum B p)) ^ 2 / 16) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (momentumNorm (referenceLatticePeriodicMomentum B p))])
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))

end TiltedIsing.Impl.RG
