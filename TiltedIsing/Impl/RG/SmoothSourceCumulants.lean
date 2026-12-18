-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityGaussianLimit
public import TiltedIsing.Impl.RG.ReferenceDensitySchwartzTestClass
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Smooth-source comparison after the observation scale

§5.7.3 [`sec:height-gaussianity`]. A comparison uniform through the two
cutoff limits passes to the physical coefficient using D4.
-/

public section

open Filter MeasureTheory Set
open scoped Topology NNReal FourierTransform

namespace TiltedIsing.Impl.RG

/-- The momentum separation in §5.7.3 [`sec:height-gaussianity`]. A source supported
in the small momentum ball cannot close the carried mass momentum
modulo the reciprocal lattice. The signs of the quasi-particle momenta
may be included in `q`. -/
theorem smoothSource_massMomentum_ne_reciprocal
    {E : Type*} [SeminormedAddCommGroup E] (reciprocal : Set E)
    (carried q p : E) {gap : ℝ}
    (hgap : 0 < gap) (hsep : ∀ z ∈ reciprocal, gap ≤ ‖carried - z‖)
    (hq : ‖q‖ ≤ gap / 4) (hp : ‖p‖ ≤ gap / 4) :
    carried + q + p ∉ reciprocal := by
  intro hz
  have h := hsep _ hz
  have heq : carried - (carried + q + p) = -(q + p) := by abel
  rw [heq, norm_neg] at h
  linarith [norm_add_le q p]

/-- A fixed linear combination of the edge profiles, including the
reference density multipliers, retains the common Fourier support. -/
theorem smoothSource_fourier_support_sum_smul {ι : Type*}
    (s : Finset ι) (a : ι → ℂ)
    (F : ι → SchwartzMap ReferenceDensityGreenPlane ℂ)
    (annulus : Set ReferenceDensityGreenPlane)
    (hF : ∀ i ∈ s, tsupport (𝓕 (F i : ReferenceDensityGreenPlane → ℂ)) ⊆ annulus) :
    tsupport (𝓕 ((∑ i ∈ s, a i • F i : SchwartzMap ReferenceDensityGreenPlane ℂ) :
      ReferenceDensityGreenPlane → ℂ)) ⊆ annulus := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hZero : 𝓕 (0 : ReferenceDensityGreenPlane → ℂ) = 0 := by
      simpa only [FunLike.coe_zero, FourierTransform.fourier_zero] using
        (SchwartzMap.fourier_coe (0 : SchwartzMap ReferenceDensityGreenPlane ℂ)).symm
    rw [Finset.sum_empty, FunLike.coe_zero, hZero, tsupport_zero]
    exact empty_subset _
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have hs := ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
    have hcomb := referenceDensitySchwartzLinearCombination_fourier_support_subset
      (F i) (∑ j ∈ s, a j • F j) (a i) 1 0 0
    rw [SchwartzMap.compSubConstCLM_zero, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.id_apply, one_smul] at hcomb
    exact hcomb.trans (union_subset (hF i (Finset.mem_insert_self i s)) hs)

/-- The positive mass bound for one initial source block, §5.7.3 [`sec:height-gaussianity`]. The kernel `b` already contains the cell weights for
the relative coordinates. Repeated coordinates are allowed in `y`. -/
theorem smoothSourceBlockMass_le {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (w a : α → ℝ) (b : α → (ι → α) → ℝ) {B M : ℝ}
    (hw : ∀ x, 0 ≤ w x) (ha : ∀ x, 0 ≤ a x) (haM : ∀ x, a x ≤ M)
    (hb : ∀ x y, 0 ≤ b x y) (hbB : ∀ x, (∑ y, b x y) ≤ B) :
    (∑ x, w x * a x * (∑ y, b x y * ∏ i, a (y i))) ≤
      B * (∑ x, w x * a x) * M ^ Fintype.card ι := by
  classical
  have hprod (y : ι → α) : (∏ i, a (y i)) ≤ M ^ Fintype.card ι := by
    calc
      _ ≤ ∏ _ : ι, M :=
        Finset.prod_le_prod₀ (fun i _ => ha (y i)) (fun i _ => haM (y i))
      _ = _ := by simp
  have hinner (x : α) :
      (∑ y, b x y * ∏ i, a (y i)) ≤ B * M ^ Fintype.card ι := by
    have hM : 0 ≤ M := (ha x).trans (haM x)
    calc
      _ ≤ ∑ y, b x y * M ^ Fintype.card ι :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hprod y) (hb x y)
      _ = (∑ y, b x y) * M ^ Fintype.card ι := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hbB x) (pow_nonneg hM _)
  calc
    _ ≤ ∑ x, w x * a x * (B * M ^ Fintype.card ι) :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hinner x) (mul_nonneg (hw x) (ha x))
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Pay the polynomial marking multiplicity out of the reserved stem
decay in §5.7.3 [`sec:height-gaussianity`]. For the integrated-block comparison the
retained ratio is `q = 2^(-1/4)` and the reserve is `r = 2^(-1/2)`. -/
theorem smoothSourceIntegratedShell_of_markedBound
    {q r : ℝ} (hq : 0 ≤ q) (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A → ∀ Δ : ℕ → ℂ,
      (∀ ℓ : ℕ, ‖Δ ℓ‖ ≤ A * q ^ ℓ * ((1 + (ℓ : ℝ)) ^ 2 * r ^ ℓ)) →
      ∀ ℓ : ℕ, ‖Δ ℓ‖ ≤ C * A * q ^ ℓ := by
  have hr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr₀]
  let f (ℓ : ℕ) := (1 + (ℓ : ℝ)) ^ 2 * r ^ ℓ
  have hsum : Summable f := by
    have h2 := summable_pow_mul_geometric_of_norm_lt_one 2 hr
    have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hr
    have h0 := summable_geometric_of_lt_one hr₀ hr₁
    refine ((h2.add (h1.mul_left 2)).add h0).congr fun ℓ => ?_
    dsimp [f]
    ring
  have hf (ℓ : ℕ) : 0 ≤ f ℓ := by dsimp [f]; positivity
  refine ⟨∑' ℓ, f ℓ, tsum_nonneg hf, fun A hA Δ hΔ ℓ => (hΔ ℓ).trans ?_⟩
  calc
    _ ≤ A * q ^ ℓ * (∑' n, f n) :=
      mul_le_mul_of_nonneg_left (hsum.le_tsum ℓ (fun n _ => hf n)) (by positivity)
    _ = _ := by ring

/-- Sum the integrated-block estimate over all relative scales (§5.7.3 [`sec:height-gaussianity`]). The bound also gives absolute summability. -/
theorem smoothSourceIntegratedTail_of_shellBound (Δ : ℕ → ℂ) (A : ℝ)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hΔ : ∀ ℓ, ‖Δ ℓ‖ ≤ A * q ^ ℓ) :
    Summable (fun ℓ => ‖Δ ℓ‖) ∧ ‖∑' ℓ, Δ ℓ‖ ≤ A * (1 - q)⁻¹ := by
  have hMajor := (summable_geometric_of_lt_one hq₀ hq₁).mul_left A
  have hNorm := hMajor.of_nonneg_of_le (fun ℓ => norm_nonneg (Δ ℓ)) hΔ
  refine ⟨hNorm, (norm_tsum_le_tsum_norm hNorm).trans ?_⟩
  simpa only [tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁] using
    hNorm.tsum_le_tsum hΔ hMajor

/-- Sum the scalar comparison below the observation scale
(§5.7.3 [`sec:height-gaussianity`]), in dyadic coordinates with `2 ^ J ≤ 2k`.
The order-dependent geometric ratio is `2 ^ (d - b)`, where
`d = m - 2` and `b = 1/128` in the application. -/
theorem smoothSourceBelowObservation_of_shellBound
    (J : ℕ) {k d b A : ℝ} (hk : 0 < k) (hJ : ((2 : ℝ) ^ J) ≤ 2 * k)
    (hd : b < d) (hA : 0 ≤ A) (Δ : ℕ → ℂ)
    (hΔ : ∀ j < J, ‖Δ j‖ ≤ A * k ^ (-d) * ((2 : ℝ) ^ (d - b)) ^ j) :
    ‖∑ j ∈ Finset.range J, Δ j‖ ≤
      (A * (2 : ℝ) ^ (d - b) / ((2 : ℝ) ^ (d - b) - 1)) * k ^ (-b) := by
  let q : ℝ := (2 : ℝ) ^ (d - b)
  have hq : 1 < q := by
    dsimp [q]
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (sub_pos.mpr hd)
  have hpow : q ^ J ≤ q * k ^ (d - b) := by
    rw [show q ^ J = ((2 : ℝ) ^ J) ^ (d - b) by
      change ((2 : ℝ) ^ (d - b)) ^ J = ((2 : ℝ) ^ J) ^ (d - b)
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm,
        Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]]
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hk.le]
    exact Real.rpow_le_rpow (by positivity) hJ (sub_nonneg.mpr hd.le)
  calc
    ‖∑ j ∈ Finset.range J, Δ j‖ ≤ ∑ j ∈ Finset.range J, ‖Δ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.range J, A * k ^ (-d) * q ^ j :=
      Finset.sum_le_sum fun j hj => hΔ j (Finset.mem_range.mp hj)
    _ = A * k ^ (-d) * ((q ^ J - 1) / (q - 1)) := by
      rw [← Finset.mul_sum, geom_sum_eq hq.ne']
    _ ≤ A * k ^ (-d) * ((q * k ^ (d - b)) / (q - 1)) := by
      gcongr
      linarith
    _ = _ := by
      have hprod : k ^ (-d) * k ^ (d - b) = k ^ (-b) := by
        rw [← Real.rpow_add hk]
        congr 1
        ring
      change A * k ^ (-d) * ((q * k ^ (d - b)) / (q - 1)) =
        (A * q / (q - 1)) * k ^ (-b)
      rw [← hprod]
      ring

/-- Assemble the UV, pre-observation and post-observation differences
at a single pair of cutoffs. Every constant is independent of the
cutoffs and of `k`, provided the input shell bounds are uniform. -/
theorem smoothSourceComparison_of_observationBounds
    (J : ℕ) {k d b Auv Alo Ahi q : ℝ} (hk : 1 ≤ k)
    (hJ₁ : k ≤ (2 : ℝ) ^ J) (hJ₂ : ((2 : ℝ) ^ J) ≤ 2 * k)
    (hb : 0 ≤ b) (hd : b < d) (hlo : 0 ≤ Alo) (hhi : 0 ≤ Ahi) (huv : 0 ≤ Auv)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (UV : ℂ) (low high : ℕ → ℂ)
    (hUV : ‖UV‖ ≤ Auv * k ^ (-d))
    (hLow : ∀ j < J, ‖low j‖ ≤ Alo * k ^ (-d) * ((2 : ℝ) ^ (d - b)) ^ j)
    (hHigh : ∀ ℓ, ‖high ℓ‖ ≤ Ahi * (((2 : ℝ) ^ J) ^ (-b)) * q ^ ℓ) :
    ‖UV + (∑ j ∈ Finset.range J, low j) + (∑' ℓ, high ℓ)‖ ≤
      (Auv + Alo * (2 : ℝ) ^ (d - b) / ((2 : ℝ) ^ (d - b) - 1) +
        Ahi * (1 - q)⁻¹) * k ^ (-b) := by
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hUV' : ‖UV‖ ≤ Auv * k ^ (-b) :=
    hUV.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hk (neg_le_neg hd.le)) huv)
  have hLow' := smoothSourceBelowObservation_of_shellBound J hk₀ hJ₂ hd hlo low hLow
  have hHigh' : ‖∑' ℓ, high ℓ‖ ≤ Ahi * (1 - q)⁻¹ * k ^ (-b) := by
    refine (smoothSourceIntegratedTail_of_shellBound high _ hq₀ hq₁ hHigh).2.trans ?_
    have h := Real.rpow_le_rpow_of_nonpos hk₀ hJ₁ (neg_nonpos.mpr hb)
    calc
      _ ≤ (Ahi * k ^ (-b)) * (1 - q)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hhi) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (‖UV‖ + ‖∑ j ∈ Finset.range J, low j‖) + ‖∑' ℓ, high ℓ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [add_mul, add_mul]
      exact add_le_add (add_le_add hUV' hLow') hHigh'

/-- Pass the coefficient comparison through the cutoff order using
the contact-inclusive annular pairing. The two eventual quantifiers
allow the UV start of the comparison to depend on volume. -/
theorem smoothSourceCoefficient_norm_le_of_cutoffComparison_of_pairwiseVariation
    {m : ℕ} (hm : 3 ≤ m) (v : SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hv : ∀ x, v (-x) = v x)
    (J : Fin m → Bool → SchwartzMap ReferenceDensityGreenPlane ℂ)
    (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceDensityGreenPlane → ℂ)))
    (haway : ∀ i ω, (0 : ReferenceDensityGreenPlane) ∉
      tsupport (𝓕 (J i ω : ReferenceDensityGreenPlane → ℂ)))
    (R : ℝ≥0) (hR : 0 < R)
    (g : ℂ) (hg : g ∈ Metric.ball (0 : ℂ) R)
    (physical : Ici (1 : ℝ) → ℂ) (coefficient : ℂ)
    (hPhysical : Tendsto physical atTop (𝓝 coefficient)) (error : ℝ) :
    let h (L : Ici (1 : ℝ)) := referenceDensityTorusIRScaleIndex L.val - 1
    let K (L : Ici (1 : ℝ)) (n : ℕ) := (h L + (n : ℤ)).toNat
    let V (L : Ici (1 : ℝ)) := referenceDensitySchwartzTorusPotential L.val v
    let μ (L : Ici (1 : ℝ)) (ψ : Fin m → Bool) (a : Fin m) n r :=
      referenceUV_torusCoefficient (r := r) L.val (zero_lt_one.trans_le L.property) (V L) ψ
        (Fin.elim0 : Fin 0 → Bool × Bool) (K L n) (h L) n (Sum.inr a)
    let F (L : Ici (1 : ℝ)) (n : ℕ) (g : ℂ) :=
      ∑' r, referenceDensityTorusPolarizedCoefficient L.val (zero_lt_one.trans_le L.property) n
        (referenceDensitySourceFourierSample L.val v)
        (fun i => referenceDensitySchwartzChiralSource L.val (zero_lt_one.trans_le L.property) (J i) (hcompact i))
        r * g^r
    (∀ L : Ici (1 : ℝ), ∃ A θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      (∀ ψ a n r, (μ L ψ a n r).variation.real univ * (R : ℝ)^r ≤ A) ∧
      (∀ ψ a n n' r, n ≤ n' →
        (μ L ψ a n' r - μ L ψ a n r).variation.real univ * (R : ℝ)^r ≤ A * θ^n)) →
    (∀ᶠ L : Ici (1 : ℝ) in atTop, ∀ᶠ n : ℕ in atTop,
      ‖physical L - F L n g‖ ≤ error) →
    ‖coefficient‖ ≤ error := by
  intro h K V μ F estimates comparison
  have hD4 := referenceDensityHigherSchwartzPairing_nested_tendsto_zero_of_pairwiseVariation
    hm v hv J hcompact haway R hR estimates
  have hUV (L : Ici (1 : ℝ)) : Tendsto (fun n => F L n g) atTop (𝓝 0) :=
    (hD4.1 L).tendsto_at hg
  have hAtVolume : ∀ᶠ L : Ici (1 : ℝ) in atTop, ‖physical L‖ ≤ error := by
    filter_upwards [comparison] with L hL
    have hConst : Tendsto (fun _ : ℕ => physical L) atTop (𝓝 (physical L)) :=
      tendsto_const_nhds
    have hLimit := (hConst.sub (hUV L)).norm
    simpa only [sub_zero] using le_of_tendsto hLimit hL
  exact le_of_tendsto hPhysical.norm hAtVolume

end TiltedIsing.Impl.RG
