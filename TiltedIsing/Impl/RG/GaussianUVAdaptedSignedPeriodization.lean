-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVAdaptedPeriodization
public import TiltedIsing.Impl.RG.ReferenceLatticeUVSchwartzPoisson
public import TiltedIsing.Impl.RG.ReferenceLatticeShellPoisson
public import TiltedIsing.Impl.RG.ReferenceUVPoissonScale
import Mathlib.Tactic

/-! # Antiperiodic adapted-cell periodization for the UV shell -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Pointwise Topology SchwartzMap

/-- The signed image sum on the centered cell in scaled chart coordinates. -/
noncomputable def packet8GaussianUVAdaptedSignedPeriodization
    (D : AdaptedInfraredCutoffData) (L : ℝ) (j : ℕ) (θ : ℝ)
    (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ × ℤ,
    referenceDensityTorusImageSign n *
      shellInverseFourierInterpolation
        (packet8GaussianPartialShellMultiplier D j θ chirality)
        (x + packet8UVTorusSize D L • packet8GaussianUVIntVector n)

private theorem packet8GaussianUVSignedCenteredCell_box
    {T : ℝ} (hT : 0 < T) {x : ℝ × ℝ}
    (hx : x ∈ packet8GaussianUVCenteredCell T hT) :
    x.1 ∈ Set.Ico (-(T / 2)) (T / 2) ∧
      x.2 ∈ Set.Ico (-(T / 2)) (T / 2) := by
  change x ∈ (referenceLatticeMatrixApply (packet8GaussianUVCellPeriodMatrix T)
    (-(1 / 2 : ℝ), -(1 / 2 : ℝ))) +ᵥ
      ZSpan.fundamentalDomain (packet8GaussianUVCellBasis T hT) at hx
  rcases Set.mem_vadd_set.mp hx with ⟨u, hu, rfl⟩
  change u ∈ ZSpan.fundamentalDomain (referenceLatticePeriodBasis
    (packet8GaussianUVCellPeriodMatrix T)
    (packet8GaussianUVCellPeriodMatrix_det_ne_zero hT)) at hu
  rw [← referenceLattice_period_cell_image (packet8GaussianUVCellPeriodMatrix T)
    (packet8GaussianUVCellPeriodMatrix_det_ne_zero hT)] at hu
  obtain ⟨v, hv, hvEq⟩ := (mem_image _ _ _).mp hu
  subst u
  have hv₁ := hv.1
  have hv₂ := hv.2
  simp only [packet8GaussianUVCellPeriodMatrix, referenceLatticeMatrixApply_smul_matrix,
    referenceLatticeMatrixApply_one] at hv₁ hv₂ ⊢
  simp only [vadd_eq_add, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at hv₁ hv₂ ⊢
  constructor <;> simp only [Set.mem_Ico] <;> constructor <;>
    nlinarith [hv₁.1, hv₁.2, hv₂.1, hv₂.2]

private theorem packet8GaussianUVSigned_coordinate_abs_le_image
    {T x : ℝ} (hT : 0 < T) (hx₀ : -(T / 2) ≤ x) (hx₁ : x < T / 2)
    (n : ℤ) : |x| ≤ |x + T * (n : ℝ)| := by
  have hxabs : |x| ≤ T / 2 := (abs_le).2 ⟨by linarith, le_of_lt hx₁⟩
  by_cases hn : 0 ≤ n
  · by_cases hn0 : n = 0
    · simp [hn0]
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (1 : ℤ) ≤ n by omega)
      have hy : T / 2 ≤ x + T * (n : ℝ) := by nlinarith
      rw [abs_of_nonneg (by linarith : 0 ≤ x + T * (n : ℝ))]
      exact hxabs.trans hy
  · have hn1 : (n : ℝ) ≤ -1 := by
      exact_mod_cast (show n ≤ (-1 : ℤ) by omega)
    have hy : x + T * (n : ℝ) ≤ -(T / 2) := by nlinarith
    rw [abs_of_nonpos (by linarith : x + T * (n : ℝ) ≤ 0)]
    have hxlo : -(T / 2) ≤ -|x| := by linarith
    linarith

private theorem packet8GaussianUVSignedCell_norm_min
    {T : ℝ} (hT : 0 < T) {x : ℝ × ℝ}
    (hx : x ∈ packet8GaussianUVCenteredCell T hT) (n : ℤ × ℤ) :
    momentumNorm x ≤ momentumNorm (x + T • packet8GaussianUVIntVector n) := by
  obtain ⟨hx₁, hx₂⟩ := packet8GaussianUVSignedCenteredCell_box hT hx
  have h₁ := packet8GaussianUVSigned_coordinate_abs_le_image hT hx₁.1 hx₁.2 n.1
  have h₂ := packet8GaussianUVSigned_coordinate_abs_le_image hT hx₂.1 hx₂.2 n.2
  have hs₁ : x.1 ^ 2 ≤ (x.1 + T * (n.1 : ℝ)) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg x.1)
      (abs_nonneg (x.1 + T * (n.1 : ℝ)))).mpr h₁
    simpa only [sq_abs] using h
  have hs₂ : x.2 ^ 2 ≤ (x.2 + T * (n.2 : ℝ)) ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg x.2)
      (abs_nonneg (x.2 + T * (n.2 : ℝ)))).mpr h₂
    simpa only [sq_abs] using h
  unfold momentumNorm
  apply Real.sqrt_le_sqrt
  simpa [packet8GaussianUVIntVector, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] using add_le_add hs₁ hs₂

private theorem packet8GaussianUVSignedCell_lintegral_unfold
    (T : ℝ) (hT : 0 < T) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in packet8GaussianUVCenteredCell T hT,
      ∑' n : ℤ × ℤ, f (x + T • packet8GaussianUVIntVector n)) = ∫⁻ x, f x := by
  let B := packet8GaussianUVCellPeriodMatrix T
  let H := referenceLatticePeriodSubgroup B
  let basis := packet8GaussianUVCellBasis T hT
  let center := referenceLatticeMatrixApply B (-(1 / 2 : ℝ), -(1 / 2 : ℝ))
  have hfund : IsAddFundamentalDomain H (ZSpan.fundamentalDomain basis)
      (volume : Measure (ℝ × ℝ)) :=
    referenceLatticePeriod_isAddFundamentalDomain B
      (packet8GaussianUVCellPeriodMatrix_det_ne_zero hT)
  have hcenter : IsAddFundamentalDomain H
      (center +ᵥ ZSpan.fundamentalDomain basis) (volume : Measure (ℝ × ℝ)) :=
    hfund.vadd_of_comm center
  let e : (ℤ × ℤ) ≃ H :=
    Equiv.ofBijective
      (fun n => ⟨referenceLatticePeriodHom B n, ⟨n, rfl⟩⟩)
      ⟨fun m n h => referenceLatticePeriodHom_injective B
          (packet8GaussianUVCellPeriodMatrix_det_ne_zero hT)
          (congrArg Subtype.val h),
        fun x => by
          obtain ⟨n, hn⟩ := x.property
          exact ⟨n, Subtype.ext hn⟩⟩
  letI : Countable H := e.surjective.countable
  have hunfold := hcenter.lintegral_eq_tsum'' f
  have hunfold' : ∫⁻ x, f x =
      ∑' γ : H, ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
        f (γ.val +ᵥ x) := hunfold
  have hreindex :
      (∑' γ : H, ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
        f (γ.val +ᵥ x)) =
      ∑' n : ℤ × ℤ, ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
        f (referenceLatticePeriodHom B n +ᵥ x) := by
    calc
      _ = ∑' n : ℤ × ℤ,
          ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
            f ((e n).val +ᵥ x) :=
        (e.tsum_eq (fun γ : H => ∫⁻ x in center +ᵥ
          ZSpan.fundamentalDomain basis, f (γ.val +ᵥ x))).symm
      _ = _ := by
        apply tsum_congr
        intro n
        congr 1
  rw [show packet8GaussianUVCenteredCell T hT =
      center +ᵥ ZSpan.fundamentalDomain basis from rfl]
  calc
    _ = ∑' n : ℤ × ℤ, ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
          f (x + T • packet8GaussianUVIntVector n) := by
      exact lintegral_tsum (f := fun n x =>
        f (x + T • packet8GaussianUVIntVector n))
        (fun n => (hf.comp (continuous_id.add_const _).measurable).aemeasurable)
    _ = ∑' n : ℤ × ℤ, ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
          f (referenceLatticePeriodHom B n +ᵥ x) := by
      apply tsum_congr
      intro n
      congr 1
      funext x
      simp [B, packet8GaussianUVCellPeriodMatrix, referenceLatticePeriodHom,
        referenceLatticeMatrixApply, packet8GaussianUVIntVector, add_comm, vadd_eq_add]
    _ = ∑' γ : H, ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
          f (γ.val +ᵥ x) := hreindex.symm
    _ = ∫⁻ x, f x := hunfold'.symm

private theorem packet8GaussianUVSigned_weight_le
    (κ : ℝ) (hκ : 0 < κ) (x : ℝ × ℝ) :
    (1 + momentumNorm x) ^ 2 * Real.exp
        (2 * (Real.rpow 2 (-(1 / 4 : ℝ)) * κ) * Real.sqrt (momentumNorm x)) ≤
      2 * ((1 + ‖x‖) ^ 2 * Real.exp (2 * κ * Real.sqrt ‖x‖)) := by
  have hprod := momentumNorm_le_sqrt_two_mul_productNorm x
  have hn : 0 ≤ momentumNorm x := momentumNorm_nonneg x
  have hp : 0 ≤ ‖x‖ := norm_nonneg x
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  have hs2one : 1 ≤ Real.sqrt 2 := by
    have hs0 := Real.sqrt_nonneg (2 : ℝ)
    have hsSq := Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)
    nlinarith
  have hpoly : (1 + momentumNorm x) ^ 2 ≤ 2 * (1 + ‖x‖) ^ 2 := by
    have hlin : 1 + momentumNorm x ≤ Real.sqrt 2 * (1 + ‖x‖) := by
      nlinarith
    calc
      (1 + momentumNorm x) ^ 2 ≤ (Real.sqrt 2 * (1 + ‖x‖)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlin 2
      _ = 2 * (1 + ‖x‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ (2 : ℝ) by norm_num)]
  have hroot : Real.sqrt (momentumNorm x) ≤
      Real.sqrt (Real.sqrt 2) * Real.sqrt ‖x‖ := by
    calc
      Real.sqrt (momentumNorm x) ≤ Real.sqrt (Real.sqrt 2 * ‖x‖) :=
        Real.sqrt_le_sqrt hprod
      _ = Real.sqrt (Real.sqrt 2) * Real.sqrt ‖x‖ := by
        rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
  have hcoef : Real.rpow 2 (-(1 / 4 : ℝ)) * Real.sqrt (Real.sqrt 2) = 1 := by
    have hroot : Real.sqrt (Real.sqrt 2) = Real.rpow 2 (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [hroot]
    calc
      Real.rpow 2 (-(1 / 4 : ℝ)) * Real.rpow 2 (1 / 4 : ℝ) =
          Real.rpow 2 (-(1 / 4 : ℝ) + 1 / 4) :=
        (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
      _ = 1 := by norm_num
  have hexp : Real.exp
      (2 * (Real.rpow 2 (-(1 / 4 : ℝ)) * κ) * Real.sqrt (momentumNorm x)) ≤
      Real.exp (2 * κ * Real.sqrt ‖x‖) := by
    apply Real.exp_le_exp.mpr
    have hscaledRoot : Real.rpow 2 (-(1 / 4 : ℝ)) *
        Real.sqrt (momentumNorm x) ≤ Real.sqrt ‖x‖ := by
      calc
        _ ≤ Real.rpow 2 (-(1 / 4 : ℝ)) *
            (Real.sqrt (Real.sqrt 2) * Real.sqrt ‖x‖) :=
          mul_le_mul_of_nonneg_left hroot (Real.rpow_nonneg (by norm_num) _)
        _ = Real.sqrt ‖x‖ := by rw [← mul_assoc, hcoef, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hscaledRoot (by positivity)]
  calc
    _ ≤ (2 * (1 + ‖x‖) ^ 2) *
        Real.exp (2 * (Real.rpow 2 (-(1 / 4 : ℝ)) * κ) *
          Real.sqrt (momentumNorm x)) :=
      mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
    _ = 2 * ((1 + ‖x‖) ^ 2 *
        Real.exp (2 * (Real.rpow 2 (-(1 / 4 : ℝ)) * κ) *
          Real.sqrt (momentumNorm x))) := by ring
    _ = (2 * (1 + ‖x‖) ^ 2) *
        Real.exp (2 * (Real.rpow 2 (-(1 / 4 : ℝ)) * κ) *
          Real.sqrt (momentumNorm x)) := by ring
    _ ≤ (2 * (1 + ‖x‖) ^ 2) * Real.exp (2 * κ * Real.sqrt ‖x‖) :=
      mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = 2 * ((1 + ‖x‖) ^ 2 * Real.exp (2 * κ * Real.sqrt ‖x‖)) := by ring

private theorem packet8GaussianPartialShellMultiplier_contDiff_compact
    (D : AdaptedInfraredCutoffData) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (chirality : Bool) :
    ContDiff ℝ ∞ (packet8GaussianPartialShellMultiplier D j θ chirality) ∧
      HasCompactSupport (packet8GaussianPartialShellMultiplier D j θ chirality) := by
  obtain ⟨A, B, hA, hB, hjets⟩ := packet8GaussianPartialShellMultiplier_zero_offset_jets D
  have hbase : ContDiff ℝ ∞
      (packet8GaussianPartialShellMultiplier D 0 θ chirality) :=
    (hjets θ hθ₀ hθ₁ chirality).1
  let t : ℝ := Real.rpow 2 (-(j : ℝ))
  have ht : 0 < t := by dsimp [t]; positivity
  let dilation : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    t • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  have hcomp : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      packet8GaussianPartialShellMultiplier D 0 θ chirality (dilation p)) :=
    hbase.comp dilation.contDiff
  have hscaled : ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      (t : ℂ) * packet8GaussianPartialShellMultiplier D 0 θ chirality (dilation p)) :=
    contDiff_const.mul hcomp
  have heq : (fun p : ℝ × ℝ =>
      (t : ℂ) * packet8GaussianPartialShellMultiplier D 0 θ chirality
        (dilation p)) = packet8GaussianPartialShellMultiplier D j θ chirality := by
    funext p
    simpa [t, dilation] using
      (packet8GaussianPartialShellMultiplier_eq_rescaled D j θ chirality p).symm
  have hsmooth : ContDiff ℝ ∞
      (packet8GaussianPartialShellMultiplier D j θ chirality) := heq ▸ hscaled
  have hcompact : HasCompactSupport
      (packet8GaussianPartialShellMultiplier D j θ chirality) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℝ × ℝ) (4 * Real.rpow 2 (j : ℝ)))
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hnorm
    have hcut : packet8GaussianPartialShellCutoff D j θ p ≠ 0 := by
      intro hz
      apply hp
      simp [packet8GaussianPartialShellMultiplier, hz]
    have hsupp := packet8GaussianPartialShellCutoff_support D j hθ₀ hθ₁ p hcut
    have hscale : 0 < Real.rpow 2 (-(j : ℝ)) :=
      Real.rpow_pos_of_pos (by norm_num) _
    have hts : Real.rpow 2 (-(j : ℝ)) * Real.rpow 2 (j : ℝ) = 1 := by
      have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2) (-(j : ℝ)) (j : ℝ)
      rw [show -(j : ℝ) + (j : ℝ) = 0 by ring, Real.rpow_zero] at h
      exact h.symm
    have hgt : 4 < Real.rpow 2 (-(j : ℝ)) * momentumNorm p := by
      have h₁ := mul_lt_mul_of_pos_left hnorm hscale
      have h₂ := mul_le_mul_of_nonneg_left (momentumProductNorm_le p) hscale.le
      nlinarith
    exact (not_lt_of_ge (le_of_lt hsupp.2)) hgt
  exact ⟨hsmooth, hcompact⟩

/-- The signed shell series is measurable, and its defining series is summable at every point
of the centered adapted cell. -/
theorem packet8GaussianUVAdaptedSignedPeriodization_measurable
    (D : AdaptedInfraredCutoffData) (L : ℝ) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (chirality : Bool) :
    Measurable (packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality) := by
  obtain ⟨hm, hs⟩ := packet8GaussianPartialShellMultiplier_contDiff_compact
    D j hθ₀ hθ₁ chirality
  have hkernel := TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
    hm.continuous hs
  unfold packet8GaussianUVAdaptedSignedPeriodization
  apply Measurable.tsum
  intro n
  exact (continuous_const.mul (hkernel.comp (continuous_id.add_const _))).measurable

/-- The antiperiodic image series converges absolutely at every point of the centered adapted
cell. -/
theorem packet8GaussianUVAdaptedSignedPeriodization_summable_on_cell
    (D : AdaptedInfraredCutoffData) (L : ℝ)
    (hsize : 8 ≤ packet8UVTorusSize D L) (j : ℕ) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (chirality : Bool) :
    let T := packet8UVTorusSize D L
    let hT : 0 < T := by dsimp [T]; linarith [hsize]
    ∀ x ∈ packet8GaussianUVCenteredCell T hT,
      Summable (fun n : ℤ × ℤ => referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D j θ chirality)
          (x + T • packet8GaussianUVIntVector n)) := by
  dsimp only
  intro x hx
  obtain ⟨_, _, _, _, hOld⟩ :=
    packet8GaussianPartialShellKernel_adapted_centered_cell_lintegral D
  have hsum := (hOld L hsize j θ hθ₀ hθ₁ chirality).1 x hx
  apply Summable.of_norm
  refine hsum.norm.congr fun n => ?_
  simp [norm_mul, referenceLattice_imageSign_norm]

/-- Antiperiodic adapted-cell weighted mass, with the source's Euclidean spatial norm. The
constants are the planar constants rescaled by `κ′ = 2^(−1/4)κ` and `C′ = 2C`. -/
theorem packet8GaussianPartialShellKernel_adapted_centered_cell_signed_lintegral
    (D : AdaptedInfraredCutoffData) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ L : ℝ, (hsize : 8 ≤ packet8UVTorusSize D L) →
      let T := packet8UVTorusSize D L
      let hT : 0 < T := by dsimp [T]; linarith [hsize]
      ∀ j : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ chirality : Bool,
        (∀ x ∈ packet8GaussianUVCenteredCell T hT,
          Summable (fun n : ℤ × ℤ =>
            referenceDensityTorusImageSign n *
              shellInverseFourierInterpolation
                (packet8GaussianPartialShellMultiplier D j θ chirality)
                (x + T • packet8GaussianUVIntVector n))) ∧
        Measurable (packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality) ∧
        (∫⁻ x in packet8GaussianUVCenteredCell T hT,
          ENNReal.ofReal ((1 + momentumNorm x)^2 *
            Real.exp (2 * κ * Real.sqrt (momentumNorm x))) *
            ‖packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x‖ₑ) ≤
          ENNReal.ofReal (C * Real.rpow 2 (-(j : ℝ))) := by
  obtain ⟨κ₀, C₀, hκ₀, hC₀, hmass⟩ :=
    packet8GaussianPartialShellKernel_weighted_planar_mass D
  let κ := Real.rpow 2 (-(1 / 4 : ℝ)) * κ₀
  let C := 2 * C₀
  have hκ : 0 < κ := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hκ₀
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro L hsize
  dsimp only
  let T := packet8UVTorusSize D L
  have hT : 0 < T := by linarith
  intro j θ hθ₀ hθ₁ chirality
  let F : ℝ × ℝ → ℂ := shellInverseFourierInterpolation
    (packet8GaussianPartialShellMultiplier D j θ chirality)
  let weightOld (x : ℝ × ℝ) := (1 + ‖x‖)^2 * Real.exp (2 * κ₀ * Real.sqrt ‖x‖)
  let weightNew (x : ℝ × ℝ) := (1 + momentumNorm x)^2 *
    Real.exp (2 * κ * Real.sqrt (momentumNorm x))
  have hmassj := hmass j θ hθ₀ hθ₁ chirality
  have hweight (x : ℝ × ℝ) : weightNew x ≤ 2 * weightOld x := by
    simpa [weightNew, weightOld, κ] using packet8GaussianUVSigned_weight_le κ₀ hκ₀ x
  obtain ⟨hm, hcompact⟩ := packet8GaussianPartialShellMultiplier_contDiff_compact
    D j hθ₀ hθ₁ chirality
  have hkernel := TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
    hm.continuous hcompact
  have hweightOldCont : Continuous weightOld := by
    change Continuous (fun x : ℝ × ℝ => (1 + ‖x‖)^2 *
      Real.exp (2 * κ₀ * Real.sqrt ‖x‖))
    fun_prop
  have hweightNewCont : Continuous weightNew := by
    change Continuous (fun x : ℝ × ℝ => (1 + momentumNorm x)^2 *
      Real.exp (2 * κ * Real.sqrt (momentumNorm x)))
    unfold momentumNorm
    fun_prop
  have hg₀ : Integrable (fun x => ‖F x‖ * weightOld x) := by
    simpa [F, weightOld] using hmassj.1
  have hgMeas : Measurable (fun x => ‖F x‖ * weightNew x) :=
    (hkernel.norm.mul hweightNewCont).measurable
  have hg : Integrable (fun x => ‖F x‖ * weightNew x) := by
    refine Integrable.mono' (hg₀.const_mul 2) hgMeas.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ ‖F x‖ * weightNew x)]
    calc
      ‖F x‖ * weightNew x ≤ ‖F x‖ * (2 * weightOld x) :=
        mul_le_mul_of_nonneg_left (hweight x) (norm_nonneg (F x))
      _ = 2 * (‖F x‖ * weightOld x) := by ring
  have hmassEuclidean : ∫ x, ‖F x‖ * weightNew x ≤ 2 *
      (C₀ * Real.rpow 2 (-(j : ℝ))) := by
    calc
      ∫ x, ‖F x‖ * weightNew x ≤ ∫ x, 2 * (‖F x‖ * weightOld x) :=
        integral_mono_ae hg (hg₀.const_mul 2)
          (Filter.Eventually.of_forall fun x => by
            calc
              ‖F x‖ * weightNew x ≤ ‖F x‖ * (2 * weightOld x) :=
                mul_le_mul_of_nonneg_left (hweight x) (norm_nonneg (F x))
              _ = 2 * (‖F x‖ * weightOld x) := by ring)
      _ = 2 * ∫ x, ‖F x‖ * weightOld x := by rw [integral_const_mul]
      _ ≤ 2 * (C₀ * Real.rpow 2 (-(j : ℝ))) := by
        exact mul_le_mul_of_nonneg_left hmassj.2 (by norm_num)
  have hplanarNonneg (x : ℝ × ℝ) : 0 ≤ ‖F x‖ * weightNew x := by positivity
  let fweight (x : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (‖F x‖ * weightNew x)
  have hfweight : Measurable fweight := ENNReal.measurable_ofReal.comp hgMeas
  have hCellMeas : MeasurableSet (packet8GaussianUVCenteredCell T hT) := by
    let center := referenceLatticeMatrixApply (packet8GaussianUVCellPeriodMatrix T)
      (-(1 / 2 : ℝ), -(1 / 2 : ℝ))
    let base := ZSpan.fundamentalDomain (packet8GaussianUVCellBasis T hT)
    have hbase : MeasurableSet base := ZSpan.fundamentalDomain_measurableSet _
    have hpre : MeasurableSet ((fun y : ℝ × ℝ => y - center) ⁻¹' base) :=
      hbase.preimage (measurable_id.sub_const center)
    have hset : packet8GaussianUVCenteredCell T hT =
        (fun y : ℝ × ℝ => y - center) ⁻¹' base := by
      ext y
      change y ∈ center +ᵥ base ↔ y - center ∈ base
      rw [mem_vadd_set_iff_neg_vadd_mem]
      simp [vadd_eq_add, sub_eq_add_neg, add_comm]
    exact hpre.congr hset.symm
  have hweightMono (x : ℝ × ℝ) (hx : x ∈ packet8GaussianUVCenteredCell T hT)
      (n : ℤ × ℤ) : weightNew x ≤
        weightNew (x + T • packet8GaussianUVIntVector n) := by
    have hnorm := packet8GaussianUVSignedCell_norm_min hT hx n
    have hnorm0 := momentumNorm_nonneg x
    have hbase : 0 ≤ 1 + momentumNorm x := by linarith
    have hbase' : 1 + momentumNorm x ≤
        1 + momentumNorm (x + T • packet8GaussianUVIntVector n) := by linarith
    have hpoly : (1 + momentumNorm x)^2 ≤
        (1 + momentumNorm (x + T • packet8GaussianUVIntVector n))^2 :=
      pow_le_pow_left₀ hbase hbase' 2
    have hexp : Real.exp (2 * κ * Real.sqrt (momentumNorm x)) ≤
        Real.exp (2 * κ * Real.sqrt (momentumNorm (x + T • packet8GaussianUVIntVector n))) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnorm) (by positivity)
    dsimp [weightNew]
    exact mul_le_mul hpoly hexp (by positivity) (by positivity)
  have hpoint (x : ℝ × ℝ) (hx : x ∈ packet8GaussianUVCenteredCell T hT) :
      ENNReal.ofReal (weightNew x) *
        ‖packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x‖ₑ ≤
      ∑' n : ℤ × ℤ, fweight (x + T • packet8GaussianUVIntVector n) := by
    have htri := enorm_tsum_le_tsum_enorm
      (f := fun n : ℤ × ℤ => referenceDensityTorusImageSign n *
        F (x + T • packet8GaussianUVIntVector n))
    have htri' :
        ‖packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x‖ₑ ≤
          ∑' n : ℤ × ℤ, ‖referenceDensityTorusImageSign n *
            F (x + T • packet8GaussianUVIntVector n)‖ₑ := by
      simpa only [packet8GaussianUVAdaptedSignedPeriodization, F, T] using htri
    have htri'' :
        ‖packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x‖ₑ ≤
          ∑' n : ℤ × ℤ, ‖F (x + T • packet8GaussianUVIntVector n)‖ₑ := by
      calc
        _ ≤ ∑' n : ℤ × ℤ, ‖referenceDensityTorusImageSign n *
            F (x + T • packet8GaussianUVIntVector n)‖ₑ := htri'
        _ = _ := by
          apply tsum_congr
          intro n
          have hsign : ‖referenceDensityTorusImageSign n‖ₑ = 1 := by
            rw [← ofReal_norm_eq_enorm, referenceLattice_imageSign_norm]
            norm_num
          rw [enorm_mul, hsign]
          simp
    calc
      _ ≤ ENNReal.ofReal (weightNew x) *
          ∑' n : ℤ × ℤ, ‖F (x + T • packet8GaussianUVIntVector n)‖ₑ := by
        exact mul_le_mul_of_nonneg_left htri'' (by positivity)
      _ = ∑' n : ℤ × ℤ, ENNReal.ofReal (weightNew x) *
          ‖F (x + T • packet8GaussianUVIntVector n)‖ₑ := by
        rw [ENNReal.tsum_mul_left]
      _ ≤ _ := ENNReal.tsum_le_tsum fun n => by
        dsimp [fweight, F]
        rw [← ofReal_norm_eq_enorm]
        rw [mul_comm (ENNReal.ofReal (weightNew x))
          (ENNReal.ofReal ‖shellInverseFourierInterpolation
            (packet8GaussianPartialShellMultiplier D j θ chirality)
            (x + T • packet8GaussianUVIntVector n)‖)]
        rw [← ENNReal.ofReal_mul (norm_nonneg _)]
        apply ENNReal.ofReal_le_ofReal
        have hw := hweightMono x hx n
        exact mul_le_mul_of_nonneg_left hw
          (norm_nonneg (F (x + T • packet8GaussianUVIntVector n)))
  have hlintegral :
      (∫⁻ x in packet8GaussianUVCenteredCell T hT,
        ∑' n : ℤ × ℤ, fweight (x + T • packet8GaussianUVIntVector n)) =
        ENNReal.ofReal (∫ x, ‖F x‖ * weightNew x) := by
    rw [packet8GaussianUVSignedCell_lintegral_unfold T hT fweight hfweight]
    symm
    exact ofReal_integral_eq_lintegral_ofReal hg
      (Filter.Eventually.of_forall hplanarNonneg)
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    exact packet8GaussianUVAdaptedSignedPeriodization_summable_on_cell
      D L hsize j hθ₀ hθ₁ chirality x hx
  · exact packet8GaussianUVAdaptedSignedPeriodization_measurable
      D L j hθ₀ hθ₁ chirality
  · calc
      _ ≤ ∫⁻ x in packet8GaussianUVCenteredCell T hT,
          ∑' n : ℤ × ℤ, fweight (x + T • packet8GaussianUVIntVector n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hCellMeas] with x hx
        exact hpoint x hx
      _ = ENNReal.ofReal (∫ x, ‖F x‖ * weightNew x) := hlintegral
      _ ≤ ENNReal.ofReal (C * Real.rpow 2 (-(j : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        simpa [C, mul_assoc] using hmassEuclidean

private theorem packet8GaussianUVPartialMultiplier_schwartzCarrier
    (D : AdaptedInfraredCutoffData) (T : ℝ) (hT : 0 < T)
    (j : ℕ) {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (chirality : Bool) (x : ℝ × ℝ) :
    ∃ f : 𝓢(ReferenceSamplingPlane, ℂ),
      ∀ q : Fin 2 → ℝ,
        f (WithLp.toLp 2 q) =
          packet8GaussianPartialShellMultiplier D j θ chirality
              ((2 * Real.pi / T) • (q 0, q 1)) *
            Complex.exp (-Complex.I *
              (momentumPairing ((2 * Real.pi / T) • (q 0, q 1)) (-x) : ℂ)) := by
  let m := packet8GaussianPartialShellMultiplier D j θ chirality
  let r := 2 * Real.pi / T
  have hr : 0 < r := div_pos (by positivity) hT
  let P : ReferenceSamplingPlane →L[ℝ] (ℝ × ℝ) :=
    ((ContinuousLinearMap.proj (R := ℝ) 0).prod
      (ContinuousLinearMap.proj (R := ℝ) 1)).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 => ℝ)).toContinuousLinearMap
  let dilate : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    r • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  let f₀ : ReferenceSamplingPlane → ℂ := fun q =>
    m (dilate (P q)) * Complex.exp (-Complex.I *
      ((momentumPairing (dilate (P q)) (-x) : ℝ) : ℂ))
  obtain ⟨hm, _hcompactM⟩ :=
    packet8GaussianPartialShellMultiplier_contDiff_compact D j hθ₀ hθ₁ chirality
  have hmap : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane => dilate (P q)) := by
    fun_prop
  have hmult : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane => m (dilate (P q))) :=
    hm.comp hmap
  have hphaseR : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
      ((momentumPairingCLM (dilate (P q))) (-x) : ℂ)) := by
    have hswap (q : ReferenceSamplingPlane) :
        (momentumPairingCLM (dilate (P q))) (-x) =
          momentumPairingCLM (-x) (dilate (P q)) := by
      simp [momentumPairingCLM_apply, momentumPairing, mul_comm]
      ring
    simp_rw [hswap]
    have hp : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
        momentumPairingCLM (-x) (dilate (P q))) :=
      (momentumPairingCLM (-x)).contDiff.comp hmap
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ fun q : ReferenceSamplingPlane =>
      momentumPairingCLM (-x) (dilate (P q)))
    exact Complex.ofRealCLM.contDiff.comp hp
  have hphase : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
      Complex.exp (-Complex.I *
        ((momentumPairing (dilate (P q)) (-x) : ℝ) : ℂ))) := by
    have harg : ContDiff ℝ ∞ (fun q : ReferenceSamplingPlane =>
        -Complex.I * ((momentumPairing (dilate (P q)) (-x) : ℝ) : ℂ)) := by
      exact contDiff_const.mul hphaseR
    exact Complex.contDiff_exp.comp harg
  have hf₀ : ContDiff ℝ ∞ f₀ := by
    dsimp [f₀]
    exact hmult.mul hphase
  let s : ℝ := Real.rpow 2 (j : ℝ)
  let R : ℝ := 8 * s / r
  have hs : 0 < s := by dsimp [s]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hcompact : HasCompactSupport f₀ := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)) :
        IsCompact ((WithLp.toLp 2) ''
          Set.Icc (fun _ : Fin 2 => -R) (fun _ : Fin 2 => R)))
    intro q hq
    refine ⟨q.ofLp, ?_, rfl⟩
    constructor <;> intro i
    · by_contra hi
      change ¬ -(R) ≤ q.ofLp i at hi
      have hqneg : q.ofLp i < 0 := by linarith [hRpos, lt_of_not_ge hi]
      have hRi : R < |q.ofLp i| := by
        rw [abs_of_neg hqneg]
        linarith [lt_of_not_ge hi]
      have hcoord : |q.ofLp i| ≤ momentumNorm (q.ofLp 0, q.ofLp 1) := by
        rw [← Real.sqrt_sq_eq_abs]
        unfold momentumNorm
        apply Real.sqrt_le_sqrt
        fin_cases i
        · change (q.ofLp 0) ^ 2 ≤ (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2
          nlinarith
        · change (q.ofLp 1) ^ 2 ≤ (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2
          nlinarith
      have hlargeCoord : R < momentumNorm (q.ofLp 0, q.ofLp 1) :=
        hRi.trans_le hcoord
      have hlarge : 8 * s < momentumNorm (dilate (P q)) := by
        have hPq : P q = (q.ofLp 0, q.ofLp 1) := rfl
        rw [hPq]
        change 8 * s < momentumNorm (r * q.ofLp 0, r * q.ofLp 1)
        rw [momentumNorm_scale (q.ofLp 0, q.ofLp 1) r hr]
        dsimp [R] at hlargeCoord
        have := mul_lt_mul_of_pos_left hlargeCoord hr
        have hR : r * R = 8 * s := by
          dsimp [R]
          field_simp [ne_of_gt hr]
        nlinarith
      have hnonzero : m (dilate (P q)) ≠ 0 := by
        intro hz
        apply hq
        simp [f₀, hz]
      have hcut : packet8GaussianPartialShellCutoff D j θ (dilate (P q)) ≠ 0 := by
        intro hz
        apply hnonzero
        simp [m, packet8GaussianPartialShellMultiplier, hz]
      have hsupp := packet8GaussianPartialShellCutoff_support D j hθ₀ hθ₁
        (dilate (P q)) hcut
      have hts : Real.rpow 2 (-(j : ℝ)) * s = 1 := by
        dsimp [s]
        have hh := Real.rpow_add (by norm_num : (0 : ℝ) < 2)
          (-(j : ℝ)) (j : ℝ)
        rw [show -(j : ℝ) + (j : ℝ) = 0 by ring, Real.rpow_zero] at hh
        exact hh.symm
      have hbound0 := mul_lt_mul_of_pos_right hsupp.2 hs
      have hbound : momentumNorm (dilate (P q)) < 4 * s := by
        have heq :
            (Real.rpow 2 (-(j : ℝ)) * momentumNorm (dilate (P q))) * s =
              momentumNorm (dilate (P q)) := by
          calc
            _ = momentumNorm (dilate (P q)) *
                (Real.rpow 2 (-(j : ℝ)) * s) := by ring
            _ = _ := by rw [hts, mul_one]
        rw [← heq]
        exact hbound0
      nlinarith
    · by_contra hi
      change ¬ q.ofLp i ≤ R at hi
      have hRi : R < |q.ofLp i| := by
        have hqpos : 0 < q.ofLp i := by linarith [hRpos, lt_of_not_ge hi]
        rw [abs_of_pos hqpos]
        exact lt_of_not_ge hi
      have hcoord : |q.ofLp i| ≤ momentumNorm (q.ofLp 0, q.ofLp 1) := by
        rw [← Real.sqrt_sq_eq_abs]
        unfold momentumNorm
        apply Real.sqrt_le_sqrt
        fin_cases i
        · change (q.ofLp 0) ^ 2 ≤ (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2
          nlinarith
        · change (q.ofLp 1) ^ 2 ≤ (q.ofLp 0) ^ 2 + (q.ofLp 1) ^ 2
          nlinarith
      have hlargeCoord : R < momentumNorm (q.ofLp 0, q.ofLp 1) :=
        hRi.trans_le hcoord
      have hlarge : 8 * s < momentumNorm (dilate (P q)) := by
        have hPq : P q = (q.ofLp 0, q.ofLp 1) := rfl
        rw [hPq]
        change 8 * s < momentumNorm (r * q.ofLp 0, r * q.ofLp 1)
        rw [momentumNorm_scale (q.ofLp 0, q.ofLp 1) r hr]
        dsimp [R] at hlargeCoord
        have := mul_lt_mul_of_pos_left hlargeCoord hr
        have hR : r * R = 8 * s := by
          dsimp [R]
          field_simp [ne_of_gt hr]
        nlinarith
      have hnonzero : m (dilate (P q)) ≠ 0 := by
        intro hz
        apply hq
        simp [f₀, hz]
      have hcut : packet8GaussianPartialShellCutoff D j θ (dilate (P q)) ≠ 0 := by
        intro hz
        apply hnonzero
        simp [m, packet8GaussianPartialShellMultiplier, hz]
      have hsupp := packet8GaussianPartialShellCutoff_support D j hθ₀ hθ₁
        (dilate (P q)) hcut
      have hts : Real.rpow 2 (-(j : ℝ)) * s = 1 := by
        dsimp [s]
        have hh := Real.rpow_add (by norm_num : (0 : ℝ) < 2)
          (-(j : ℝ)) (j : ℝ)
        rw [show -(j : ℝ) + (j : ℝ) = 0 by ring, Real.rpow_zero] at hh
        exact hh.symm
      have hbound0 := mul_lt_mul_of_pos_right hsupp.2 hs
      have hbound : momentumNorm (dilate (P q)) < 4 * s := by
        have heq :
            (Real.rpow 2 (-(j : ℝ)) * momentumNorm (dilate (P q))) * s =
              momentumNorm (dilate (P q)) := by
          calc
            _ = momentumNorm (dilate (P q)) *
                (Real.rpow 2 (-(j : ℝ)) * s) := by ring
            _ = _ := by rw [hts, mul_one]
        rw [← heq]
        exact hbound0
      nlinarith
  let f := hcompact.toSchwartzMap hf₀
  refine ⟨f, ?_⟩
  intro q
  have hP : P (WithLp.toLp 2 q) = (q 0, q 1) := rfl
  change m (dilate (P (WithLp.toLp 2 q))) * _ = _
  rw [hP]
  have hqDil : dilate (q 0, q 1) = (2 * Real.pi / T) • (q 0, q 1) := by
    ext <;> simp [dilate, r]
  rw [hqDil]

/-! The half-shifted Poisson formula identifies the antiperiodic image sum with the native mode
sum. The scale relation records the indexing `j + θ = N − log₂ ς`. -/
theorem packet8GaussianUVAdaptedSignedPeriodization_shifted_poisson
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hsize : 8 ≤ packet8UVTorusSize D L)
    (hT : 0 < packet8UVTorusSize D L)
    (j : ℕ) (θ : ℝ) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (chirality : Bool) (x : ℝ × ℝ)
    (hx : x ∈ packet8GaussianUVCenteredCell
      (packet8UVTorusSize D L) hT)
    (N : ℤ) (hscale : (j : ℝ) + θ = (N : ℝ) -
      Real.logb 2 (packet8UVLengthUnit D)) :
    packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x =
      ((packet8UVTorusSize D L : ℂ) ^ 2)⁻¹ *
        ∑' n : ℤ × ℤ,
          packet8GaussianPartialShellMultiplier D j θ chirality
            ((adaptedMode L n).1 / packet8UVLengthUnit D,
              (adaptedMode L n).2 / packet8UVLengthUnit D) *
            Complex.exp (Complex.I *
              (momentumPairing
                ((adaptedMode L n).1 / packet8UVLengthUnit D,
                  (adaptedMode L n).2 / packet8UVLengthUnit D) x : ℂ)) := by
  have _hscale := hscale
  let T := packet8UVTorusSize D L
  have hσ : 0 < packet8UVLengthUnit D := by
    unfold packet8UVLengthUnit
    exact div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hx' : x ∈ packet8GaussianUVCenteredCell T hT := by simpa [T] using hx
  obtain ⟨f, hf⟩ := packet8GaussianUVPartialMultiplier_schwartzCarrier
    D T hT j hθ₀ hθ₁ chirality x
  let v : Fin 2 → ℝ := fun _ => 1 / 2
  have hpoisson := referenceLattice_shifted_poisson_of_integrable
    (fun q : ReferenceSamplingPlane => f q) f.integrable
    (referenceSchwartz_lattice_summable (𝓕 f))
    (referenceLattice_periodized_continuous_schwartz f) v
  obtain ⟨κ', C', hκ', hC', hperiod⟩ :=
    packet8GaussianPartialShellKernel_adapted_centered_cell_signed_lintegral D
  have hcoeff (n : Fin 2 → ℤ) :
      𝓕 f (referenceLatticePoint n) =
        (T : ℂ) ^ 2 * shellInverseFourierInterpolation
          (packet8GaussianPartialShellMultiplier D j θ chirality)
          (x - T • packet8GaussianUVIntVector (n 0, n 1)) := by
    have hh := referenceUV_sampled_fourier_apply
      (packet8GaussianPartialShellMultiplier D j θ chirality) T hT (-x) f
      (by intro q; simpa using hf q) n
    have harg : x - T • packet8GaussianUVIntVector (n 0, n 1) =
        -((-x) + (T * (n 0 : ℝ), T * (n 1 : ℝ))) := by
      ext <;> simp [packet8GaussianUVIntVector, sub_eq_add_neg] <;> ring
    rw [harg]
    exact hh
  have hchar (n : Fin 2 → ℤ) :
      UnitAddTorus.mFourier n (fun _ => (1 / 2 : ℝ) : Fin 2 → UnitAddCircle) =
        referenceDensityTorusImageSign (n 0, n 1) := by
    simpa using referenceLattice_half_period_character n
  have hindex :
      (∑' n : ℤ × ℤ,
        referenceDensityTorusImageSign n *
          shellInverseFourierInterpolation
            (packet8GaussianPartialShellMultiplier D j θ chirality)
            (x - T • packet8GaussianUVIntVector n)) =
        packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x := by
    unfold packet8GaussianUVAdaptedSignedPeriodization
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    apply tsum_congr
    intro n
    have harg : x - T • packet8GaussianUVIntVector (-n) =
        x + T • packet8GaussianUVIntVector n := by
      ext <;> simp [packet8GaussianUVIntVector, sub_eq_add_neg] <;> ring
    simp only [Equiv.neg_apply]
    rw [referenceDensityTorusImageSign_neg, harg]
  have hFourier :
      (∑' n : Fin 2 → ℤ,
        𝓕 f (referenceLatticePoint n) *
          UnitAddTorus.mFourier n (fun _ => (1 / 2 : ℝ) : Fin 2 → UnitAddCircle)) =
        (T : ℂ)^2 *
          ∑' n : ℤ × ℤ,
            referenceDensityTorusImageSign n *
              shellInverseFourierInterpolation
                (packet8GaussianPartialShellMultiplier D j θ chirality)
                (x - T • packet8GaussianUVIntVector n) := by
    rw [← (finTwoArrowEquiv ℤ).symm.tsum_eq]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [hcoeff, hchar]
    simp [finTwoArrowEquiv_symm_apply, packet8GaussianUVIntVector,
      mul_assoc, mul_left_comm, mul_comm] <;> ring
  have hmain' :
      (∑' z : ℤ × ℤ,
        packet8GaussianPartialShellMultiplier D j θ chirality
            ((2 * Real.pi / T) • ((z.1 : ℝ) + 1 / 2, (z.2 : ℝ) + 1 / 2)) *
          Complex.exp (-Complex.I *
            (momentumPairing
              ((2 * Real.pi / T) • ((z.1 : ℝ) + 1 / 2, (z.2 : ℝ) + 1 / 2)) (-x) : ℂ))) =
      (T : ℂ)^2 * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x := by
    calc
      _ = ∑' z : ℤ × ℤ, f (WithLp.toLp 2
          ((fun _ : Fin 2 => (1 / 2 : ℝ)) + ![(z.1 : ℝ), (z.2 : ℝ)])) := by
            apply tsum_congr
            intro z
            let q : Fin 2 → ℝ :=
              (fun _ : Fin 2 => (1 / 2 : ℝ)) + ![(z.1 : ℝ), (z.2 : ℝ)]
            have hq0 : q 0 = (1 / 2 : ℝ) + (z.1 : ℝ) := by
              simp [q, Pi.add_apply, Fin.isValue, Matrix.cons_val_zero]
            have hq1 : q (Fin.succ 0) = (1 / 2 : ℝ) + (z.2 : ℝ) := by
              simp [q, Pi.add_apply, Fin.isValue, Matrix.cons_val_one,
                Matrix.cons_val_fin_one, Matrix.cons_val_zero] <;> rfl
            have hfin : (1 : Fin 2) = Fin.succ 0 := by
              apply Fin.ext
              rfl
            have hq1' : q 1 = (1 / 2 : ℝ) + (z.2 : ℝ) := by
              rw [hfin]
              exact hq1
            have hpair : ((z.1 : ℝ) + 1 / 2, (z.2 : ℝ) + 1 / 2) =
                (q 0, q 1) := by
              rw [Prod.mk.injEq]
              exact ⟨by rw [hq0]; ring, by rw [hq1']; ring⟩
            have harg :
                (2 * Real.pi / T) • ((z.1 : ℝ) + 1 / 2, (z.2 : ℝ) + 1 / 2) =
                  (2 * Real.pi / T) • (q 0, q 1) := by
              rw [hpair]
            rw [harg]
            exact (hf q).symm
      _ = ∑' n : Fin 2 → ℤ,
          𝓕 f (referenceLatticePoint n) *
            UnitAddTorus.mFourier n (fun _ => (1 / 2 : ℝ) : Fin 2 → UnitAddCircle) := hpoisson
      _ = (T : ℂ)^2 * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x := by
            calc
              _ = (T : ℂ)^2 *
                  ∑' n : ℤ × ℤ,
                    referenceDensityTorusImageSign n *
                      shellInverseFourierInterpolation
                        (packet8GaussianPartialShellMultiplier D j θ chirality)
                        (x - T • packet8GaussianUVIntVector n) := hFourier
              _ = _ := by exact congrArg (fun z : ℂ => (T : ℂ)^2 * z) hindex
  have hmode (n : ℤ × ℤ) :
      ((adaptedMode L n).1 / packet8UVLengthUnit D,
        (adaptedMode L n).2 / packet8UVLengthUnit D) =
        (2 * Real.pi / T) • ((n.1 : ℝ) + 1 / 2, (n.2 : ℝ) + 1 / 2) := by
    ext <;> simp [adaptedMode, T, packet8UVTorusSize] <;>
      field_simp [ne_of_gt hσ, ne_of_gt hL] <;> ring
  have hnative :
      (∑' n : ℤ × ℤ,
        packet8GaussianPartialShellMultiplier D j θ chirality
          ((adaptedMode L n).1 / packet8UVLengthUnit D,
            (adaptedMode L n).2 / packet8UVLengthUnit D) *
          Complex.exp (Complex.I *
            (momentumPairing
              ((adaptedMode L n).1 / packet8UVLengthUnit D,
                (adaptedMode L n).2 / packet8UVLengthUnit D) x : ℂ))) =
      (T : ℂ)^2 * packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x := by
    rw [← hmain']
    apply tsum_congr
    intro n
    rw [hmode]
    congr 1
    apply congrArg Complex.exp
    simp [momentumPairing, Prod.smul_fst, Prod.smul_snd] <;> ring
  have hTne : (T : ℂ)^2 ≠ 0 := by
    exact pow_ne_zero 2 (by exact_mod_cast hT.ne')
  calc
    packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x =
        ((T : ℂ)^2)⁻¹ * ((T : ℂ)^2 *
          packet8GaussianUVAdaptedSignedPeriodization D L j θ chirality x) := by
      rw [← mul_assoc, inv_mul_cancel₀ hTne, one_mul]
    _ = ((T : ℂ)^2)⁻¹ * _ := by rw [← hnative]

end TiltedIsing.Impl.RG.Weak51

end
