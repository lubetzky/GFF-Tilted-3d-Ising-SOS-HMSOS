-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVSpatialShellWeightedMass
public import TiltedIsing.Impl.RG.InfraredTorusSpatial
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellUnfolding
public import TiltedIsing.Impl.Reference.GMT17PureLocalDecayPow
import Mathlib.Tactic

/-! # Adapted centered-cell periodization of the UV shell -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock GMT20Parameters
open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Pointwise Topology

def packet8GaussianUVIntVector (n : ℤ × ℤ) : ℝ × ℝ :=
  ((n.1 : ℝ), (n.2 : ℝ))

def packet8GaussianUVCellPeriodMatrix (T : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  T • (1 : Matrix (Fin 2) (Fin 2) ℝ)

theorem packet8GaussianUVCellPeriodMatrix_det_ne_zero
    {T : ℝ} (hT : 0 < T) :
    (packet8GaussianUVCellPeriodMatrix T).det ≠ 0 := by
  have hdet : (packet8GaussianUVCellPeriodMatrix T).det = T ^ 2 := by
    simp [packet8GaussianUVCellPeriodMatrix, Matrix.det_smul]
  rw [hdet]
  exact pow_ne_zero 2 hT.ne'

noncomputable def packet8GaussianUVCellBasis
    (T : ℝ) (hT : 0 < T) : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
  referenceLatticePeriodBasis (packet8GaussianUVCellPeriodMatrix T)
    (packet8GaussianUVCellPeriodMatrix_det_ne_zero hT)

/-- The centered fundamental cell in the scaled chart coordinate `ς Mᵀ y`.
Its physical realization uses the adapted periods `M^{-T}(L n)`. -/
noncomputable def packet8GaussianUVCenteredCell (T : ℝ) (hT : 0 < T) : Set (ℝ × ℝ) :=
  (referenceLatticeMatrixApply (packet8GaussianUVCellPeriodMatrix T)
    (-(1 / 2 : ℝ), -(1 / 2 : ℝ))) +ᵥ
    ZSpan.fundamentalDomain (packet8GaussianUVCellBasis T hT)

/-- The physical period vectors paired with the Fourier labels
`P.chart ((2π/L) n)` on the adapted torus. -/
noncomputable def packet8GaussianUVAdaptedSpatialPeriod
    (D : AdaptedInfraredCutoffData) (L : ℝ) (n : ℤ × ℤ) : ℝ × ℝ :=
  (packet7C3Parameters D).chartInvTranspose (L • packet8GaussianUVIntVector n)

/-- In scaled chart coordinates, an adapted spatial period is the requested
`ςL` image shift. -/
theorem packet8GaussianUVAdaptedSpatialPeriod_scaled_chart
    (D : AdaptedInfraredCutoffData) (L : ℝ) (n : ℤ × ℤ) :
    packet8UVLengthUnit D •
        (packet7C3Parameters D).chartTranspose
          (packet8GaussianUVAdaptedSpatialPeriod D L n) =
      packet8UVTorusSize D L • packet8GaussianUVIntVector n := by
  simp only [packet8GaussianUVAdaptedSpatialPeriod,
    (packet7C3Parameters D).chartTranspose_chartInvTranspose,
    packet8UVTorusSize, smul_smul]

/-- The adapted spatial periods are dual to the native transfer lattice
`P.chart ((2π/L) n)`; this is not a square lattice in physical coordinates. -/
theorem packet8GaussianUVAdaptedSpatialPeriod_dual
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (m n : ℤ × ℤ) :
    GMT20Parameters.dot ((packet7C3Parameters D).chart
          ((2 * Real.pi / L) • packet8GaussianUVIntVector m))
        (packet8GaussianUVAdaptedSpatialPeriod D L n) =
      2 * Real.pi * ((m.1 : ℝ) * n.1 + (m.2 : ℝ) * n.2) := by
  simp only [packet8GaussianUVAdaptedSpatialPeriod,
    (packet7C3Parameters D).dot_chart_chartInvTranspose]
  simp only [GMT20Parameters.dot, packet8GaussianUVIntVector,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [ne_of_gt hL]

/-- The centered-cell image sum in scaled chart coordinates. -/
noncomputable def packet8GaussianUVAdaptedPeriodization
    (D : AdaptedInfraredCutoffData) (L : ℝ) (j : ℕ) (θ : ℝ)
    (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ × ℤ,
    shellInverseFourierInterpolation
      (packet8GaussianPartialShellMultiplier D j θ chirality)
      (x + packet8UVTorusSize D L • packet8GaussianUVIntVector n)

private theorem packet8GaussianUVCenteredCell_box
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

private theorem packet8GaussianUVCenteredCoordinate_abs_le_image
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

private theorem packet8GaussianUVCenteredCell_norm_min
    {T : ℝ} (hT : 0 < T) {x : ℝ × ℝ}
    (hx : x ∈ packet8GaussianUVCenteredCell T hT) (n : ℤ × ℤ) :
    momentumNorm x ≤ momentumNorm
      (x + T • packet8GaussianUVIntVector n) := by
  obtain ⟨hx₁, hx₂⟩ := packet8GaussianUVCenteredCell_box hT hx
  have h₁ := packet8GaussianUVCenteredCoordinate_abs_le_image hT hx₁.1 hx₁.2 n.1
  have h₂ := packet8GaussianUVCenteredCoordinate_abs_le_image hT hx₂.1 hx₂.2 n.2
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
  simpa [packet8GaussianUVIntVector, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] using add_le_add hs₁ hs₂

private theorem packet8GaussianUVCenteredCell_unfold
    (T : ℝ) (hT : 0 < T) (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x in packet8GaussianUVCenteredCell T hT,
      ∑' n : ℤ × ℤ, f
        (x + T • packet8GaussianUVIntVector n)) = ∫⁻ x, f x := by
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
  have heval (n : ℤ × ℤ) : (e n).val = referenceLatticePeriodHom B n := rfl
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
        referenceLatticeMatrixApply, packet8GaussianUVIntVector, add_comm,
        vadd_eq_add]
    _ = ∑' γ : H, ∫⁻ x in center +ᵥ ZSpan.fundamentalDomain basis,
          f (γ.val + x) := hreindex.symm
    _ = ∫⁻ x, f x := hunfold'.symm

/-- The real-offset shell's weighted mass on the centered adapted cell. The
image sum converges absolutely at every point of the cell, uniformly in the
dyadic scale and fractional offset. -/
theorem packet8GaussianPartialShellKernel_adapted_centered_cell_lintegral
    (D : AdaptedInfraredCutoffData) :
    ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
      ∀ L : ℝ, (hsize : 8 ≤ packet8UVTorusSize D L) →
      let T := packet8UVTorusSize D L
      let hT : 0 < T := by dsimp [T]; linarith [hsize]
      ∀ j : ℕ, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ∀ chirality : Bool,
        (∀ x ∈ packet8GaussianUVCenteredCell T hT,
          Summable (fun n : ℤ × ℤ =>
            shellInverseFourierInterpolation
              (packet8GaussianPartialShellMultiplier D j θ chirality)
              (x + T • packet8GaussianUVIntVector n))) ∧
        (∫⁻ x in packet8GaussianUVCenteredCell T hT,
          ENNReal.ofReal ((1 + ‖x‖)^2 * Real.exp (2 * κ * Real.sqrt ‖x‖)) *
            ‖packet8GaussianUVAdaptedPeriodization D L j θ chirality x‖ₑ) ≤
          ENNReal.ofReal (C * Real.rpow 2 (-(j : ℝ))) := by
  obtain ⟨κ, C, hκ, hC, hmass⟩ :=
    packet8GaussianPartialShellKernel_weighted_planar_mass D
  obtain ⟨Cenv, cenv, hCenv, hcenv, henvelope⟩ :=
    packet8GaussianPartialShellKernel_envelope D
  obtain ⟨Ksum, hKsum, hsumBound⟩ := infraredTorus_image_sum_bound
    (E := ℂ) cenv 1 8 hcenv one_pos (by norm_num)
  refine ⟨κ, C, hκ, hC, ?_⟩
  intro L hsize
  dsimp only
  let T := packet8UVTorusSize D L
  have hT : 0 < T := by linarith
  intro j θ hθ₀ hθ₁ chirality
  let s := Real.rpow 2 (j : ℝ)
  have hs : 0 < s := by dsimp [s]; positivity
  have hs₁ : 1 ≤ s := by
    dsimp [s]
    rw [Real.rpow_natCast]
    exact_mod_cast (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℝ)))
  let F : ℝ × ℝ → ℂ := shellInverseFourierInterpolation
    (packet8GaussianPartialShellMultiplier D j θ chirality)
  let f : ℂ → ℂ := fun z => F (z.re, z.im)
  let period : ℤ × ℤ → ℂ := fun n =>
    infraredEuclideanComplex (T • packet8GaussianUVIntVector n)
  let xC (x : ℝ × ℝ) : ℂ := infraredEuclideanComplex x
  have hperiod (n : ℤ × ℤ) :
      1 * T * momentumNorm (n.1, n.2) ≤ ‖period n‖ := by
    change 1 * T * momentumNorm (n.1, n.2) ≤
      ‖infraredEuclideanComplex (T • packet8GaussianUVIntVector n)‖
    rw [infraredEuclideanComplex_norm]
    calc
      1 * T * momentumNorm (n.1, n.2) ≤
          T * momentumNorm (packet8GaussianUVIntVector n) := by
        simp [packet8GaussianUVIntVector]
      _ = momentumNorm (T • packet8GaussianUVIntVector n) :=
        (momentumNorm_scale (packet8GaussianUVIntVector n) T hT).symm
  have hF (z : ℂ) : ‖f z‖ ≤ Cenv * s *
      Real.exp (-cenv * Real.sqrt (s * ‖z‖)) := by
    have h := henvelope j hθ₀ hθ₁ chirality (z.re, z.im)
    have hn : momentumNorm (z.re, z.im) = ‖z‖ := by
      simpa only [infraredEuclideanComplex, Complex.eta] using
        (infraredEuclideanComplex_norm (z.re, z.im)).symm
    simpa [f, F, s, hn] using h
  have hstop : 8 ≤ T * s := by nlinarith
  have hsum (x : ℝ × ℝ) (hx : x ∈ packet8GaussianUVCenteredCell T hT) :
      Summable (fun n : ℤ × ℤ => F (x + T • packet8GaussianUVIntVector n)) := by
    have hmin (n : ℤ × ℤ) : ‖xC x‖ ≤ ‖xC x + period n‖ := by
      have h₁ := packet8GaussianUVCenteredCoordinate_abs_le_image hT
        (packet8GaussianUVCenteredCell_box hT hx).1.1
        (packet8GaussianUVCenteredCell_box hT hx).1.2 n.1
      have h₂ := packet8GaussianUVCenteredCoordinate_abs_le_image hT
        (packet8GaussianUVCenteredCell_box hT hx).2.1
        (packet8GaussianUVCenteredCell_box hT hx).2.2 n.2
      have hsq₁ : x.1 ^ 2 ≤ (x.1 + T * (n.1 : ℝ)) ^ 2 := by
        have h := (sq_le_sq₀ (abs_nonneg x.1)
          (abs_nonneg (x.1 + T * (n.1 : ℝ)))).mpr h₁
        simpa only [sq_abs] using h
      have hsq₂ : x.2 ^ 2 ≤ (x.2 + T * (n.2 : ℝ)) ^ 2 := by
        have h := (sq_le_sq₀ (abs_nonneg x.2)
          (abs_nonneg (x.2 + T * (n.2 : ℝ)))).mpr h₂
        simpa only [sq_abs] using h
      have hcoords : xC x + period n =
          infraredEuclideanComplex (x + T • packet8GaussianUVIntVector n) := by
        apply Complex.ext <;> simp [xC, period, packet8GaussianUVIntVector,
          infraredEuclideanComplex, smul_eq_mul]
      rw [hcoords, infraredEuclideanComplex_norm, infraredEuclideanComplex_norm]
      unfold momentumNorm
      apply Real.sqrt_le_sqrt
      simpa [packet8GaussianUVIntVector, Prod.smul_fst,
        Prod.smul_snd, smul_eq_mul] using add_le_add hsq₁ hsq₂
    obtain ⟨hsum, _⟩ := hsumBound
      (fun n : ℤ × ℤ => period n) T s (Cenv * s)
      hT hs (by positivity) hstop hperiod (xC x) (fun n => hmin n)
      (fun _ => (1 : ℂ)) f (fun _ => by norm_num) hF
    have heq (n : ℤ × ℤ) :
        f (xC x + period n) = F (x + T • packet8GaussianUVIntVector n) := by
      simp only [f, xC, period, infraredEuclideanComplex]
      congr 1
    apply hsum.congr
    intro n
    simp [heq n]
  have hFcont : Continuous F := by
    obtain ⟨A, B, hA, hB, hjets⟩ :=
      packet8GaussianPartialShellMultiplier_zero_offset_jets D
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
        (t : ℂ) * packet8GaussianPartialShellMultiplier D 0 θ chirality
          (dilation p)) := contDiff_const.mul hcomp
    have heq : (fun p : ℝ × ℝ =>
        (t : ℂ) * packet8GaussianPartialShellMultiplier D 0 θ chirality
          (dilation p)) =
        packet8GaussianPartialShellMultiplier D j θ chirality := by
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
        have h := Real.rpow_add (by norm_num : (0 : ℝ) < 2)
          (-(j : ℝ)) (j : ℝ)
        rw [show -(j : ℝ) + (j : ℝ) = 0 by ring, Real.rpow_zero] at h
        exact h.symm
      have hgt : 4 < Real.rpow 2 (-(j : ℝ)) * momentumNorm p := by
        have h₁ := mul_lt_mul_of_pos_left hnorm hscale
        have h₂ := mul_le_mul_of_nonneg_left (momentumProductNorm_le p) hscale.le
        nlinarith
      exact (not_lt_of_ge (le_of_lt hsupp.2)) hgt
    exact TiltedIsing.Impl.Reference.continuous_shellInverseFourierInterpolation
      hsmooth.continuous hcompact
  let weight (x : ℝ × ℝ) : ℝ :=
    (1 + ‖x‖) ^ 2 * Real.exp (2 * κ * Real.sqrt ‖x‖)
  let planar (x : ℝ × ℝ) : ℝ := ‖F x‖ * weight x
  have hplanarInt : Integrable planar := by
    simpa [planar, weight, F] using (hmass j θ hθ₀ hθ₁ chirality).1
  have hplanarNonneg (x : ℝ × ℝ) : 0 ≤ planar x := by
    dsimp [planar, weight]
    positivity
  have hweightCont : Continuous weight := by
    dsimp [weight]
    fun_prop
  have hplanarMeas : Measurable planar := by
    dsimp [planar]
    exact (hFcont.norm.mul hweightCont).measurable
  let fweight (x : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (planar x)
  have hfweight : Measurable fweight :=
    ENNReal.measurable_ofReal.comp hplanarMeas
  have hweightMono (x : ℝ × ℝ) (hx : x ∈ packet8GaussianUVCenteredCell T hT)
      (n : ℤ × ℤ) : weight x ≤ weight (x + T • packet8GaussianUVIntVector n) := by
    obtain ⟨hx₁, hx₂⟩ := packet8GaussianUVCenteredCell_box hT hx
    have h₁ := packet8GaussianUVCenteredCoordinate_abs_le_image hT hx₁.1 hx₁.2 n.1
    have h₂ := packet8GaussianUVCenteredCoordinate_abs_le_image hT hx₂.1 hx₂.2 n.2
    have hnorm : ‖x‖ ≤ ‖x + T • packet8GaussianUVIntVector n‖ := by
      simp only [Prod.norm_def, Real.norm_eq_abs]
      exact max_le_max h₁ h₂
    have hpoly : (1 + ‖x‖) ^ 2 ≤
        (1 + ‖x + T • packet8GaussianUVIntVector n‖) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [hnorm]) 2
    have hexp : Real.exp (2 * κ * Real.sqrt ‖x‖) ≤
        Real.exp (2 * κ * Real.sqrt ‖x + T • packet8GaussianUVIntVector n‖) := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt hnorm) (by positivity)
    dsimp [weight]
    exact mul_le_mul hpoly hexp (by positivity) (by positivity)
  constructor
  · intro x hx
    exact hsum x hx
  · let Pker := packet8GaussianUVAdaptedPeriodization D L j θ chirality
    have hcellMeas : MeasurableSet (packet8GaussianUVCenteredCell T hT) := by
      let center := referenceLatticeMatrixApply
        (packet8GaussianUVCellPeriodMatrix T) (-(1 / 2 : ℝ), -(1 / 2 : ℝ))
      let F := ZSpan.fundamentalDomain (packet8GaussianUVCellBasis T hT)
      have hF : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet _
      have hpre : MeasurableSet ((fun y : ℝ × ℝ => y - center) ⁻¹' F) :=
        hF.preimage (measurable_id.sub_const center)
      have hset : packet8GaussianUVCenteredCell T hT =
          (fun y : ℝ × ℝ => y - center) ⁻¹' F := by
        ext y
        change y ∈ center +ᵥ F ↔ y - center ∈ F
        rw [mem_vadd_set_iff_neg_vadd_mem]
        simp [vadd_eq_add, sub_eq_add_neg, add_comm]
      exact hpre.congr hset.symm
    have hpoint (x : ℝ × ℝ) (hx : x ∈ packet8GaussianUVCenteredCell T hT) :
        ENNReal.ofReal (weight x) * ‖Pker x‖ₑ ≤
          ∑' n : ℤ × ℤ, fweight
            (x + T • packet8GaussianUVIntVector n) := by
      have htri := enorm_tsum_le_tsum_enorm
        (f := fun n : ℤ × ℤ => F (x + T • packet8GaussianUVIntVector n))
      have htriP : ‖Pker x‖ₑ ≤
          ∑' n : ℤ × ℤ, ‖F (x + T • packet8GaussianUVIntVector n)‖ₑ := by
        simpa [Pker, packet8GaussianUVAdaptedPeriodization, F] using htri
      calc
        _ ≤ ENNReal.ofReal (weight x) *
            ∑' n : ℤ × ℤ, ‖F (x + T • packet8GaussianUVIntVector n)‖ₑ :=
          by gcongr
        _ = ∑' n : ℤ × ℤ, ENNReal.ofReal (weight x) *
            ‖F (x + T • packet8GaussianUVIntVector n)‖ₑ := by
          rw [ENNReal.tsum_mul_left]
        _ ≤ _ := ENNReal.tsum_le_tsum fun n => by
          dsimp [fweight, planar]
          rw [← ofReal_norm_eq_enorm]
          rw [mul_comm (ENNReal.ofReal (weight x))
            (ENNReal.ofReal ‖F (x + T • packet8GaussianUVIntVector n)‖)]
          rw [← ENNReal.ofReal_mul (norm_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have hw := hweightMono x hx n
          dsimp [planar, weight]
          nlinarith [mul_le_mul_of_nonneg_left hw (norm_nonneg
            (F (x + T • packet8GaussianUVIntVector n)))]
    calc
      _ ≤ ∫⁻ x in packet8GaussianUVCenteredCell T hT,
          ∑' n : ℤ × ℤ, fweight
            (x + T • packet8GaussianUVIntVector n) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hcellMeas] with x hx
        exact hpoint x hx
      _ = ∫⁻ x, fweight x :=
        packet8GaussianUVCenteredCell_unfold T hT fweight hfweight
      _ = ENNReal.ofReal (∫ x, planar x) := by
        symm
        change ENNReal.ofReal (∫ x, planar x) = ∫⁻ x, ENNReal.ofReal (planar x)
        rw [ofReal_integral_eq_lintegral_ofReal hplanarInt
          (Filter.Eventually.of_forall hplanarNonneg)]
      _ ≤ ENNReal.ofReal (C * Real.rpow 2 (-(j : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        exact (hmass j θ hθ₀ hθ₁ chirality).2

end TiltedIsing.Impl.RG.Weak51

end
