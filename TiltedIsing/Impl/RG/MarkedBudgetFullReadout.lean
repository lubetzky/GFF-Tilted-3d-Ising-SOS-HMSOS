-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudget
public import TiltedIsing.Impl.RG.AtomicBandRows
public import TiltedIsing.Impl.Reference.PlaneVectorFubini
public import TiltedIsing.Impl.Reference.PlaneMarkedTrimComplexScale
public import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Tactic

/-! # The full plane readout of the run 

`FullReadout D V r U` (`MarkedBudget.lean`) says that on the band the Fourier
readout `p180Read` of the pair measure of the run is the multiplier `U`. It follows from the
shell identification `PlaneContract.shellIdentification` of the run together with the multiplier property of `U`:

* the shell identification turns the plane shell `packet9PlaneShell` of the coupled test profiles
 into the vector-measure integral of the pair kernel `x ↦ ∫ z, J₁ (z + x) * J₂ z` against the
 pair measure (`planeShell_eq_pairing_of_identification`);
* the vector-measure form of the anchored pair test (`vectorPair_test`, the proof of
 `anchoredPair_test` of `LabelledPlaneShellFourier.lean`, which is private there, run for
 the Radon-Nikodym density of a finite complex measure) gives the tested multiplier
 `k ↦ 2 * ∫ᵛ packet8ForwardPhase`, so the readout of the pair measure is itself a multiplier
 (`packet8PlaneShellMultiplier_of_pairMeasure`);
* two multipliers agree on the band (`plane_eqOn_of_two_readouts`).

The statement is conditional on the shell identification `hid` at the band radius `ρ ≥ r` and on
the multiplier property of `U` at `r`; nothing is assumed about the pure trees. -/

@[expose] public section

open MeasureTheory Set Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped FourierTransform SchwartzMap RealInnerProductSpace ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "Pl" => ReferenceSamplingPlane
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

private theorem integral_nativeCoords' (f : (ℝ × ℝ) → ℂ) :
    (∫ x : Pl, f (packet8Coords x)) = ∫ k, f k := by
  let e : Pl ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact he.integral_comp' (g := f)

/-- The anchored pair test (this is `anchoredPair_test` of `LabelledPlaneShellFourier.lean`,
copied verbatim because it is `private` there). -/
private theorem anchoredPair_test'
    (μ : Measure Pl) [SigmaFinite μ] {f : Pl → ℂ} (hf : Integrable f μ)
    {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(Pl, ℂ)}
    (ht : Packet8WardTestProfiles U ψ J₁ J₂) :
    (∫ x, f x * (∫ z, J₁ (z + x) * J₂ z) ∂μ) =
      packet8PlanePairing ψ (fun k =>
        VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ Pl) f
          ((2 * Real.pi)⁻¹ • packet8Coords.symm k)) := by
  let Jneg := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.neg ℝ : Pl ≃L[ℝ] Pl) J₁
  let B := ContinuousLinearMap.mul ℂ ℂ
  let H := SchwartzMap.convolution B J₂ Jneg
  let G := 𝓕 H
  have hH (x : Pl) : H (-x) = ∫ z, J₁ (z + x) * J₂ z := by
    rw [SchwartzMap.convolution_apply]
    apply integral_congr_ae
    filter_upwards with z
    have hz : -(-x - z) = z + x := by abel
    change J₂ z * J₁ (-(-x - z)) = _
    rw [hz, mul_comm]
  have hG (ξ : Pl) :
      G ξ = (𝓕 (J₂ : Pl → ℂ)) ξ * (𝓕 (J₁ : Pl → ℂ)) (-ξ) := by
    change 𝓕 (SchwartzMap.convolution B J₂ Jneg) ξ = _
    rw [SchwartzMap.fourier_convolution, SchwartzMap.pairing_apply_apply]
    simp only [SchwartzMap.fourier_coe]
    change _ * (𝓕 ((J₁ : Pl → ℂ) ∘ (LinearIsometryEquiv.neg ℝ : Pl ≃ₗᵢ[ℝ] Pl))) ξ = _
    rw [Real.fourier_comp_linearIsometry]
    rfl
  have hInv (x : Pl) : 𝓕 (G : Pl → ℂ) x = H (-x) := by
    calc
      𝓕 (G : Pl → ℂ) x = 𝓕⁻ (G : Pl → ℂ) (-x) := by
        rw [Real.fourierInv_eq_fourier_neg, neg_neg]
      _ = H (-x) := by
        rw [← SchwartzMap.fourierInv_coe]
        simp [G]
  let M := VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ Pl) f
  have hswap : (∫ ξ, M ξ * G ξ) = ∫ x, f x * H (-x) ∂μ := by
    have hs := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ Pl) (ν := volume) Real.continuous_fourierChar continuous_inner hf G.integrable
    change (∫ ξ, M ξ * G ξ) =
      ∫ x, f x * (VectorFourier.fourierIntegral Real.fourierChar volume
        (innerₗ Pl).flip (G : Pl → ℂ) x) ∂μ at hs
    rw [hs]
    apply integral_congr_ae
    filter_upwards with x
    congr 1
    rw [← hInv]
    simp only [Real.fourier_eq, VectorFourier.fourierIntegral, LinearMap.flip_apply,
      innerₗ_apply_apply, real_inner_comm]
  have hk (k : ℝ × ℝ) :
      G ((2 * Real.pi)⁻¹ • packet8Coords.symm k) = (ψ k : ℂ) := by
    have h₁ := ht.2.2.2.1 k
    change (𝓕 (J₁ : Pl → ℂ)) ((2 * Real.pi)⁻¹ • packet8Coords.symm (-k)) =
      (ψ k : ℂ) at h₁
    rw [map_neg, smul_neg] at h₁
    rw [hG, h₁]
    by_cases hs : k ∈ Function.support ψ
    · obtain ⟨N, _, hN, h₂⟩ := ht.2.2.2.2.1
      have hval := h₂ k (hN (subset_closure hs))
      change (𝓕 (J₂ : Pl → ℂ)) ((2 * Real.pi)⁻¹ • packet8Coords.symm k) = 1 at hval
      rw [hval, one_mul]
    · have hz : ψ k = 0 := Function.notMem_support.mp hs
      simp [hz]
  simp_rw [← hH]
  rw [← hswap]
  unfold packet8PlanePairing
  rw [← integral_nativeCoords']
  let F : Pl → ℂ := fun ξ => M ξ * G ξ
  have hscale := Measure.integral_comp_smul_of_nonneg (volume : Measure Pl) F
    ((2 * Real.pi)⁻¹) (hR := by positivity)
  rw [finrank_euclideanSpace_fin, inv_pow, inv_inv] at hscale
  simp only [Complex.real_smul] at hscale
  have hnorm : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  calc
    (∫ ξ, M ξ * G ξ) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ∫ ξ, F ((2 * Real.pi)⁻¹ • ξ) := by
      rw [hscale]
      exact (inv_mul_cancel_left₀ hnorm _).symm
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards with ξ
      have h := hk (packet8Coords ξ)
      rw [ContinuousLinearEquiv.symm_apply_apply] at h
      change M ((2 * Real.pi)⁻¹ • ξ) * G ((2 * Real.pi)⁻¹ • ξ) =
        (ψ (packet8Coords ξ) : ℂ) * M ((2 * Real.pi)⁻¹ • ξ)
      rw [h, mul_comm]

/-- The pair kernel `x ↦ ∫ z, J₁ (z + x) * J₂ z` of two Schwartz profiles is a Schwartz function
(a reflected convolution of the profiles). -/
theorem exists_schwartz_pairKernel (J₁ J₂ : 𝓢(Pl, ℂ)) :
    ∃ H : 𝓢(Pl, ℂ), ∀ x, (∫ z, J₁ (z + x) * J₂ z) = H x := by
  let neg : Pl ≃L[ℝ] Pl := ContinuousLinearEquiv.neg ℝ
  let Jneg := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ neg J₁
  let H := SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) J₂ Jneg
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ neg H, fun x => ?_⟩
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
  change _ = H (-x)
  rw [SchwartzMap.convolution_apply]
  apply integral_congr_ae
  filter_upwards with z
  have hz : -(-x - z) = z + x := by abel
  change _ = J₂ z * J₁ (-(-x - z))
  rw [hz, mul_comm]

/-- The pair kernel is continuous and bounded. -/
theorem pairKernel_bdd (J₁ J₂ : 𝓢(Pl, ℂ)) :
    Continuous (fun x : Pl => ∫ z, J₁ (z + x) * J₂ z) ∧
      ∃ C : ℝ, ∀ x : Pl, ‖∫ z, J₁ (z + x) * J₂ z‖ ≤ C := by
  obtain ⟨H, hH⟩ := exists_schwartz_pairKernel J₁ J₂
  have hf : (fun x : Pl => ∫ z, J₁ (z + x) * J₂ z) = H := funext hH
  rw [hf]
  refine ⟨H.continuous, ‖H.toBoundedContinuousFunction‖, fun x => ?_⟩
  rw [hH x]
  exact H.toBoundedContinuousFunction.norm_coe_le_norm x

/-- The forward phase is continuous in the position. -/
theorem continuous_forwardPhase (q : Pl) : Continuous (packet8ForwardPhase q) := by
  unfold packet8ForwardPhase; fun_prop

theorem norm_forwardPhase (q x : Pl) : ‖packet8ForwardPhase q x‖ = 1 :=
  Complex.norm_exp_I_mul_ofReal _

/-- **Vector-measure form of the anchored pair test.**  For a finite complex measure `ν` on the
plane and test profiles `J₁, J₂` of a real test `ψ`, the integral of the pair kernel against `ν`
is the pairing of `ψ` with the forward Fourier transform of `ν`
(`k ↦ ∫ᵛ packet8ForwardPhase (k.1, k.2) ∂ν`). -/
theorem vectorPair_test (ν : ComplexMeasure Pl) [IsFiniteMeasure ν.variation]
    {U : Set (ℝ × ℝ)} {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(Pl, ℂ)}
    (ht : Packet8WardTestProfiles U ψ J₁ J₂) :
    (∫ᵛ x, (∫ z, J₁ (z + x) * J₂ z) ∂[Bmul; ν]) =
      packet8PlanePairing ψ (fun k =>
        ∫ᵛ x, packet8ForwardPhase (WithLp.toLp 2 ![k.1, k.2]) x ∂[Bmul; ν]) := by
  set a := ComplexMeasure.rnDeriv ν ν.variation with ha_def
  have ha : Integrable a ν.variation := ComplexMeasure.integrable_rnDeriv _ _
  obtain ⟨hTc, C, hC⟩ := pairKernel_bdd J₁ J₂
  have hTi : ν.Integrable (fun x : Pl => ∫ z, J₁ (z + x) * J₂ z) :=
    Integrable.of_bound (C := C) hTc.aestronglyMeasurable (ae_of_all _ hC)
  have hphase (k : ℝ × ℝ) :
      (∫ᵛ x, packet8ForwardPhase (WithLp.toLp 2 ![k.1, k.2]) x ∂[Bmul; ν]) =
        VectorFourier.fourierIntegral Real.fourierChar ν.variation (innerₗ Pl) a
          ((2 * Real.pi)⁻¹ • packet8Coords.symm k) := by
    have hc := continuous_forwardPhase (WithLp.toLp 2 ![k.1, k.2])
    have hi : ν.Integrable (packet8ForwardPhase (WithLp.toLp 2 ![k.1, k.2])) :=
      Integrable.of_bound (C := 1) hc.aestronglyMeasurable
        (ae_of_all _ fun x => (norm_forwardPhase _ x).le)
    rw [vectorIntegral_eq_integral_rnDeriv ν _ hc.measurable hi]
    unfold VectorFourier.fourierIntegral
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hq : (packet8Coords.symm k : Pl) = WithLp.toLp 2 ![k.1, k.2] := rfl
    rw [hq]
    simp only [Circle.smul_def, Real.fourierChar_apply, innerₗ_apply_apply, smul_eq_mul]
    congr 1
    unfold packet8ForwardPhase
    congr 1
    rw [real_inner_smul_right, real_inner_comm]
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp
  rw [vectorIntegral_eq_integral_rnDeriv ν _ hTc.measurable hTi]
  simp_rw [hphase]
  rw [← anchoredPair_test' ν.variation ha ht]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  beta_reduce
  rw [mul_comm]

/-! ### The band test of the Ward test profiles -/

/-- The height-momentum norm of the reflected scaled coordinates is `|ε|` times the norm. -/
theorem norm_packet8ReflInv_scale (ε : ℝ) (w : Pl) :
    ‖packet8ReflInv (ε * w 0, ε * w 1)‖ = |ε| * ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [packet8ReflInv_apply_zero, packet8ReflInv_apply_one, Real.norm_eq_abs, sq_abs,
    mul_pow, neg_sq]
  rw [← Real.sqrt_sq_eq_abs ε, ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  ring

/-- The Fourier transform of a Schwartz profile at `w` is its `packet8ProfileFourier` at `2π w`. -/
theorem profileFourier_scale (J : 𝓢(Pl, ℂ)) (w : Pl) :
    packet8ProfileFourier J (2 * Real.pi * w 0, 2 * Real.pi * w 1) = 𝓕 (J : Pl → ℂ) w := by
  unfold packet8ProfileFourier
  have h : (2 * Real.pi)⁻¹ • (WithLp.toLp 2 ![2 * Real.pi * w 0, 2 * Real.pi * w 1] : Pl) = w := by
    ext i
    fin_cases i <;> simp <;> field_simp
  rw [h]

/-- A profile whose Fourier transform is a function `P` of the scaled coordinates, with `P`
supported in the native ball of radius `r ≤ ρ`, is a source band test of radius `ρ`. -/
theorem bandTest_of_fourier (J : 𝓢(Pl, ℂ)) (P : ℝ × ℝ → ℂ) {ε r ρ : ℝ}
    (hε : |ε| = 2 * Real.pi) (hrρ : r ≤ ρ)
    (hJ : ∀ w : Pl, 𝓕 (J : Pl → ℂ) w = P (ε * w 0, ε * w 1))
    (hP : tsupport P ⊆ packet8NativeBall r) :
    HasCompactSupport (𝓕 (J : Pl → ℂ)) ∧ tsupport (𝓕 (J : Pl → ℂ)) ⊆ packet9BandBall ρ := by
  let Λ : Pl → ℝ × ℝ := fun w => (ε * w 0, ε * w 1)
  have hΛ : Continuous Λ := by
    have h0 : Continuous fun w : Pl => w 0 := (EuclideanSpace.proj (0 : Fin 2)).continuous
    have h1 : Continuous fun w : Pl => w 1 := (EuclideanSpace.proj (1 : Fin 2)).continuous
    exact (continuous_const.mul h0).prodMk (continuous_const.mul h1)
  have hC : IsClosed (Λ ⁻¹' tsupport P) := (isClosed_tsupport P).preimage hΛ
  have hsub : tsupport (𝓕 (J : Pl → ℂ)) ⊆ Λ ⁻¹' tsupport P := by
    refine closure_minimal ?_ hC
    intro w hw
    have : P (Λ w) ≠ 0 := by rw [← hJ w]; exact hw
    exact subset_tsupport P this
  have hball : Λ ⁻¹' tsupport P ⊆ packet9BandBall ρ := by
    intro w hw
    have h2 : ‖packet8ReflInv (Λ w)‖ < r := by
      simpa [packet8NativeBall] using hP hw
    change ‖packet8ReflInv (ε * w 0, ε * w 1)‖ < r at h2
    rw [norm_packet8ReflInv_scale, hε] at h2
    unfold packet9BandBall
    rw [Metric.mem_ball, dist_zero_right, lt_div_iff₀ (by positivity)]
    linarith
  refine ⟨?_, hsub.trans hball⟩
  exact Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport _)
    (Metric.isBounded_ball.subset (hsub.trans hball))

/-- Both Ward test profiles are source band tests of every radius `ρ ≥ r`. -/
theorem bandTests_of_wardTest {r ρ : ℝ} (hrρ : r ≤ ρ) {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(Pl, ℂ)}
    (ht : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) :
    (HasCompactSupport (𝓕 (J₁ : Pl → ℂ)) ∧ tsupport (𝓕 (J₁ : Pl → ℂ)) ⊆ packet9BandBall ρ) ∧
    (HasCompactSupport (𝓕 (J₂ : Pl → ℂ)) ∧ tsupport (𝓕 (J₂ : Pl → ℂ)) ⊆ packet9BandBall ρ) := by
  obtain ⟨-, -, hψ, h1, -, -, h2s⟩ := ht
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨bandTest_of_fourier J₁ (fun k => (ψ k : ℂ)) (ε := -(2 * Real.pi))
    (by rw [abs_neg, abs_of_pos hpi]) hrρ ?_ ?_, bandTest_of_fourier J₂ (packet8ProfileFourier J₂)
    (ε := 2 * Real.pi) (abs_of_pos hpi) hrρ (fun w => (profileFourier_scale J₂ w).symm)
    (h2s.trans sdiff_subset)⟩
  · intro w
    have h := h1 (-(2 * Real.pi) * w 0, -(2 * Real.pi) * w 1)
    rw [show -((-(2 * Real.pi) * w 0, -(2 * Real.pi) * w 1) : ℝ × ℝ) =
      (2 * Real.pi * w 0, 2 * Real.pi * w 1) by ext <;> simp, profileFourier_scale] at h
    exact h
  · have hs : Function.support (fun k => (ψ k : ℂ)) = Function.support ψ := by
      ext k; simp
    unfold tsupport
    rw [hs]
    exact hψ.trans sdiff_subset

/-! ### The shell identification as a vector-measure pairing -/

local notation "Y" => ((Fin 0 ⊕ Fin 2) → ℝ × ℝ)

theorem isFiniteMeasure_pairPush_variation (D : AdaptedInfraredCutoffData) (μ : ComplexMeasure Y)
    [IsFiniteMeasure μ.variation] : IsFiniteMeasure (p180PairPush D μ).variation :=
  ⟨lt_of_le_of_lt (p180PairPush_variation_le D μ)
    (ENNReal.mul_lt_top enorm_lt_top (measure_lt_top _ _))⟩

theorem isFiniteMeasure_map_displacement_variation (D : AdaptedInfraredCutoffData)
    (μ : ComplexMeasure Y) [IsFiniteMeasure μ.variation] :
    IsFiniteMeasure (μ.map (PlaneContract.displacement D)).variation :=
  ⟨lt_of_le_of_lt (referencePlanar_variation_map_univ_le _ (measurable_displacement D))
    (measure_lt_top _ _)⟩

/-- The shell identification gives finite variation of every pair row of the run (it is a field of
the identification, read at the zero profiles). -/
theorem finite_variation_of_identification {D : AdaptedInfraredCutoffData} {g ρ : ℝ}
    {c : Fin 3 → Bool → ℂ} {V : PlaneContract.State}
    (hid : PlaneContract.shellIdentification D g ρ c V) (j : ℕ) (col : Fin 2 → Fin 3) :
    IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation := by
  have h0 : ∀ h : Fin 2, Packet9SourceBandTest ρ ((0 : PlaneContract.Profiles 2) h) := by
    intro h c'
    have h𝓕 : 𝓕 (((0 : PlaneContract.Profiles 2) h c' : 𝓢(Pl, ℂ)) : Pl → ℂ) = 0 := by
      ext w; simp [Real.fourier_eq]
    rw [h𝓕]
    simpa using HasCompactSupport.zero
  exact ((hid 0 h0).2.2.2.2.2.2 j).1 col |>.1

theorem coupled_pi_single (c : Fin 3 → Bool → ℂ) (i t : Fin 3) (J₁ J₂ : 𝓢(Pl, ℂ)) :
    PlaneContract.coupled c (![Pi.single i J₁, Pi.single t J₂] : PlaneContract.Profiles 2) =
      packet8CoupledProfiles (c i) (c t) J₁ J₂ := by
  funext h ω
  fin_cases h
  · simp [PlaneContract.coupled, packet8CoupledProfiles, Pi.single_apply]
  · simp [PlaneContract.coupled, packet8CoupledProfiles, Pi.single_apply]

/-- **The shell identification, tested.**  The plane shell of the coupled Ward test profiles is
twice the vector-measure integral of the pair kernel against the pair measure of the run. -/
theorem planeShell_eq_pairPush {D : AdaptedInfraredCutoffData} {g ρ r : ℝ}
    {c : Fin 3 → Bool → ℂ} {V : PlaneContract.State} (hrρ : r ≤ ρ)
    (hid : PlaneContract.shellIdentification D g ρ c V) (j : ℕ) (i t : Fin 3)
    {ψ : ℝ × ℝ → ℝ} {J₁ J₂ : 𝓢(Pl, ℂ)}
    (ht : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) :
    packet9PlaneShell D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j =
      2 * ∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z)
        ∂[Bmul; p180PairPush D (V j 0 2 Fin.elim0 ![i, t])] := by
  set μ : ComplexMeasure Y := V j 0 2 Fin.elim0 ![i, t] with hμ
  have : IsFiniteMeasure μ.variation := finite_variation_of_identification hid j _
  have := isFiniteMeasure_map_displacement_variation D μ
  obtain ⟨hb₁, hb₂⟩ := bandTests_of_wardTest hrρ ht
  set a : PlaneContract.Profiles 2 := ![Pi.single i J₁, Pi.single t J₂] with ha_def
  have hband (k : Fin 3) (J : 𝓢(Pl, ℂ))
      (hJ : HasCompactSupport (𝓕 (J : Pl → ℂ)) ∧ tsupport (𝓕 (J : Pl → ℂ)) ⊆ packet9BandBall ρ)
      (c' : Fin 3) : HasCompactSupport (𝓕 ((Pi.single k J : Fin 3 → 𝓢(Pl, ℂ)) c' : Pl → ℂ)) ∧
        tsupport (𝓕 ((Pi.single k J : Fin 3 → 𝓢(Pl, ℂ)) c' : Pl → ℂ)) ⊆ packet9BandBall ρ := by
    by_cases h : c' = k
    · subst h; simpa using hJ
    · rw [Pi.single_eq_of_ne h]
      have h𝓕 : 𝓕 (((0 : 𝓢(Pl, ℂ)) : Pl → ℂ)) = 0 := by
        ext w; simp [Real.fourier_eq]
      rw [h𝓕]
      simpa using HasCompactSupport.zero
  have ha : ∀ h, Packet9SourceBandTest ρ (a h) := by
    intro h
    fin_cases h
    · exact hband i J₁ hb₁
    · exact hband t J₂ hb₂
  obtain ⟨-, -, -, -, -, -, hG⟩ := hid a ha
  obtain ⟨-, hshell⟩ := hG j
  rw [← coupled_pi_single c i t J₁ J₂, hshell]
  have hzero : ∀ col : Fin 2 → Fin 3, col ≠ ![i, t] →
      (∫ᵛ x, (∫ z, a 0 (col 0) (z + PlaneContract.displacement D x) * a 1 (col 1) z)
        ∂[Bmul; V j 0 2 Fin.elim0 col]) = 0 := by
    intro col hcol
    have hne : col 0 ≠ i ∨ col 1 ≠ t := by
      by_contra hh
      push Not at hh
      apply hcol
      funext k
      fin_cases k
      · simpa using hh.1
      · simpa using hh.2
    have hf : (fun x => ∫ z, a 0 (col 0) (z + PlaneContract.displacement D x) * a 1 (col 1) z) =
        fun _ => 0 := by
      funext x
      rcases hne with h | h
      · simp [ha_def, Pi.single_apply, h]
      · simp [ha_def, Pi.single_apply, h]
    rw [hf]
    exact VectorMeasure.integral_zero
  rw [Finset.sum_eq_single (![i, t] : Fin 2 → Fin 3) (fun col _ hc => hzero col hc)
    (fun h => (h (Finset.mem_univ _)).elim)]
  simp only [ha_def, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same]
  obtain ⟨hTc, C, hC⟩ := pairKernel_bdd J₁ J₂
  have hTi : μ.Integrable ((fun y : Pl => ∫ z, J₁ (z + y) * J₂ z) ∘
      PlaneContract.displacement D) :=
    Integrable.of_bound (C := C) (hTc.measurable.comp (measurable_displacement D)).aestronglyMeasurable
      (ae_of_all _ fun x => hC _)
  have hTi' : (μ.map (PlaneContract.displacement D)).Integrable
      (fun y : Pl => ∫ z, J₁ (z + y) * J₂ z) :=
    Integrable.of_bound (C := C) hTc.aestronglyMeasurable (ae_of_all _ hC)
  have hmap := VectorMeasure.integral_map (B := Bmul) (measurable_displacement D)
    hTc.aestronglyMeasurable hTi
  unfold p180PairPush
  rw [vectorIntegral_smul_complexMeasure (μ.map (PlaneContract.displacement D)) _ _
    hTc.measurable hTi']
  change _ * (∫ᵛ x, (fun y : Pl => ∫ z, J₁ (z + y) * J₂ z) (PlaneContract.displacement D x)
    ∂[Bmul; μ]) = _
  rw [← hmap]
  ring

/-! ### The readout of the pair measure is a multiplier; the full readout -/

/-- The readout of the pair measure of the run is a multiplier: it is continuous and its
pairing with every test is the plane shell of the coupled test profiles. -/
theorem packet8PlaneShellMultiplier_of_pairMeasure {D : AdaptedInfraredCutoffData} {g ρ r : ℝ}
    {c : Fin 3 → Bool → ℂ} {V : PlaneContract.State} (hrρ : r ≤ ρ)
    (hid : PlaneContract.shellIdentification D g ρ c V) :
    Packet8PlaneShellMultiplier D g (packet8NativeBall r) c
      (fun j i t k => p180Read id (p180PairPush D (V j 0 2 Fin.elim0 ![i, t]))
        (WithLp.toLp 2 ![k.1, k.2])) := by
  refine ⟨fun j i t => ?_, fun j i t ψ J₁ J₂ ht => ?_⟩
  · have hfin := finite_variation_of_identification hid j ![i, t]
    have := isFiniteMeasure_pairPush_variation D (V j 0 2 Fin.elim0 ![i, t])
    have hq : Continuous fun k : ℝ × ℝ => (WithLp.toLp 2 ![k.1, k.2] : Pl) :=
      packet8Coords.symm.continuous
    unfold p180Read
    refine continuous_const.mul ?_
    refine VectorMeasure.continuous_of_dominated (bound := fun _ => 1)
      (fun k => (continuous_forwardPhase _).comp continuous_id |>.aestronglyMeasurable)
      (fun k => ae_of_all _ fun x => (norm_forwardPhase _ _).le) (integrable_const 1)
      (ae_of_all _ fun x => ?_)
    unfold packet8ForwardPhase
    fun_prop
  · have hfin := finite_variation_of_identification hid j ![i, t]
    have := isFiniteMeasure_pairPush_variation D (V j 0 2 Fin.elim0 ![i, t])
    rw [planeShell_eq_pairPush hrρ hid j i t ht, vectorPair_test _ ht]
    unfold packet8PlanePairing p180Read
    have h2 : ∀ k : ℝ × ℝ, (ψ k : ℂ) * (2 * ∫ᵛ x, packet8ForwardPhase (WithLp.toLp 2 ![k.1, k.2])
          (id x) ∂[Bmul; p180PairPush D (V j 0 2 Fin.elim0 ![i, t])]) =
        2 * ((ψ k : ℂ) * ∫ᵛ x, packet8ForwardPhase (WithLp.toLp 2 ![k.1, k.2]) x
          ∂[Bmul; p180PairPush D (V j 0 2 Fin.elim0 ![i, t])]) := fun k => by
      simp only [id_eq]; ring
    simp_rw [h2, integral_const_mul]
    ring

/-- **`FullReadout`.** Conditional on the shell identification of the run at a band radius
`ρ ≥ r` and on the multiplier `U` at `r`: on the ball of radius `r` the Fourier readout of the
pair measure of the pair row is `U` at the native momentum. -/
theorem p180FullReadout_of_shellIdentification {D : AdaptedInfraredCutoffData} {g ρ r : ℝ}
    {c : Fin 3 → Bool → ℂ} {V : PlaneContract.State}
    {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hid : PlaneContract.shellIdentification D g ρ c V)
    (hpl : Packet8PlaneShellMultiplier D g (packet8NativeBall r) c U) :
    P180FullReadout D V r U := fun j i t _ hp =>
  (plane_eqOn_of_two_readouts hr hpl (packet8PlaneShellMultiplier_of_pairMeasure hrρ hid)
    j i t hp).symm

section Assembly

open TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

local notation "Z" => ℤ × ℤ
local notation "Col" => (Fin 2 → Fin 3)
local notation "Idx" => SourceRGRunningVacuumIndex
local notation "Occ" => SelectedP180ShapeHistory

variable {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
  {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
  (T : Packet8NativeTrajectoryAt hb hx w d)

/-- **Route A on the actual run, with the full readout and the finiteness of the pair rows
discharged by the shell identification.** As `p180MarkedBudget_of_pureTrees`, with `hV` and
`hfull` replaced by the shell identification `hid` of the run at a band radius `ρ ≥ r`. The
remaining hypotheses are `NativeRows T`, `PureAgree` and the weighted path estimate
`hpath`. This is a conditional result, not the budget itself. -/
theorem p180MarkedBudget_of_pureTrees_of_identification {g r ρ a loss : ℝ}
    {c : Fin 3 → Bool → ℂ}
    {A : ℕ → Idx → Col → Z → ℂ} {C : ℕ → Occ → Col → ComplexMeasure Y}
    {V : PlaneContract.State} {U : ℕ → Fin 3 → Fin 3 → ℝ × ℝ → ℂ}
    (ha : 0 < a) (hr : 0 < r) (hrρ : r ≤ ρ) (hlat : T.ShellPointwise)
    (hpl : Packet8PlaneShellMultiplier T.native g (packet8NativeBall r) c U)
    (hrows : P180NativeRows T) (hA : ∀ j c z, Summable fun u : Idx => A j u c z)
    (hstep : PlaneContract.setwiseStep T.native g V)
    (hid : PlaneContract.shellIdentification T.native g ρ c V)
    (hC : ∀ j c, (∑' o, (C j o c).variation Set.univ) ≠ ⊤)
    (hagree : P180PureAgree T.native C A r)
    (K : ℝ≥0) (hloss : loss ≤ 3/128)
    (hpath : ∀ j, p180SelectedCost T g a V A C j ≤ ENNReal.ofReal
      ((K : ℝ) * (2 : ℝ) ^ (loss * (j : ℝ)) * (decay (1/4)^j +
        ∑ l ∈ Finset.range (j+1), decay (1/4)^(j-l) * decay (1/32)^l))) :
    ∃ (B : ℝ≥0) (L : ℕ → Packet9ScalarGroups 1 Z) (P : ℕ → Packet9ScalarGroups 1 Pl)
      (Q : ℕ → Fin 3 → Fin 3 → Pl → ℂ), 0 < r ∧
      selectedLatticeMarkedExpansion T r L Q ∧ selectedPlaneMarkedExpansion T g r c U P Q ∧
      Packet8MarkedWeightedBudget T.native.shell a B L P :=
  p180MarkedBudget_of_pureTrees T ha hr hlat hpl hrows hA hstep
    (fun j c => finite_variation_of_identification hid j c) hC
    (p180FullReadout_of_shellIdentification hr hrρ hid hpl) hagree K hloss hpath

end Assembly

end

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
