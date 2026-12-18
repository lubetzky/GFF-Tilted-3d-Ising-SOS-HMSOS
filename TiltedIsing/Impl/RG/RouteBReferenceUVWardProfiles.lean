-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedUVProfileTesting
public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.RG.SourceTransportComparisonR
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow

import all TiltedIsing.Impl.RG.WardTerminalProfilePoisson
import TiltedIsing.Impl.RG.WardTestExistence
import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import Mathlib.Tactic

/-! # The physical dilation of the Ward spatial tests -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference WardMerger

/-- In the native square coordinates, the Ward chart applies this fixed
Schwartz operator to the undilated profile before periodization. -/
noncomputable def packet9WardUndilatedProfile (D : AdaptedInfraredCutoffData) :
    𝓢(ReferenceSamplingPlane, ℂ) →L[ℂ] 𝓢(ℝ × ℝ, ℂ) :=
  (((packet7InitialRadius D / 2 : ℝ) : ℂ)^2) •
    ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ packet8Coords.symm).comp
      ((FourierTransform.fourierInvCLM ℂ 𝓢(ReferenceSamplingPlane, ℂ)).comp
        ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledSpectralChart D)).comp
          (FourierTransform.fourierCLM ℂ 𝓢(ReferenceSamplingPlane, ℂ)))))

private theorem planeProfile_dilate (D : AdaptedInfraredCutoffData)
    (k : ℕ+) (H : 𝓢(ReferenceSamplingPlane, ℂ)) :
    let dil := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9Dilation k)
    planeProfile D (dil H) = dil (planeProfile D H) := by
  intro dil
  let K : ℝ := (k : ℕ)
  have hK : 0 < K := by
    change 0 < ((k : ℕ) : ℝ)
    exact_mod_cast k.pos
  have hd (F : 𝓢(ReferenceSamplingPlane, ℂ)) (x : ReferenceSamplingPlane) :
      (𝓕 (dil F) : 𝓢(ReferenceSamplingPlane, ℂ)) x =
        (K^2 : ℝ) • (𝓕 F : 𝓢(ReferenceSamplingPlane, ℂ)) (K • x) := by
    have he : (dil F : ReferenceSamplingPlane → ℂ) = fun y => F (K⁻¹ • y) := by
      funext y
      simp only [dil, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
        packet9Dilation_apply, K]
    simp only [SchwartzMap.fourier_coe, he]
    exact packet9_fourier_dilate F hK x
  apply (FourierTransform.fourierEquiv ℂ 𝓢(ReferenceSamplingPlane, ℂ)).injective
  change 𝓕 (planeProfile D (dil H)) = 𝓕 (dil (planeProfile D H))
  apply SchwartzMap.ext
  intro x
  rw [hd]
  simp only [planeProfile, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  rw [hd, (scaledSpectralChart D).map_smul]

/-- The spatial Ward test for a dilated profile is exactly the image
periodization of its native Schwartz profile, including the square
coordinate normalization. -/
theorem packet9UV_wardSpatialProfile_eq_periodizedScaled
    (D : AdaptedInfraredCutoffData) (k : ℕ+) (H : 𝓢(ReferenceSamplingPlane, ℂ))
    {L : ℝ} (hL : 0 < L) [Fact (0 < (packet7InitialRadius D / 2) * L)]
    (S : Finset (ℤ × ℤ)) :
    let T := (packet7InitialRadius D / 2) * L
    let K : ℝ := (k : ℕ)
    let J := ((K⁻¹ : ℝ) : ℂ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9Dilation k) H
    let a := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J)
    (∀ p ∉ S, a p = 0) →
    packet7C3WardSpatialProfile T S a =
      packet9UVPeriodizedScaledProfile T K (packet9WardUndilatedProfile D H) := by
  intro T K J a ha
  funext z
  have h := spatialProfile_images D J hL S ha (referenceUV_squareCellLift T z)
  rw [referenceUV_squareCellLift_quotient] at h
  refine h.trans (tsum_congr fun n => ?_)
  have hplane : planeProfile D J =
      ((K⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (packet9Dilation k) (planeProfile D H) := by
    unfold J
    simp only [planeProfile, FourierTransform.fourier_smul, map_smul,
      FourierTransform.fourierInv_smul]
    exact congrArg (_ • ·) (planeProfile_dilate D k H)
  rw [hplane]
  let y := referenceUV_squareCellLift T z + referenceUV_imageDisplacement T n
  have hy : packet8Coords.symm (K⁻¹ • y) = K⁻¹ • planePoint y := by
    rw [map_smul]
    rfl
  change ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
      (((K⁻¹ : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (packet9Dilation k) (planeProfile D H)) (planePoint y) =
    (K⁻¹ : ℂ) * packet9WardUndilatedProfile D H (K⁻¹ • y)
  simp only [packet9WardUndilatedProfile, smul_apply,
    ContinuousLinearMap.comp_apply, FourierTransform.fourierInvCLM_apply,
    FourierTransform.fourierCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply, hy,
    packet9Dilation_apply, smul_eq_mul]
  change _ = _ * (_ * planeProfile D H _)
  push_cast
  ring

private noncomputable def undilatedTransport
    (c : Fin 3 → Bool → ℂ) (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool) :
    𝓢(ReferenceSamplingPlane, ℂ) :=
  ∑ r : Fin 3, c r ω •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ packet8ModeMomentum.toContinuousLinearEquiv
      (packet9ComplexProfile a k r)

private theorem transport_eq_dilate
    (c : Fin 3 → Bool → ℂ) (a : EdgeSourceProfiles) (k : ℕ+) (ω : Bool) :
    packet9TransportedSourceR c a k ω =
      ((((k : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (packet9Dilation k)
          (undilatedTransport c a k ω) := by
  apply SchwartzMap.ext
  intro x
  simp only [packet9TransportedSourceR, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, packet9TransportedSource_apply, undilatedTransport, packet9Dilation_apply,
    smul_apply, sum_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  let e : ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane := packet8ModeMomentum.toContinuousLinearEquiv
  let K : ℝ := (k : ℕ)
  change c r ω * ((K⁻¹ : ℝ) : ℂ) * ((a k r (K⁻¹ • e x) : ℝ) : ℂ) =
    ((K⁻¹ : ℝ) : ℂ) * (c r ω * packet9ComplexProfile a k r (e (K⁻¹ • x)))
  rw [e.map_smul]
  simp only [packet9ComplexProfile, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  ring

private theorem wardProfileSeminormBound
    (D : AdaptedInfraredCutoffData) {m : ℕ} (c : Fin 3 → Bool → ℂ)
    (ε R : ℝ) (S : ℕ × ℕ → ℝ) (n : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (a : Fin m → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k i ω,
        SchwartzMap.seminorm ℝ n 0 (packet9WardUndilatedProfile D
          (undilatedTransport c (a i) k ω)) ≤ B := by
  let C : 𝓢(ReferenceSamplingPlane, ℂ) →L[ℂ] 𝓢(ReferenceSamplingPlane, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ packet8ModeMomentum.toContinuousLinearEquiv
  let T := (packet9WardUndilatedProfile D ∘L C).restrictScalars ℝ ∘L
    SchwartzMap.postcompCLM (Complex.ofRealCLM : ℝ →L[ℝ] ℂ)
  let p := (SchwartzMap.seminorm ℝ n 0).comp T.toLinearMap
  have hp : Continuous p :=
    ((schwartz_withSeminorms ℝ (ℝ × ℝ) ℂ).continuous_seminorm (n, 0)).comp T.continuous
  obtain ⟨I, M, _, hM⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℝ ReferenceSamplingPlane ℝ) p hp
  let W := ∑ ω : Bool, ∑ r : Fin 3, ‖c r ω‖
  let B := (M : ℝ) * ∑ q ∈ I, max 0 (S q)
  refine ⟨W * B, by unfold W B; positivity, ?_⟩
  intro a ha k i ω
  have hB : 0 ≤ B := by unfold B; positivity
  have hT r : SchwartzMap.seminorm ℝ n 0 (T (a i k r)) ≤ B := by
    have hh := hM (a i k r)
    change SchwartzMap.seminorm ℝ n 0 (T (a i k r)) ≤ _ at hh
    rw [smul_apply, NNReal.smul_def] at hh
    refine hh.trans (mul_le_mul_of_nonneg_left (Seminorm.finset_sup_apply_le
      (Finset.sum_nonneg fun _ _ => le_max_left 0 _) fun q hq => ?_) M.coe_nonneg)
    exact (ha.2.2.2.2 q.1 q.2 i k r).trans ((le_max_right _ _).trans
      (Finset.single_le_sum (f := fun q => max 0 (S q)) (fun _ _ => le_max_left 0 _) hq))
  have hW : (∑ r : Fin 3, ‖c r ω‖) ≤ W :=
    Finset.single_le_sum (f := fun ω' : Bool => ∑ r : Fin 3, ‖c r ω'‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ ω)
  let q : Seminorm ℂ 𝓢(ℝ × ℝ, ℂ) := SchwartzMap.seminorm ℂ n 0
  have hq (f : 𝓢(ℝ × ℝ, ℂ)) : SchwartzMap.seminorm ℝ n 0 f = q f := by
    unfold q
    rw [SchwartzMap.seminorm_apply, SchwartzMap.seminorm_apply]
  rw [hq]
  unfold undilatedTransport
  rw [map_sum]
  simp only [map_smul]
  change q (∑ r : Fin 3, c r ω • T (a i k r)) ≤ _
  calc
    _ ≤ ∑ r : Fin 3, q (c r ω • T (a i k r)) :=
      by
        induction (Finset.univ : Finset (Fin 3)) using Finset.induction_on with
        | empty => simp
        | insert r t hr ih =>
          simp only [Finset.sum_insert hr]
          exact (map_add_le_add q _ _).trans (add_le_add le_rfl ih)
    _ = ∑ r : Fin 3, ‖c r ω‖ * q (T (a i k r)) := by simp only [map_smul_eq_mul]
    _ ≤ ∑ r : Fin 3, ‖c r ω‖ * B :=
      Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ((hq _).symm.trans_le (hT r)) (norm_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hW hB

/-- The sampled Fourier coefficients of the actual transported tests
give the one-integrated-source budget after periodization on the
same square used for the selected Ward series. -/
theorem packet9UV_transportedWardProfileBudgets
    (D : AdaptedInfraredCutoffData) {q : ℕ} (c : Fin 3 → Bool → ℂ)
    (ε R : ℝ) (S : ℕ × ℕ → ℝ) :
    ∃ A ≥ (0 : ℝ), ∀ (a : Fin (q + 3) → EdgeSourceProfiles),
      Packet10UniformAnnularEdgeProfiles ε R S a → ∀ k : ℕ+,
      let s := packet7InitialRadius D / 2
      let K : ℝ := (k : ℕ)
      let J i ω := packet9TransportedSourceR c (a i) k ω
      let f L i (ω : ℤˣ) := packet7C3WardPeriodizedFourier D L
        (packet9BareProfileFourier J (fun _ => 1) i ω)
      ∀ᶠ L : ℝ in atTop, ∃ hL : 0 < L,
        ∃ U : Fin (q + 3) → ℤˣ → Finset (ℤ × ℤ),
          letI : Fact (0 < s*L) := ⟨mul_pos (packet7C3PositionScale_pos D) hL⟩
          let test i ω := packet7C3WardSpatialProfile (s*L) (U i ω) (f L i ω)
          (∀ i ω z, z ∉ U i ω → f L i ω z = 0) ∧
          (∀ ω, (∫⁻ x, ‖test 0 ω x‖ₑ ∂volume) ≤ ENNReal.ofReal (A*K)) ∧
          (∀ i ω x, ‖test i ω x‖ ≤ A/K) := by
  classical
  let μ : Measure (ℝ × ℝ) := volume
  let h := μ.integrablePower
  let I := 2 ^ h * ∫ x : ℝ × ℝ, (1 + ‖x‖) ^ (-(h : ℝ)) ∂μ
  have hI : 0 ≤ I := by
    apply mul_nonneg (by positivity)
    exact integral_nonneg fun _ => Real.rpow_nonneg (by positivity) _
  obtain ⟨B₀, hB₀, h₀⟩ := wardProfileSeminormBound D (m := q+3) c ε R S 0
  obtain ⟨B₄, hB₄, h₄⟩ := wardProfileSeminormBound D (m := q+3) c ε R S 4
  obtain ⟨Bₕ, hBₕ, hₕ⟩ := wardProfileSeminormBound D (m := q+3) c ε R S h
  obtain ⟨C, hC, hPeriod⟩ := packet9UVPeriodizedScaledProfile_testingBudget
  let B := B₀ + B₄ + I * (B₀ + Bₕ)
  let A := (max 1 C) * B
  have hB : 0 ≤ B := by unfold B; positivity
  have hBA : B ≤ A := le_mul_of_one_le_left hB (le_max_left _ _)
  refine ⟨A, hB.trans hBA, ?_⟩
  intro a ha k s K J f
  have hs : 0 < s := packet7C3PositionScale_pos D
  have hK : 0 < K := by
    change 0 < ((k : ℕ) : ℝ)
    exact_mod_cast k.pos
  filter_upwards [eventually_ge_atTop (K / s)] with L hL'
  have hL := (div_pos hK hs).trans_le hL'
  have hKL : K ≤ s*L := by simpa only [mul_comm L s] using (div_le_iff₀ hs).mp hL'
  letI : Fact (0 < s*L) := ⟨mul_pos hs hL⟩
  have hF i (ω : ℤˣ) : packet9BareProfileFourier J (fun _ => 1) i ω =
      packet8ProfileFourier (J i (decide (ω = 1))) := by
    funext p
    simp only [packet9BareProfileFourier, packet8ProfileFourier, inv_one, one_mul]
  have hSupport (i : Fin (q+3)) (ω : ℤˣ) :
      HasCompactSupport (packet9BareProfileFourier J (fun _ => 1) i ω) := by
    rw [hF]
    let e := (LinearEquiv.smulOfNeZero ℝ ReferenceSamplingPlane (2 * Real.pi)⁻¹
      (inv_ne_zero (by positivity))).toContinuousLinearEquiv
    let E := packet8Coords.symm.trans e
    change HasCompactSupport ((𝓕 (J i (decide (ω = 1)) : ReferenceSamplingPlane → ℂ)) ∘ E)
    exact (packet9TransportedSourceR_fourier_hasCompactSupport ha c k i _).comp_homeomorph E.toHomeomorph
  choose U hU using fun i ω =>
    packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport D L hL _ (hSupport i ω)
  refine ⟨hL, U, hU, ?_⟩
  let F i (ω : ℤˣ) := packet9WardUndilatedProfile D (undilatedTransport c (a i) k (decide (ω = 1)))
  have hTest i (ω : ℤˣ) :
      packet7C3WardSpatialProfile (s*L) (U i ω) (f L i ω) =
        packet9UVPeriodizedScaledProfile (s*L) K (F i ω) := by
    have hp := hU i ω
    change ∀ z ∉ U i ω, packet7C3WardPeriodizedFourier D L
      (packet9BareProfileFourier J (fun _ => 1) i ω) z = 0 at hp
    change packet7C3WardSpatialProfile (s*L) (U i ω) (packet7C3WardPeriodizedFourier D L
      (packet9BareProfileFourier J (fun _ => 1) i ω)) = _
    rw [hF] at hp ⊢
    have hj := transport_eq_dilate c (a i) k (decide (ω = 1))
    change J i _ = _ at hj
    rw [hj] at hp ⊢
    exact packet9UV_wardSpatialProfile_eq_periodizedScaled D k _ hL _ hp
  have hBud i (ω : ℤˣ) :
      (∫⁻ x, ‖packet9UVPeriodizedScaledProfile (s*L) K (F i ω) x‖ₑ ∂volume) ≤
        ENNReal.ofReal (B * K) ∧
      ∀ x, ‖packet9UVPeriodizedScaledProfile (s*L) K (F i ω) x‖ ≤ C * B / K := by
    have hBound₀ := h₀ a ha k i (decide (ω = 1))
    have hBound₄ := h₄ a ha k i (decide (ω = 1))
    have hBoundₕ := hₕ a ha k i (decide (ω = 1))
    have hRest := mul_nonneg hI (add_nonneg hB₀ hBₕ)
    have hB0 : B₀ ≤ B := by dsimp only [B]; linarith
    have hB4 : B₄ ≤ B := by dsimp only [B]; linarith
    have hIntegral : (∫ x, ‖F i ω x‖) ≤ B := by
      have hf : (∫ x, ‖F i ω x‖) ≤ I *
          (SchwartzMap.seminorm ℝ 0 0 (F i ω) + SchwartzMap.seminorm ℝ h 0 (F i ω)) := by
        simpa only [μ, I, h, pow_zero, one_mul, norm_iteratedFDeriv_zero, Nat.zero_add] using
          SchwartzMap.integral_pow_mul_iteratedFDeriv_le ℝ μ (F i ω) 0 0
      exact hf.trans ((mul_le_mul_of_nonneg_left (add_le_add hBound₀ hBoundₕ) hI).trans
        (by dsimp [B]; linarith))
    exact (hPeriod hK hKL (F i ω) hB (hBound₀.trans hB0) (hBound₄.trans hB4) hIntegral).2
  constructor
  · intro ω
    change (∫⁻ x, ‖packet7C3WardSpatialProfile (s*L) (U 0 ω) (f L 0 ω) x‖ₑ ∂volume) ≤ _
    rw [hTest 0 ω]
    exact (hBud 0 ω).1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hBA hK.le))
  · intro i ω x
    change ‖packet7C3WardSpatialProfile (s*L) (U i ω) (f L i ω) x‖ ≤ _
    rw [hTest i ω]
    exact ((hBud i ω).2 x).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right 1 C) hB) hK.le)

end TiltedIsing.Impl.RG.Weak51
end
