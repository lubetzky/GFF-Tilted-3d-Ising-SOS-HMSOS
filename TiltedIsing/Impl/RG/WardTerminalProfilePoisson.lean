-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTerminalProfileWeights
import TiltedIsing.Impl.RG.WardTerminalProfilePeriodization
import TiltedIsing.Impl.RG.WardInputs
import TiltedIsing.Impl.RG.ReferenceLatticeUVSchwartzPoisson
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import Mathlib.Tactic

public section

open MeasureTheory Filter Set
open scoped ENNReal SchwartzMap FourierTransform

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

private def coordinates (x : ReferenceSamplingPlane) : ℝ × ℝ := (x.ofLp 0, x.ofLp 1)

private def planePoint (x : ℝ × ℝ) : ReferenceSamplingPlane := WithLp.toLp 2 ![x.1, x.2]

private theorem point_coordinates (x : ReferenceSamplingPlane) : planePoint (coordinates x) = x := by
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> rfl

private theorem coordinates_point (x : ℝ × ℝ) : coordinates (planePoint x) = x := by
  cases x
  rfl

private noncomputable def spectralChart (D : AdaptedInfraredCutoffData) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  let Q := packet7C3Parameters D
  let E : ReferenceSamplingPlane ≃ₗ[ℝ] ReferenceSamplingPlane :=
    { toFun := fun x => planePoint (Q.chart (coordinates x))
      invFun := fun x => planePoint (Q.chartInv (coordinates x))
      left_inv := fun x => by
        change planePoint (Q.chartInv (coordinates (planePoint (Q.chart (coordinates x))))) = x
        rw [coordinates_point, chartInv_chart, point_coordinates]
      right_inv := fun x => by
        change planePoint (Q.chart (coordinates (planePoint (Q.chartInv (coordinates x))))) = x
        rw [coordinates_point, chart_chartInv, point_coordinates]
      map_add' := fun x y => by
        apply WithLp.ofLp_injective
        funext i
        fin_cases i <;>
          simp [planePoint, coordinates, chart, mul_add] <;> ring
      map_smul' := fun t x => by
        apply WithLp.ofLp_injective
        funext i
        fin_cases i <;>
          simp [planePoint, coordinates, chart] <;> ring }
  E.toContinuousLinearEquiv

private theorem fourier_dilate (F : ReferenceSamplingPlane → ℂ) (T : ℝ) (hT : 0 < T)
    (k : ReferenceSamplingPlane) :
    𝓕 (fun x => F (T • x)) k = (T : ℂ)⁻¹ ^ 2 * 𝓕 F (T⁻¹ • k) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  let G := fun y : ReferenceSamplingPlane =>
    Complex.exp (↑(-2 * Real.pi * inner ℝ y (T⁻¹ • k)) * Complex.I) • F y
  have hG : (fun x : ReferenceSamplingPlane =>
    Complex.exp (↑(-2 * Real.pi * inner ℝ x k) * Complex.I) • F (T • x)) =
      fun x => G (T • x) := by
    funext x
    dsimp [G]
    rw [real_inner_smul_left, real_inner_smul_right]
    congr 2
    field_simp
  rw [hG, Measure.integral_comp_smul_of_nonneg volume G T (hR := hT.le)]
  have hd : Module.finrank ℝ ReferenceSamplingPlane = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).finrank_eq]
    simp
  rw [hd]
  change _ • (∫ x, G x) = _ * (∫ x, G x)
  rw [RCLike.real_smul_eq_coe_mul]
  push_cast
  rw [inv_pow]
  rfl

private noncomputable def scaledSpectralChart (D : AdaptedInfraredCutoffData) :
    ReferenceSamplingPlane ≃L[ℝ] ReferenceSamplingPlane :=
  let s := packet7InitialRadius D/2
  let hs : 0 < s := packet7C3PositionScale_pos D
  (LinearEquiv.smulOfNeZero ℝ ReferenceSamplingPlane s hs.ne').toContinuousLinearEquiv.trans
    (spectralChart D)

private noncomputable def planeProfile (D : AdaptedInfraredCutoffData)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) : 𝓢(ReferenceSamplingPlane, ℂ) :=
  𝓕⁻ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaledSpectralChart D) (𝓕 J))

private theorem spatialProfile_images (D : AdaptedInfraredCutoffData)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) {L : ℝ} (hL : 0 < L)
    (S : Finset (ℤ × ℤ))
    (hS : ∀ p ∉ S, packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J) p = 0) :
    let s := packet7InitialRadius D/2
    let T := s*L
    ∀ x : ℝ × ℝ,
      packet7C3WardSpatialProfile T S (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J))
        (referenceUV_toSquareTorus T x) =
      ∑' n : ℤ × ℤ, (s : ℂ)^2 * planeProfile D J
        (planePoint (x + (T*(n.1 : ℝ), T*(n.2 : ℝ)))) := by
  intro s T x
  have hs : 0 < s := packet7C3PositionScale_pos D
  have hT : 0 < T := mul_pos hs hL
  let E := (LinearEquiv.smulOfNeZero ℝ ReferenceSamplingPlane T hT.ne' :
    ReferenceSamplingPlane ≃ₗ[ℝ] ReferenceSamplingPlane).toContinuousLinearEquiv
  let F := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ E (planeProfile D J)
  let a : Fin 2 → ℝ := ![x.1/T, x.2/T]
  have h := referenceLattice_shifted_poisson_schwartz F a
  have hleft (n : ℤ × ℤ) :
      F (WithLp.toLp 2 (a + ![(n.1 : ℝ), (n.2 : ℝ)])) =
        planeProfile D J (planePoint (x + (T*(n.1 : ℝ), T*(n.2 : ℝ)))) := by
    change planeProfile D J
      (T • (WithLp.toLp 2 (a + ![(n.1 : ℝ), (n.2 : ℝ)]) : ReferenceSamplingPlane)) = _
    congr 1
    apply WithLp.ofLp_injective
    funext i
    fin_cases i <;> simp [a, planePoint, mul_add] <;> field_simp [hT.ne']
  simp_rw [hleft] at h
  let e := finTwoArrowEquiv ℤ
  have hh := h.trans (e.symm.tsum_eq _).symm
  have hterm (n : ℤ × ℤ) :
      (s : ℂ)^2 * (𝓕 F (referenceLatticePoint (e.symm n)) *
        UnitAddTorus.mFourier (e.symm n) (fun i => (a i : UnitAddCircle))) =
      packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J) n *
        referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T x) := by
    have hmode : scaledSpectralChart D (T⁻¹ • referenceLatticePoint (e.symm n)) =
        (2 * Real.pi)⁻¹ • planePoint
          ((packet7C3Parameters D).chart (packet7C3WardPeriodicMode L n)) := by
      change planePoint ((packet7C3Parameters D).chart
        (coordinates (s • (T⁻¹ • referenceLatticePoint (e.symm n))))) = _
      rw [smul_smul]
      apply WithLp.ofLp_injective
      funext i
      fin_cases i <;>
        simp [e, finTwoArrowEquiv, planePoint, coordinates, referenceLatticePoint,
          packet7C3WardPeriodicMode, chart, T] <;>
        field_simp [hL.ne', hs.ne', Real.pi_ne_zero]
    have hf : 𝓕 F (referenceLatticePoint (e.symm n)) =
        (T : ℂ)⁻¹ ^ 2 * packet8ProfileFourier J (chart (packet7C3Parameters D)
          (packet7C3WardPeriodicMode L n)) := by
      rw [SchwartzMap.fourier_coe]
      change 𝓕 (fun y => planeProfile D J (T • y)) _ = _
      rw [fourier_dilate _ _ hT, ← SchwartzMap.fourier_coe]
      simp only [planeProfile, FourierTransform.fourier_fourierInv_eq,
        SchwartzMap.compCLMOfContinuousLinearEquiv_apply, hmode, packet8ProfileFourier,
        Function.comp_apply, planePoint, SchwartzMap.fourier_coe]
    have hp : UnitAddTorus.mFourier (e.symm n) (fun i => (a i : UnitAddCircle)) =
        referenceUV_densityPhase T (-n) (referenceUV_toSquareTorus T x) := by
      simp [UnitAddTorus.mFourier, referenceUV_densityPhase, referenceUV_toSquareTorus,
        e, finTwoArrowEquiv, a, Fin.prod_univ_two]
      congr 1 <;> congr 1 <;> ring
    rw [hf, hp, packet7C3WardPeriodizedFourier]
    have hcT : (T : ℂ) = (s : ℂ) * (L : ℂ) := by simp [T]
    rw [hcT]
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
    field_simp [hsc, hLc]
  rw [tsum_mul_left, hh, ← tsum_mul_left]
  simp_rw [hterm]
  unfold packet7C3WardSpatialProfile
  exact (tsum_eq_sum (fun n hn => by rw [hS n hn, zero_mul])).symm

private theorem imageNorms (F : 𝓢(ReferenceSamplingPlane, ℂ)) :
    ∃ B P : ℝ,
      (∫⁻ x : ℝ × ℝ, ‖F (planePoint x)‖ₑ) ≤ ENNReal.ofReal B ∧
      ∀ (T : ℝ), 1 ≤ T → ∀ x : ℝ × ℝ, ‖x‖ ≤ T/2 →
        (∑' n : ℤ × ℤ, ‖F (planePoint (x + (T*(n.1 : ℝ), T*(n.2 : ℝ))))‖ₑ) ≤
          ENNReal.ofReal P := by
  have hm : MeasurePreserving planePoint volume volume := by
    exact (PiLp.volume_preserving_toLp (Fin 2)).comp
      (volume_preserving_finTwoArrow ℝ).symm
  have hI := hm.integrable_comp_of_integrable F.integrable
  let B := ∫⁻ x : ℝ × ℝ, ‖F (planePoint x)‖ₑ
  have hB : B < ⊤ := hasFiniteIntegral_iff_enorm.mp hI.2
  let C := 2 ^ 4 * (Finset.Iic (4,0)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) F
  let v (z : ℤ) : ℝ := 1 / (1 + |(z : ℝ)|)^2
  let u (z : ℤ × ℤ) : ℝ := (16*C) * (v z.1 * v z.2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hu (z : ℤ × ℤ) : 0 ≤ u z := by dsimp [u, v]; positivity
  have hv : Summable v := by
    have hn : Summable (fun n : ℕ => 1 / (1 + (n : ℝ)) ^ 2) := by
      simpa [add_comm] using (summable_nat_add_iff 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ)))
    apply summable_int_iff_summable_nat_and_neg.mpr
    constructor <;> simpa [v] using hn
  have hU : Summable u :=
    (hv.mul_of_nonneg hv (fun _ => by dsimp [v]; positivity)
      (fun _ => by dsimp [v]; positivity)).mul_left _
  refine ⟨B.toReal, ∑' n, u n, (ENNReal.ofReal_toReal hB.ne).ge, ?_⟩
  intro T hT x hx
  rw [ENNReal.ofReal_tsum_of_nonneg hu hU]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  let y := planePoint (x + (T*(n.1 : ℝ), T*(n.2 : ℝ)))
  have hy (i : Fin 2) : |y.ofLp i| ≤ ‖y‖ := PiLp.norm_apply_le y i
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hc (w z : ℝ) (hw : |w| ≤ T/2) (hyz : |w + T*z| ≤ ‖y‖) :
      1 + |z| ≤ 2 * (1 + ‖y‖) := by
    have ha := abs_add_le (w+T*z) (-w)
    rw [← sub_eq_add_neg, show w+T*z-w = T*z by ring, abs_mul, abs_of_pos ht, abs_neg] at ha
    have hz : |z| ≤ ‖y‖ + 1/2 := by
      by_contra! hn
      have hp := mul_lt_mul_of_pos_left hn ht
      nlinarith [mul_nonneg (sub_nonneg.mpr hT) (norm_nonneg y)]
    linarith [norm_nonneg y]
  have h0 := hc x.1 (n.1 : ℝ) ((norm_fst_le x).trans hx) (by simpa [y, planePoint] using hy 0)
  have h1 := hc x.2 (n.2 : ℝ) ((norm_snd_le x).trans hx) (by simpa [y, planePoint] using hy 1)
  have hb : (1 + ‖y‖)^4 * ‖F y‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ)
      (m := (4,0)) (k := 4) (n := 0) le_rfl le_rfl F y)
  have hp : (1 + |(n.1 : ℝ)|)^2 * (1 + |(n.2 : ℝ)|)^2 ≤ 16*(1 + ‖y‖)^4 := by
    calc
      _ ≤ (2*(1 + ‖y‖))^2 * (2*(1 + ‖y‖))^2 := by gcongr
      _ = _ := by ring
  change ‖F y‖ ≤ u n
  dsimp only [u, v]
  rw [one_div_mul_one_div, ← mul_div_assoc, mul_one]
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ ≤ (16*(1 + ‖y‖)^4)*‖F y‖ := by rw [mul_comm ‖F y‖]; gcongr
    _ ≤ 16*C := by rw [mul_assoc]; gcongr

private theorem supportedProfileNorms (D : AdaptedInfraredCutoffData)
    (J : 𝓢(ReferenceSamplingPlane, ℂ)) (hJ : HasCompactSupport (packet8ProfileFourier J)) :
    let s := packet7InitialRadius D/2
    ∃ B P : ℝ, ∀ L, 0 < L → 1 ≤ s*L → ∀ [Fact (0 < s*L)],
      ∃ S : Finset (ℤ × ℤ),
        let f := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J)
        let K := packet7C3WardSpatialProfile (s*L) S f
        (∀ p, p ∉ S → f p = 0) ∧
        (∫⁻ z, ‖K z‖ₑ) ≤ ENNReal.ofReal B ∧
        (∀ z, ‖K z‖ₑ ≤ ENNReal.ofReal P) := by
  intro s
  let F : 𝓢(ReferenceSamplingPlane, ℂ) := ((s : ℂ)^2) • planeProfile D J
  obtain ⟨B, P, hB, hP⟩ := imageNorms F
  refine ⟨B, P, ?_⟩
  intro L hL hSide hT
  let T := s*L
  obtain ⟨S, hS⟩ := packet7C3WardPeriodizedFourier_finite_of_hasCompactSupport
    D L hL (packet8ProfileFourier J) hJ
  let K := packet7C3WardSpatialProfile T S
    (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J))
  have hK (z : ReferenceUVSquareTorus T) :
      K z = ∑' n : ℤ × ℤ, F (planePoint
        (referenceUV_squareCellLift T z + (T*(n.1 : ℝ),T*(n.2 : ℝ)))) := by
    have h := spatialProfile_images D J hL S hS (referenceUV_squareCellLift T z)
    rw [referenceUV_squareCellLift_quotient] at h
    exact h
  have hm : MeasurePreserving planePoint volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  have hM : Measurable (fun x : ℝ × ℝ => F (planePoint x)) :=
    F.continuous.measurable.comp hm.measurable
  refine ⟨S, hS, (wardTerminal_periodizedProfile_lintegral_le T hT.out K _ hM hK).trans hB, ?_⟩
  intro z
  rw [show packet7C3WardSpatialProfile (s*L) S
      (packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J)) z = K z by rfl, hK]
  exact enorm_tsum_le_tsum_enorm.trans (hP T hSide _ (mem_closedBall_zero_iff.mp
    (referenceUV_squareCellLift_mem_closedBall T z)))

/-- The supported Ward pair has the one-block and mixed test budgets
on the actual spatial profiles, with constants chosen before the period. -/
theorem wardTerminal_supportedProfileMass
    (D : AdaptedInfraredCutoffData) (g r : ℝ)
    (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ))
    (hTest : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) :
    let s := packet7InitialRadius D/2
    let ω : Fin 2 → ℤˣ := ![packet8ChiralitySign a,packet8ChiralitySign b]
    let f (i : Fin 2) (L : Ici (1 : ℝ)) :=
      packet7C3WardPeriodizedFourier D L.val (packet8ProfileFourier (if i = 0 then J₁ else J₂))
    ∃ (A : ℝ) (B : Fin 2 → ℝ), 0 ≤ A ∧ (∀ i, 0 ≤ B i) ∧
      ∀ᶠ L : Ici (1 : ℝ) in atTop, ∃ S : Fin 2 → Finset (ℤ × ℤ),
        letI : Fact (0 < s*L.val) :=
          ⟨mul_pos (packet7C3PositionScale_pos D) (zero_lt_one.trans_le L.property)⟩
        let J i := packet7C3WardSpatialProfile (s*L.val) (S i) (f i L)
        (∀ i p, p ∉ S i → f i L p = 0) ∧
        (∀ i, ‖wordFactor D g L.val (fun _ : Fin 1 => ω i) 0‖ₑ *
          (∫⁻ z, ‖J i z‖ₑ) ≤ ENNReal.ofReal (B i)) ∧
        (∃ P : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ P) ∧
          ‖wordFactor D g L.val ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ)*P) ≤ ENNReal.ofReal A) := by
  intro s ω f
  have hs : 0 < s := packet7C3PositionScale_pos D
  have hc₁ : HasCompactSupport (packet8ProfileFourier J₁) := by
    apply HasCompactSupport.of_support_subset_isCompact (hTest.2.1.image continuous_neg)
    intro p hp
    refine ⟨-p, subset_closure ?_, neg_neg p⟩
    intro hz
    apply hp
    simpa [hz] using hTest.2.2.2.1 (-p)
  obtain ⟨B₀,P₀,h₀⟩ := supportedProfileNorms D J₁ hc₁
  obtain ⟨B₁,P₁,h₁⟩ := supportedProfileNorms D J₂ hTest.2.2.2.2.2.1
  apply wardTerminal_profileMass_of_uniformSpatialNorms D g ω f ![B₀,B₁] P₁
  filter_upwards [eventually_ge_atTop (⟨max 1 (1/s), le_max_left ..⟩ : Ici (1 : ℝ))] with L hL
  have hLp := zero_lt_one.trans_le L.property
  have hSide : 1 ≤ s*L.val := by
    have he := (le_max_right (1 : ℝ) (1/s)).trans hL
    simpa [mul_comm] using (div_le_iff₀ hs).mp he
  let _ : Fact (0 < s*L.val) := ⟨mul_pos hs hLp⟩
  obtain ⟨S₀,hS₀,hB₀,_⟩ := h₀ L.val hLp hSide
  obtain ⟨S₁,hS₁,hB₁,hP₁⟩ := h₁ L.val hLp hSide
  refine ⟨![S₀,S₁], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hS₀
    · exact hS₁
  · intro i
    fin_cases i
    · exact hB₀
    · exact hB₁
  · exact hP₁

end TiltedIsing.Impl.RG.Weak51.WardMerger
