-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticWinding
import all TiltedIsing.Impl.Reference.PositionSeedHolomorphicCoefficients
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticMass
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredKineticBudget
import all TiltedIsing.Impl.Reference.ContinuumShellMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticVariation
import TiltedIsing.Impl.Reference.W4B1PlaneKineticFourier
import TiltedIsing.Impl.RG.ReferencePlanarWeightedDifference
import TiltedIsing.Impl.RG.CoefficientRgSourceShellSums
public import TiltedIsing.Impl.RG.SelectedFiniteWindowLinearSteinerSeed
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import all TiltedIsing.Impl.Reference.SelectedUVStart
import all TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic

/-! # Quantitative planar period comparison of the compensated seed -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

private theorem kineticDifference_planar_le {T κ : ℝ} (hT : 0 < T) (hκ : 0 ≤ κ)
    (P : GMT20Parameters) (s : ℝ) (z a : ℂ) (v : ℤˣ) :
    let m q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol P 2 0 z v q
    let f := shellInverseFourierInterpolation m
    let ν := (volume.withDensityᵥ f).map nativeCenteredKineticPositions
    (∫⁻ x, referencePlanar_steinerWeight κ x
      ∂(nativeCenteredC3KineticCoefficient P s T 0 z a v - ν).variation) ≤
      2 * ∫⁻ y in {y | T/2 ≤ ‖y‖}, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ y 0) * ‖f y‖ₑ := by
  intro m f ν
  let cell := Metric.closedBall (0 : ℝ × ℝ) (T/2)
  let u := cell.indicator (torusProbeKernel 4 T m)
  have hcell : MeasurableSet cell := Metric.isClosed_closedBall.measurableSet
  have hm : ContDiff ℝ ∞ m := contDiff_const.mul (kineticSymbol_smooth P (by norm_num) 0 z v)
  have hsupport (y : ℝ × ℝ) (hy : 4 ≤ planeNorm y) : m y = 0 := by
    dsimp only [m]
    rw [kineticSymbol_support P (by norm_num) 0 z v y (by linarith only [hy]), mul_zero]
  have hf : Integrable f volume :=
    (planeInverseFourier_integrable_and_pairing hm
      (hasCompactSupport_probeMultiplier 4 hsupport)).1
  have hK := kineticKernel_integrable 4 T m
  have hu : Integrable u volume := (integrable_indicator_iff hcell).2 hK
  have hU : ((volume.restrict cell).withDensityᵥ (torusProbeKernel 4 T m)) =
      volume.withDensityᵥ u := by
    ext B hB
    rw [withDensityᵥ_apply hK hB, withDensityᵥ_apply hu hB,
      setIntegral_indicator hcell, Measure.restrict_restrict hB, Set.inter_comm]
  change (∫⁻ x, referencePlanar_steinerWeight κ x ∂(((volume.restrict cell).withDensityᵥ
    (torusProbeKernel 4 T m)).map nativeCenteredKineticPositions - ν).variation) ≤ _
  rw [hU]
  let : Nonempty (Fin 2 ⊕ Fin 0) := ⟨.inl 0⟩
  refine (referencePlanar_weightedVariation_map_sub_le volume hu hf kineticPositions_measurable
    (referencePlanar_steinerWeight κ) (referencePlanar_steinerWeight_measurable κ)).trans ?_
  have hWeight (y : ℝ × ℝ) :
      referencePlanar_steinerWeight κ (nativeCenteredKineticPositions y) =
        ENNReal.ofReal (referenceUV_steinerEdgeWeight κ y 0) := by
    rw [kineticPair_planarWeight]
    change ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (0 - (-y)) 0) = _
    rw [zero_sub, neg_neg]
  simp_rw [hWeight, mul_comm (‖u _ - f _‖ₑ)]
  exact probe_weighted_difference_le (T := T) (by norm_num) hT hκ m hm hsupport

/-- The signed centered kinetic coefficient has the winding rate in the
planar Steiner weight. The error includes the part of the plane measure
outside the physical cell. -/
theorem nativeCenteredC3KineticCoefficient_planarWinding_le (Q : GMT20Parameters) :
    ∃ B d κ₀ : ℝ, 0 < B ∧ 0 < d ∧ 0 < κ₀ ∧
      ∀ (P : GMT20Parameters), P.chi = Q.chi →
      ∀ (s T κ : ℝ), 0 < T → 0 < s → 0 ≤ κ → κ ≤ κ₀ →
      ∀ (z : ℂ) (w : ℤˣ),
        let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
        let m q := a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol P 2 0 z w q
        let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation m)).map nativeCenteredKineticPositions
        (∫⁻ x, referencePlanar_steinerWeight κ x ∂(nativeCenteredC3KineticCoefficient P s T 0 z a w - ν).variation) ≤
          ENNReal.ofReal (B * ‖z‖ * Real.exp (-d * √(T/2))) := by
  obtain ⟨B₁, d₁, hB₁, hd₁, H₁⟩ := kineticSymbol_decay_chirality Q 1
  obtain ⟨B₂, d₂, hB₂, hd₂, H₂⟩ := kineticSymbol_decay_chirality Q (-1)
  let A := 8 * max B₁ B₂
  let d := min d₁ d₂ / 2
  have hA : 0 < A := mul_pos (by norm_num) (hB₁.trans_le (le_max_left _ _))
  have hd : 0 < d := half_pos (lt_min hd₁ hd₂)
  obtain ⟨I, hI, hmass⟩ := weightedShellMass_of_decay hd
  refine ⟨2*A*I, d, d/4, by positivity, hd, by positivity, ?_⟩
  intro P hχ s T κ hT hs hκ hcap z w a m ν
  let W (y : ℝ × ℝ) := ENNReal.ofReal (referenceUV_steinerEdgeWeight κ y 0)
  let envelope (y : ℝ × ℝ) := ENNReal.ofReal (A * ‖z‖ * Real.exp (-d * √‖y‖))
  let tail := Real.exp (-d * √(T/2))
  have hdec (y : ℝ × ℝ) :
      ‖shellInverseFourierInterpolation m y‖ ≤ A * ‖z‖ * Real.exp (-(2*d) * √‖y‖) := by
    have compare (B e : ℝ) (hB : 0 ≤ B) (hB' : B ≤ max B₁ B₂) (he : min d₁ d₂ ≤ e)
        (H : ‖shellInverseFourierInterpolation (nativeCenteredKineticSymbol P 2 0 z w) y‖ ≤
          B * ‖z‖ * P.sqrtDisc * 2^3 * Real.exp (-e * √(2 * ‖y‖))) :
        ‖shellInverseFourierInterpolation m y‖ ≤ A * ‖z‖ * Real.exp (-(2*d) * √‖y‖) := by
      dsimp only [m]
      rw [show a^2 * (s : ℂ)^3 = (P.sqrtDisc : ℂ)⁻¹ from fieldAreaNormalization P hs,
        shellInverseFourierInterpolation_const_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos P.sqrtDisc_pos]
      refine (mul_le_mul_of_nonneg_left H (by positivity [P.sqrtDisc_pos])).trans ?_
      rw [show P.sqrtDisc⁻¹ * (B * ‖z‖ * P.sqrtDisc * 2^3 * Real.exp (-e * √(2 * ‖y‖))) =
        8 * B * ‖z‖ * Real.exp (-e * √(2 * ‖y‖)) by field_simp [P.sqrtDisc_pos.ne']; ring]
      dsimp only [A]
      have he' : 0 ≤ e := (lt_min hd₁ hd₂).le.trans he
      have hroot : √‖y‖ ≤ √(2 * ‖y‖) := Real.sqrt_le_sqrt (by linarith [norm_nonneg y])
      have hexp : Real.exp (-e * √(2 * ‖y‖)) ≤ Real.exp (-(2*d) * √‖y‖) := by
        apply Real.exp_le_exp.mpr
        have heq : 2*d = min d₁ d₂ := by dsimp [d]; ring
        rw [heq]
        nlinarith only [mul_le_mul_of_nonneg_left hroot he',
          mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg ‖y‖)]
      gcongr
    rcases Int.units_eq_one_or w with h | h
    · subst w
      exact compare B₁ d₁ hB₁.le (le_max_left _ _) (min_le_left _ _)
        (by simpa using H₁ P hχ (by norm_num : 0 < (2 : ℝ)) 0 z y)
    · subst w
      exact compare B₂ d₂ hB₂.le (le_max_right _ _) (min_le_right _ _)
        (by simpa using H₂ P hχ (by norm_num : 0 < (2 : ℝ)) 0 z y)
  have hmass' : (∫⁻ y, W y * envelope y) ≤ ENNReal.ofReal (A * ‖z‖ * I) := by
    simpa only [one_smul, one_mul, one_pow, div_one] using
      hmass (s := 1) (A := A * ‖z‖) (κ := κ) (t := 1) zero_lt_one
        (by positivity) hκ hcap zero_le_one le_rfl envelope (by simp [envelope])
  refine (kineticDifference_planar_le hT hκ P s z a w).trans ?_
  calc
    _ ≤ 2 * ∫⁻ y in {y | T/2 ≤ ‖y‖}, W y * envelope y * ENNReal.ofReal tail := by
      refine mul_le_mul' le_rfl ?_
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := (volume : Measure (ℝ × ℝ)))
        (measurableSet_le measurable_const continuous_norm.measurable :
          MeasurableSet {y : ℝ × ℝ | T/2 ≤ ‖y‖})] with y hy
      rw [mul_assoc]
      apply mul_le_mul' le_rfl
      rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      refine (hdec y).trans ?_
      rw [show -(2*d) * √‖y‖ = -d * √‖y‖ + -d * √‖y‖ by ring, Real.exp_add, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt hy) (by linarith)))
        (by positivity)
    _ ≤ 2 * ∫⁻ y, W y * envelope y * ENNReal.ofReal tail :=
      mul_le_mul' le_rfl (lintegral_mono' Measure.restrict_le_self le_rfl)
    _ = 2 * ((∫⁻ y, W y * envelope y) * ENNReal.ofReal tail) := by
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (2 * A * I * ‖z‖ * tail) := by
      refine (mul_le_mul' le_rfl (mul_le_mul' hmass' le_rfl)).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

end TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- The lifted bare words cancel in the period difference. The two
kinetic words retain the actual incoming division, with a stretched-exponential
physical-side price for any larger evaluation period. -/
theorem finiteWindow_auxiliaryCompensatedMeasure_periodDifference_le_winding
    (D : AdaptedInfraredCutoffData) :
    ∃ κ C c : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧
      ∀ T B : ℝ, 0 < T → T ≤ B → ∀ (w : Window),
        (packet7C3Parameters w.D).chi = (packet7C3Parameters D).chi →
        ∀ (g : ℝ) (z : ℂ) (p : AuxiliaryCompensatedWord),
          (∫⁻ x, referencePlanar_steinerWeight κ x
            ∂(auxiliaryCompensatedMeasure w g T z p -
              auxiliaryCompensatedMeasure w g B z p).variation) ≤
            ‖(-(1+z)⁻¹)*z‖ₑ * ENNReal.ofReal (C * Real.exp (-c * √(T/2))) := by
  obtain ⟨A,d,κ,hA,hd,hκ,hWind⟩ :=
    nativeCenteredC3KineticCoefficient_planarWinding_le (packet7C3Parameters D)
  refine ⟨κ,2*A,d,hκ,by positivity,hd,?_⟩
  intro T B hT hTB w hw g z p
  let s := packet7InitialRadius w.D/2
  let Q := packet7C3Parameters w.D
  let a : ℂ := (Real.sqrt (s^3*Q.sqrtDisc) : ℂ)⁻¹
  have hs : 0 < s := packet7InitialRadius_half_pos w.D
  cases p with
  | inl p =>
    change (∫⁻ x, referencePlanar_steinerWeight κ x
      ∂(auxiliaryCompensatedMeasure w g T z (.inl p) -
        auxiliaryCompensatedMeasure w g T z (.inl p)).variation) ≤ _
    simp
  | inr v =>
    let K (V : ℝ) := nativeCenteredC3KineticCoefficient Q s V 0 1 a v
    let ν := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (s : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 1 v q))).map
        nativeCenteredKineticPositions
    have hK (V : ℝ) (hV : T ≤ V) : (∫⁻ x, referencePlanar_steinerWeight κ x
        ∂(K V - ν).variation) ≤ ENNReal.ofReal (A * Real.exp (-d * √(T/2))) := by
      have hW := hWind Q hw s V κ (hT.trans_le hV) hs hκ.le le_rfl 1 v
      refine hW.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [norm_one, mul_one]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt (by linarith)) (neg_nonpos.mpr hd.le))) hA.le
    let b : ℂ := (-(1+z)⁻¹)*z
    have hRow (V : ℝ) : auxiliaryCompensatedMeasure w g V z (.inr v) = b • K V := by
      simp only [auxiliaryCompensatedMeasure, b, K, Q, s, a]
      rw [centeredC3KineticCoefficient_linear, smul_smul]
    rw [hRow, hRow]
    change (∫⁻ x : Pos 2 0, referencePlanar_steinerWeight κ x
      ∂(b • K T - b • K B).variation) ≤ ‖b‖ₑ * _
    rw [← smul_sub b (K T) (K B), VectorMeasure.variation_smul, lintegral_smul_measure]
    have hSplit : K T - K B = (K T - ν) + -(K B - ν) := by abel
    apply mul_le_mul' le_rfl
    rw [hSplit]
    refine (lintegral_mono' VectorMeasure.variation_add_le le_rfl).trans ?_
    rw [lintegral_add_measure, VectorMeasure.variation_neg]
    refine (add_le_add (hK T le_rfl) (hK B hTB)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring

/-- The complete degree-weighted seed defect costs only the two kinetic
words. The bound is uniform in the larger evaluation period. -/
theorem finiteWindow_auxiliaryCompensatedSeed_periodMass_le_winding
    (D : AdaptedInfraredCutoffData) :
    ∃ κ C c : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧
      ∀ T B : ℝ, 0 < T → T ≤ B → ∀ (w : Window),
        (packet7C3Parameters w.D).chi = (packet7C3Parameters D).chi →
        ∀ (g ρ : ℝ) (z : ℂ),
          (∑' p : AuxiliaryCompensatedWord, ENNReal.ofReal (ρ ^ auxiliaryCompensatedDegree p) *
            ∫⁻ x, referencePlanar_steinerWeight κ x
              ∂(auxiliaryCompensatedMeasure w g T z p -
                auxiliaryCompensatedMeasure w g B z p).variation) ≤
            2 * ENNReal.ofReal (ρ^2) * (‖(-(1+z)⁻¹)*z‖ₑ * ENNReal.ofReal (C * Real.exp (-c * √(T/2)))) := by
  obtain ⟨κ,C,c,hκ,hC,hc,h⟩ := finiteWindow_auxiliaryCompensatedMeasure_periodDifference_le_winding D
  refine ⟨κ,C,c,hκ,hC,hc,?_⟩
  intro T B hT hTB w hw g ρ z
  let F (p : AuxiliaryCompensatedWord) :=
    ENNReal.ofReal (ρ ^ auxiliaryCompensatedDegree p) *
      ∫⁻ x, referencePlanar_steinerWeight κ x
        ∂(auxiliaryCompensatedMeasure w g T z p -
          auxiliaryCompensatedMeasure w g B z p).variation
  let K := ENNReal.ofReal (ρ^2) * (‖(-(1+z)⁻¹)*z‖ₑ * ENNReal.ofReal (C * Real.exp (-c * √(T/2))))
  change (∑' p, F p) ≤ _
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  have hBare (p) : F (.inl p) = 0 := by
    change ENNReal.ofReal (ρ ^ auxiliaryCompensatedDegree (.inl p)) *
      ∫⁻ x, referencePlanar_steinerWeight κ x
        ∂(auxiliaryCompensatedMeasure w g T z (.inl p) -
          auxiliaryCompensatedMeasure w g T z (.inl p)).variation = 0
    simp
  simp only [hBare, tsum_zero, zero_add]
  calc
    _ ≤ ∑' _ : ℤˣ, K := ENNReal.tsum_le_tsum fun v =>
      mul_le_mul' le_rfl (h T B hT hTB w hw g z (.inr v))
    _ = _ := by
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_units_int, two_nsmul]
      dsimp only [K]
      ring

/-- The kinetic subtraction at the actual seed ratio has a single
linear bound on a selected real coupling interval, after the
physical period and the cutoff are sufficiently large. -/
theorem selectedFiniteWindow_seedKineticFactor_eventually_le_linear
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ A d : ℝ, 0 < A ∧ 0 < d ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        let z := zAt w g 0
        ‖(-(1+z)⁻¹)*z‖ₑ ≤ ENNReal.ofReal (A * |g|) := by
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨γ,hγ,hRatio⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K hK hpos
  obtain ⟨d₀,C₀,hd₀,hC₀,hNative⟩ := selectedNativeUV_kinetic_le P
  let Z := C₀+1
  let d := min (γ*s.val^2) (min d₀ (1/(2*Z)))
  have hZ : 0 < Z := by unfold Z; positivity
  have hs2 : 0 < s.val^2 := by positivity [s.property]
  have hd : 0 < d := lt_min (mul_pos hγ hs2) (lt_min hd₀ (by positivity))
  refine ⟨2*Z,d,by positivity,hd,?_⟩
  intro i g hg
  let D := packet7C3SelectedChart P i
  have hD : packet7InitialRadius D/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hy₀ : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤ |g| / s.val^2 := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using norm_selected_div_discriminant_le P i (g : ℂ)
  have hy : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ :=
    hy₀.trans_lt ((div_lt_iff₀ hs2).2 (hg.trans_le (min_le_left ..)))
  have hNativeBound : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ C₀ * |g| := by
    have hg' : ‖(g : ℂ)‖ < d₀ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using
        hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    simpa only [Complex.norm_real, Real.norm_eq_abs] using (hNative i (g : ℂ) hg').1
  have hRatioBound : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
      ‖zAt ⟨D,L,hL,N⟩ g 0‖ ≤ Z * |g| := by
    rcases eq_or_ne g 0 with rfl | hg0
    · exact Eventually.of_forall fun L hL => Eventually.of_forall fun N => by
        simp [finiteWindow_zAt_zero_at_zero_coupling]
    · filter_upwards [hRatio D hD g hy |g| (abs_pos.mpr hg0)] with L hL
      intro hLp
      exact (hL hLp).mono fun N hN => calc
        _ ≤ ‖zAt ⟨D,L,hLp,N⟩ g 0 - nativeStepRatio D (g : ℂ) 0‖ +
              ‖nativeStepRatio D (g : ℂ) 0‖ := norm_le_norm_sub_add _ _
        _ ≤ |g| + C₀ * |g| := add_le_add hN.le hNativeBound
        _ = Z * |g| := by unfold Z; ring
  filter_upwards [hRatioBound] with L hL
  intro hLp
  filter_upwards [hL hLp] with N hN
  intro w z
  have hz : ‖z‖ ≤ 1/2 := hN.trans (by
    have hg' := hg.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc
      _ ≤ Z*(1/(2*Z)) := mul_le_mul_of_nonneg_left hg' hZ.le
      _ = _ := by field_simp)
  have hzInv : ‖(1+z)⁻¹‖ ≤ 2 := (norm_inv_one_add_le z hz).trans (by linarith)
  rw [← ofReal_norm, norm_mul, norm_neg, mul_assoc]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul hzInv hN (norm_nonneg z) (by norm_num))

/-- On the selected charts the initial period defect in the ordinary
engineering weight has one budget proportional to the coupling
times a stretched-exponential winding factor. The incoming ratio is the actual seed ratio. -/
theorem selectedFiniteWindow_compensatedSeed_periodMass_le_linear_winding
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ C c d : ℝ, 0 < κ ∧ 0 < C ∧ 0 < c ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
          let T := packet7InitialRadius w.D/2*L
          let z := zAt w g 0
          ∀ B ≥ T,
            (∑' p : AuxiliaryCompensatedWord, ENNReal.ofReal (ρ ^ auxiliaryCompensatedDegree p) *
              ∫⁻ x, referencePlanar_steinerWeight κ x
                ∂(auxiliaryCompensatedMeasure w g T z p -
                  auxiliaryCompensatedMeasure w g B z p).variation) ≤
              ENNReal.ofReal (C * |g| * Real.exp (-c * √(T/2))) := by
  classical
  rcases isEmpty_or_nonempty (W.weights × DressedSourceParameter s.val b) with hI | hI
  · exact ⟨1,1,1,1,one_pos,one_pos,one_pos,one_pos,fun i => (hI.false i).elim⟩
  let D₀ := packet7C3SelectedChart P hI.some
  obtain ⟨κ,C,c,hκ,hC,hc,hPeriod⟩ := finiteWindow_auxiliaryCompensatedSeed_periodMass_le_winding D₀
  obtain ⟨A,d,hA,hd,hFactor⟩ := selectedFiniteWindow_seedKineticFactor_eventually_le_linear P
  refine ⟨κ,2*ρ^2*A*C,c,d,hκ,by positivity,hc,hd,?_⟩
  intro i g hg
  filter_upwards [hFactor i g hg] with L hL'
  intro hL
  filter_upwards [hL' hL] with N hN
  intro w T z B hB
  have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hL
  refine (hPeriod T B hT hB w rfl g ρ z).trans ?_
  refine (mul_le_mul' le_rfl (mul_le_mul' hN le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat (n := 2),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
