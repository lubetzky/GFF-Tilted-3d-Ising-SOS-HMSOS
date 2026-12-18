-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardComplexPointShellFromFixedPlane
public import TiltedIsing.Impl.RG.DensityWardComplexTerminalFromPointShell
public import TiltedIsing.Impl.RG.DensityWardComplexTerminalUVCutoffBudget
public import TiltedIsing.Impl.RG.DensityWardComplexUVMarkLimits
public import TiltedIsing.Impl.RG.DensityWardComplexProfileMass
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.W4B1PlaneKineticFourier
import Mathlib.Tactic

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal SchwartzMap Topology ContDiff
open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

private theorem eventually_real_of_fromOne {P : ℝ → Prop}
    (h : ∀ᶠ L : Ici (1 : ℝ) in atTop, P L.val) : ∀ᶠ L : ℝ in atTop, P L := by
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp h
  exact (eventually_ge_atTop L₀.val).mono fun L hL => hL₀ ⟨L, L₀.property.trans hL⟩ hL

private theorem complexWardWordFactor_zero_eq_calibrations
    (D : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : L ≠ 0) {m : ℕ} (η : Fin m → ℤˣ) :
    let s := packet7InitialRadius D / 2
    complexWardWordFactor D g L η 0 =
      (∏ i, (s : ℂ)⁻¹ * packet7C3WardLabelCalibration D g (η i)) * (m.factorial : ℂ) := by
  intro s
  have hs : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (packet7C3PositionScale_pos D).ne'
  have hL₂ := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL)
  unfold complexWardWordFactor packet7C3WardLabelCalibration
  simp only [pow_zero, one_mul, Complex.ofReal_mul, mul_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  let b : ℂ := (packet7C3Parameters D).sqrtDisc
  let d := packet7C3WardInitialDensity D g (η i)
  change (s : ℂ)*(L : ℂ)^2 / (b*((s : ℂ)^2*(L : ℂ)^2)*d) = (s : ℂ)⁻¹ * (b*d)⁻¹
  have hSdiv : (s : ℂ)/(s : ℂ)^2 = (s : ℂ)⁻¹ := by
    rw [pow_two, ← div_div, div_self hs, one_div]
  rw [show b*((s : ℂ)^2*(L : ℂ)^2)*d = ((s : ℂ)^2*(L : ℂ)^2)*(b*d) by ring,
    ← div_div, mul_div_mul_right _ _ hL₂, hSdiv, div_eq_mul_inv]

/-- The tested Ward terminal on a selected chart has a uniform half-rate
bound at every fixed stop on one complex disc. The field weight, activity
bound and vacuum guards all use the same C.3 chart. -/
theorem selectedWardComplexTerminal_halfRate_of_compactFourier
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dRatio : ℝ) (hdRatio : 0 < dRatio)
    (hRatio : ∀ i g, ‖g‖ < dRatio → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ (w₁ w₂ : ℤˣ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        HasCompactSupport (packet8ProfileFourier J₁) → HasCompactSupport (packet8ProfileFourier J₂) →
        let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
        let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
        ∃ C : ℝ, 0 ≤ C ∧ ∀ H, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
          ‖packet7C3WardTestedTerminalScalar D g L w₁ w₂ (f₁ L) (f₂ L) H‖ ≤ C * q^H := by
  classical
  let lo := s.val / (4*(1+b*s.val))
  have hlo : 0 < lo := div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  let K := Icc lo (1/2 : ℝ)
  have hKpos : K ⊆ Ioi (0 : ℝ) := fun _ h => hlo.trans_le h.1
  let d₀ := s.val^2
  have hd₀ : 0 < d₀ := pow_pos s.property 2
  obtain ⟨κ₁, ε, hκ₁, hε, hsmall, hPoint⟩ :=
    selectedWardComplexPointShell_of_fixedPlane_and_quarticRate P hRate dRatio hdRatio hRatio
  obtain ⟨κ₂, dCut, G, Z, Buv, hκ₂, hdCut, hG, hZ, hBuv, hCut⟩ :=
    packet8Ward_complexTerminalUVCutoffBudget_on_compact K isCompact_Icc hKpos d₀ ε hd₀ hε hsmall
  let κ := min κ₁ κ₂
  obtain ⟨dPoint, hdPoint, hLocal⟩ := hPoint κ (lt_min hκ₁ hκ₂) (min_le_left ..)
  obtain ⟨dMark, hdMark, hMarks⟩ :=
    wardUVWeight_normalizedMarks_coord_tendsto_on_compact_complex K isCompact_Icc hKpos d₀ hd₀
  obtain ⟨dProfile, hdProfile, hProfiles⟩ := selectedWardComplexProfileMass_of_compactFourier P
  let d := min (min dPoint dCut) (min dMark dProfile)
  refine ⟨d, lt_min (lt_min hdPoint hdCut) (lt_min hdMark hdProfile), ?_⟩
  intro i D w₁ w₂ J₁ J₂ hc₁ hc₂ f₁ f₂
  let c := packet7InitialRadius D / 2
  let η : Fin 2 → ℤˣ := ![w₁, w₂]
  let J (i : Fin 2) : (ℝ × ℝ) → ℂ := packet8ProfileFourier (if i = 0 then J₁ else J₂)
  let f (i : Fin 2) (L : ℝ) := packet7C3WardPeriodizedFourier D L (J i)
  let cal (i : Fin 2) (g : ℂ) := (c : ℂ)⁻¹ * packet7C3WardLabelCalibration D g (η i)
  have hWidth := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hDet := packet7W4_selectedChart_discriminant_ge P i
  have hc : 0 < c := packet7C3PositionScale_pos D
  obtain ⟨hActivity, hCutoff⟩ := hCut κ (min_le_right ..) D hWidth hDet
  obtain ⟨A, B, hA, hB, hProfile⟩ := hProfiles i w₁ w₂ J₁ J₂ hc₁ hc₂
  have hJ : ∀ i, HasCompactSupport (J i) := by
    intro k
    fin_cases k
    · exact hc₁
    · exact hc₂
  let profile (L : ℝ) (S : Fin 2 → Finset (ℤ × ℤ)) : Prop :=
    ∀ hT : 0 < c*L,
    haveI : Fact (0 < c*L) := ⟨hT⟩
    let U i := packet7C3WardSpatialProfile (c*L) (S i) (f i L)
    (∀ i p, p ∉ S i → f i L p = 0) ∧
    ∃ Q : ℝ≥0∞, (∀ z, ‖U 1 z‖ₑ ≤ Q) ∧ ∀ g ∈ ball (0 : ℂ) dProfile,
      (∀ i, ‖cal i g‖ₑ * (∫⁻ z, ‖U i z‖ₑ) ≤ ENNReal.ofReal (B i)) ∧
      ‖(2 : ℂ) * cal 0 g * cal 1 g‖ₑ * ((∫⁻ z, ‖U 0 z‖ₑ)*Q) ≤ ENNReal.ofReal A
  let S (L : ℝ) : Fin 2 → Finset (ℤ × ℤ) :=
    if h : ∃ U, profile L U then h.choose else fun _ => ∅
  have hProfile' : ∀ᶠ L : Ici (1 : ℝ) in atTop, ∃ U, profile L.val U := by
    filter_upwards [hProfile] with L hL
    obtain ⟨U, hU⟩ := hL
    exact ⟨U, fun _ => hU⟩
  have hZ' : 0 < ENNReal.ofReal Z := ENNReal.ofReal_pos.mpr hZ
  have hBound := testedWardComplexTerminal_halfRate_of_pointShell_and_UVBudgets D d κ ε
    (ENNReal.ofReal G) (ENNReal.ofReal Z) hZ' η f (fun i L => S L i) (A/Z^2) Buv (fun i => B i/Z)
    (div_nonneg hA (sq_nonneg Z)) hBuv.le (fun i => div_nonneg (hB i) hZ.le)
  refine hBound ?_ ?_ ?_
  · intro H
    apply eventually_real_of_fromOne
    filter_upwards [hLocal i H] with L hL
    exact fun g hg _ => hL g (ball_subset_ball ((min_le_left ..).trans (min_le_left ..)) hg)
  · as_aux_lemma =>
      apply eventually_real_of_fromOne
      filter_upwards [hProfile', hCutoff] with L hP hC
      intro g hg hTL
      letI : Fact (0 < c*L.val) := ⟨hTL⟩
      let U k := packet7C3WardSpatialProfile (c*L.val) (S L.val k) (f k L.val)
      have hG : g ∈ ball (0 : ℂ) dCut :=
        ball_subset_ball ((min_le_left ..).trans (min_le_right ..)) hg
      have hGP : g ∈ ball (0 : ℂ) dProfile :=
        ball_subset_ball ((min_le_right ..).trans (min_le_right ..)) hg
      have hPS : profile L.val (S L.val) := by simpa only [S, dite_eq_left hP] using hP.choose_spec
      obtain ⟨hSupp, Q, hQ, hPrice⟩ := hPS hTL
      obtain ⟨hSingle, hPair⟩ := hPrice g hGP
      have hFactor {m : ℕ} (w : Fin m → ℤˣ) := complexWardWordFactor_zero_eq_calibrations
        D g L.val (zero_lt_one.trans_le L.property).ne' w
      refine ⟨hC.1, hSupp, hActivity g hG, ?_, ⟨Q, hQ, ?_⟩, ?_⟩
      · intro i
        rw [pow_one, ← ENNReal.ofReal_mul (div_nonneg (hB i) hZ.le), div_mul_cancel₀ _ hZ.ne', hFactor]
        simpa only [Fin.prod_univ_one, Nat.factorial_one, Nat.cast_one, mul_one] using hSingle i
      · have hEq : complexWardWordFactor D g L.val η 0 = (2 : ℂ) * cal 0 g * cal 1 g := by
          rw [hFactor, Fin.prod_univ_two, Nat.factorial_two, Nat.cast_ofNat]
          change cal 0 g * cal 1 g * (2 : ℂ) = _
          ac_rfl
        rw [← ENNReal.ofReal_pow hZ.le, ← ENNReal.ofReal_mul (div_nonneg hA (sq_nonneg Z)),
          div_mul_cancel₀ _ (pow_ne_zero _ hZ.ne'), hEq]
        exact hPair
      · filter_upwards [hC.2] with N hN
        obtain ⟨k, M, top, hEq, hk, hM, hTop, hVac, hMass⟩ := hN
        exact ⟨k, M, top, hEq, hk, hM, hTop, hVac g hG, hMass⟩
  · filter_upwards [hMarks D hWidth hDet] with L hL
    intro g hg
    exact hL η J hJ g (ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg)

/-- The tested Ward terminal on a selected chart has a uniform half-rate
bound at every fixed stop on one complex disc. The field weight, activity
bound and vacuum guards all use the same C.3 chart. -/
theorem selectedWardComplexTerminal_halfRate_of_quarticRate_and_ratios
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dRatio : ℝ) (hdRatio : 0 < dRatio)
    (hRatio : ∀ i g, ‖g‖ < dRatio → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ (r : ℝ) (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
        Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        let f₁ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₁)
        let f₂ L := packet7C3WardPeriodizedFourier D L (packet8ProfileFourier J₂)
        ∃ C : ℝ, 0 ≤ C ∧ ∀ H, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
          ‖packet7C3WardTestedTerminalScalar D g L (packet8ChiralitySign a)
            (packet8ChiralitySign b) (f₁ L) (f₂ L) H‖ ≤ C * q^H := by
  obtain ⟨d, hd, h⟩ := selectedWardComplexTerminal_halfRate_of_compactFourier P hRate dRatio hdRatio hRatio
  refine ⟨d, hd, ?_⟩
  intro i D r a b ψ J₁ J₂ hTests
  have hc₁ : HasCompactSupport (packet8ProfileFourier J₁) := by
    apply HasCompactSupport.of_support_subset_isCompact (hTests.2.1.image continuous_neg)
    intro p hp
    refine ⟨-p, subset_closure ?_, neg_neg p⟩
    intro hz
    apply hp
    simpa [hz] using hTests.2.2.2.1 (-p)
  exact h i (packet8ChiralitySign a) (packet8ChiralitySign b) J₁ J₂ hc₁ hTests.2.2.2.2.2.1

private theorem exists_packet8ProfileFourier_eq {J : (ℝ × ℝ) → ℂ}
    (hJ : ContDiff ℝ ∞ J) (hc : HasCompactSupport J) :
    ∃ f : 𝓢(ReferenceSamplingPlane, ℂ), packet8ProfileFourier f = J := by
  obtain ⟨f, _, hF⟩ := planeInverseFourier_schwartz hJ hc
  refine ⟨f, funext fun p => ?_⟩
  rw [packet8ProfileFourier, hF, map_smul, smul_inv_smul₀ (by positivity : 2 * Real.pi ≠ 0)]
  rfl

/-- Every fixed-stop terminal tested by smooth compact Fourier profiles
has a volume-uniform half-rate bound on one selected coupling disc. -/
theorem selectedWardComplexTerminal_halfRate_of_smoothCompactProfiles
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (hRate : Packet7R0QuarticIncrementRate (packet7C3SelectedChart P))
    (dRatio : ℝ) (hdRatio : 0 < dRatio)
    (hRatio : ∀ i g, ‖g‖ < dRatio → ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/201) :
    ∃ d > 0, ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ (w₁ w₂ : ℤˣ) (J₁ J₂ : (ℝ × ℝ) → ℂ),
        ContDiff ℝ ∞ J₁ → ContDiff ℝ ∞ J₂ → HasCompactSupport J₁ → HasCompactSupport J₂ →
        let f₁ L := packet7C3WardPeriodizedFourier D L J₁
        let f₂ L := packet7C3WardPeriodizedFourier D L J₂
        ∃ C : ℝ, 0 ≤ C ∧ ∀ H, ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d,
          ‖packet7C3WardTestedTerminalScalar D g L w₁ w₂ (f₁ L) (f₂ L) H‖ ≤ C * q^H := by
  obtain ⟨d, hd, h⟩ := selectedWardComplexTerminal_halfRate_of_compactFourier P hRate dRatio hdRatio hRatio
  refine ⟨d, hd, ?_⟩
  intro i D w₁ w₂ J₁ J₂ hJ₁ hJ₂ hc₁ hc₂
  obtain ⟨f₁, hf₁⟩ := exists_packet8ProfileFourier_eq hJ₁ hc₁
  obtain ⟨f₂, hf₂⟩ := exists_packet8ProfileFourier_eq hJ₂ hc₂
  simpa only [hf₁, hf₂] using h i w₁ w₂ f₁ f₂ (hf₁.symm ▸ hc₁) (hf₂.symm ▸ hc₂)

end TiltedIsing.Impl.RG.Weak51.WardMerger
