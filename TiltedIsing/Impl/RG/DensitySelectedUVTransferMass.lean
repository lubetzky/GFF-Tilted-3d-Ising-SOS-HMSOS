-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedSeedMarkedRep
public import TiltedIsing.Impl.Reference.NativeUVWordFamily
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.NativeUVMarkedPeriodDegreeReserve
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import all TiltedIsing.Impl.Reference.NativeUVWordReconstruction
import all TiltedIsing.Impl.Reference.NativeUVProbeBound
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic

/-! # Positive-order UV mass for moving density insertions -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The selected positive UV orders have one common degree-weighted mass
at every source transfer. Their restored Fourier tests give the cutoff
limit after removing the zeroth order of the calibrated insertion. -/
theorem selectedNativeUVTransfer_positiveOrders_mass_and_limit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ > 0, ∀ ρ : ℝ, 1 ≤ ρ → ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := c/2*L
      let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      ∀ [Fact (0 < T)] [Fact (0 < (1 : ℝ)*T)],
      ∃ μ : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ,
        nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
          (fun _ _ => []) μ ≤ ENNReal.ofReal (C*‖g‖) ∧
        ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card ∧ Even u.card),
          let A (p : ℤ × ℤ) : ℂ := if p = n then 1 else 0
          let read (r : ℕ) (β : Fin u.card → Bool × Bool) :=
            ∫ᵛ y, packet7C3WardRetainedTest c L T a u β
              (fun _ : Fin 1 => packet7C3WardSpatialProfile T {n} A) y
              ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ ⟨⟨u.card, hu⟩, r, β⟩)]
          (∀ β, Summable (fun r => ‖read r β‖)) ∧ Tendsto (fun N : ℤ =>
            (basis _).coord u (nativeUVCalibratedTransferInsertion D g w L N n) -
            (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ *
              nativeUVRawOrder D g L N 0 (fun _ : Fin 1 => w) (fun _ => A) u)
            atTop (𝓝 (∑' r, ∑ β, read r β)) := by
  let x := s.val / (4 * (1 + b * s.val))
  have hx : 0 < x := by unfold x; positivity [s.property, P.hb]
  let K := Set.Icc x (1/2)
  have hpos : K ⊆ Set.Ioi 0 := fun _ hz => hx.trans_le hz.1
  obtain ⟨η, hη, hDegree⟩ :=
    nativeUV_markedPeriodMass_with_degreeReserve_on_compact K isCompact_Icc hpos
  let κ := η/2
  refine ⟨κ, half_pos hη, ?_⟩
  intro ρ hρ₁
  obtain ⟨d₀, C₀, hd₀, hC₀, hMass⟩ := hDegree ρ hρ₁
  obtain ⟨γ, hγ, hRead⟩ :=
    nativeUVRawOrder_shiftedPositiveSeries_cutoff_on_compact K isCompact_Icc hpos
  obtain ⟨ε, hε, hVac⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hpos
  obtain ⟨r, hr, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  let d := min r (s.val^2 * min d₀ (min γ (ε/2)))
  let C := (x*s.val)⁻¹ * (C₀ / s.val^2)
  refine ⟨d, 2*C, lt_min hr (mul_pos (pow_pos s.property _) (lt_min hd₀ (lt_min hγ (half_pos hε)))), by positivity [s.property], ?_⟩
  intro i D c
  let p := packet7C3Parameters D
  let σ := c/2
  have hWidth : σ ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  obtain ⟨hσ, k, hk, top, htop⟩ := packet7C3_selectedTopCarrier D
  filter_upwards [eventually_ge_atTop σ⁻¹, eventually_gt_atTop (0 : ℝ)] with L hLs hL
  intro g hg w T a _ _
  have hSide : 1 ≤ σ*L := by
    rw [inv_eq_one_div] at hLs
    simpa only [mul_comm] using (div_le_iff₀ hσ).mp hLs
  have hΔ : s.val^2 ≤ p.discriminant :=
    p.sqrtDisc_sq ▸ pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
  have hnorm : ‖(p.discriminant : ℂ)‖ = p.discriminant :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg p.discriminant_pos.le)
  let z := g / (p.discriminant : ℂ)
  have hz : ‖z‖ < min d₀ (min γ (ε/2)) := by
    change ‖g / (p.discriminant : ℂ)‖ < _
    rw [norm_div, hnorm]
    apply (div_lt_iff₀ p.discriminant_pos).mpr
    calc
      ‖g‖ < s.val^2 * min d₀ (min γ (ε/2)) :=
        (mem_ball_zero_iff.mp hg).trans_le (min_le_right _ _)
      _ ≤ p.discriminant * min d₀ (min γ (ε/2)) :=
        mul_le_mul_of_nonneg_right hΔ (lt_min hd₀ (lt_min hγ (half_pos hε))).le
      _ = _ := mul_comm _ _
  have hzg : ‖z‖ ≤ ‖g‖ / s.val^2 := by
    change ‖g / (p.discriminant : ℂ)‖ ≤ _
    rw [norm_div, hnorm]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity [s.property]) hΔ
  have hg' : g ∈ Metric.ball (0 : ℂ) r :=
    mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hg).trans_le (min_le_left _ _))
  obtain ⟨_, _, hcal⟩ := hGuard i w g hg'
  let ω := fun _ : Fin 1 => decide (w = 1)
  let cal := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  let q : ℂ := ((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹
  have hVac' : ∀ᶠ M : ℕ in atTop, ∀ t ∈ Metric.closedBall (0 : ℂ) (3/2 : ℝ),
      scalarPart (gmt20NativeUVWeight p packet7C3UVProfile c packet7Gaussian
        (t*g) L ((M : ℤ)+k+1)) ≠ 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
    intro t ht
    rw [packet7C3WardUVVacuum_eq_transported D L hL k hσ hk top M hM (htop L hL M)]
    apply hVac ⟨σ,hWidth⟩ T (mul_pos hσ hL) hSide top M _
    change ‖(t*g) / (p.discriminant : ℂ)‖ ≤ ε
    rw [mul_div_assoc, norm_mul]
    have hzε := hz.trans_le ((min_le_right d₀ _).trans (min_le_right γ _))
    have ht' := mem_closedBall_zero_iff.mp ht
    nlinarith only [mul_le_mul ht' hzε.le (norm_nonneg _) (by positivity : (0 : ℝ) ≤ 3/2), hε]
  obtain ⟨U, hLim, hBudget⟩ := hMass ⟨σ,hWidth⟩ T (mul_pos hσ hL) hSide
  let V f hf β r := U f hf ω β r
  have hEtv f hf β r : Tendsto (fun M : ℕ =>
      VectorMeasure.etvDist (V f hf β (r+1))
        (nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ top 0 M (r+1) ω β (.inr 0)))
      atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hLim f hf ω β (r+1) top) (fun _ => zero_le)
    intro M
    change (V f hf β (r+1) - nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ
      top 0 M (r+1) ω β (.inr 0)).variation univ ≤ _
    rw [← lintegral_one (μ := (V f hf β (r+1) -
      nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ top 0 M (r+1) ω β (.inr 0)).variation)]
    exact lintegral_mono fun _ => nativeUVWeight_one_le η hη.le _
  let finite f hf β r : IsFiniteMeasure (V f hf β (r+1)).variation := by
    obtain ⟨M, hM⟩ := ((hEtv f hf β r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    let nonemptyVertices : Nonempty (Fin ((r+1)+1)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨_, _, _, _, _, _, Hpot⟩ := nativeUVTorusPotential_uniformBounds σ 0 hσ le_rfl
    let A := nativeUVC3TopCoefficient T σ (mul_pos hσ hL) hσ top 0 M (r+1) ω β (.inr 0)
    have hA : IsFiniteMeasure A.variation :=
      topCoefficient_finiteVariation T (mul_pos hσ hL) σ hσ
        (Hpot T (mul_pos hσ hL) hSide).continuous top 0 M ω β (.inr 0)
    exact finiteVariation_of_etvDist_lt_top _ A hM
  have hMass' := nativeUVMarkedMeasure_mass_le T κ ρ (half_pos hη).le z q V
  have hBudget' := hBudget z (hz.le.trans (min_le_left _ _))
  have hq : ‖q‖ₑ ≤ ENNReal.ofReal (x*s.val)⁻¹ := by
    have hq' : ‖q‖ = (σ*p.sqrtDisc)⁻¹ := by
      change ‖((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹‖ = _
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hσ p.sqrtDisc_pos).le]
    rw [← ofReal_norm, hq']
    exact ENNReal.ofReal_le_ofReal ((inv_le_inv₀ (mul_pos hσ p.sqrtDisc_pos)
      (mul_pos hx s.property)).mpr (mul_le_mul hWidth.1
        (packet7C3SelectedChart_sqrtDisc_ge P i) s.property.le hσ.le))
  have hBound : nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
      (fun _ _ => []) (nativeUVMarkedMeasure z q V) ≤ ENNReal.ofReal (C*‖g‖) := by
    refine hMass'.trans ?_
    have he : 2*κ = η := by dsimp [κ]; ring
    rw [he]
    refine (mul_le_mul' hq (le_trans ?_ hBudget')).trans ?_
    · apply ENNReal.tsum_le_tsum
      intro r
      apply mul_le_mul' le_rfl
      apply ENNReal.tsum_le_tsum
      intro f
      split_ifs with hf
      · apply mul_le_mul' le_rfl
        exact Finset.single_le_sum (f := fun χ => ∑ β, ∫⁻ y,
          nativeUVWeight η (referenceUV_toSquareTorus T ∘ y) ∂(U f hf χ β (r+1)).variation)
          (fun _ _ => zero_le) (Finset.mem_univ ω)
      · rfl
    · rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_pos hx s.property).le)]
      apply ENNReal.ofReal_le_ofReal
      unfold C
      calc
        _ ≤ (x*s.val)⁻¹ * (C₀ * (‖g‖ / s.val^2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hzg hC₀.le)
            (inv_nonneg.mpr (mul_pos hx s.property).le)
        _ = _ := by ring
  let μ := nativeUVMarkedMeasure z (cal*q) V
  have hμ : nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) T κ ρ 1 1
      (fun _ _ => []) μ ≤ ENNReal.ofReal ((2*C)*‖g‖) := by
    have he (l : NativeUVMarkedIndex) : μ l = cal • nativeUVMarkedMeasure z q V l := by
      simp only [μ, nativeUVMarkedMeasure, smul_smul]
      congr 1
      ring
    simp only [he, nativeJetFamilyMass, nativeJetMass_smul_eq, ENNReal.tsum_mul_left]
    have hc : ‖cal‖ₑ ≤ 2 := by
      simpa only [← ofReal_norm, ← ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hcal
    refine (mul_le_mul' hc hBound).trans ?_
    change 2 * ENNReal.ofReal (C*‖g‖) ≤ ENNReal.ofReal ((2*C)*‖g‖)
    rw [← ENNReal.ofReal_ofNat (2 : ℕ), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C]
    exact le_of_eq (by ring)
  refine ⟨μ, hμ, ?_⟩
  intro n u hu A read
  let F (r : ℕ) := ∑ β, read r β
  let momentum (m : ℤ × ℤ) := p.chart (packet7C3WardPeriodicMode L m)
  let J (y : ℝ × ℝ) : ℂ := if y = momentum n then (L : ℂ)^2 else 0
  have hJ : HasCompactSupport J := by
    apply exists_compact_iff_hasCompactSupport.mp
    exact ⟨{momentum n}, isCompact_singleton, fun y hy => ite_eq_right (by simpa using hy)⟩
  have hmom : Function.Injective momentum := by
    intro i j hij
    have h := congrArg p.chartInv hij
    change p.chartInv (p.chart _) = p.chartInv (p.chart _) at h
    simp only [GMT20Parameters.chartInv_chart, packet7C3WardPeriodicMode] at h
    have hScale : 2 * Real.pi / L ≠ 0 := ne_of_gt (by positivity)
    have hCast := smul_right_injective (ℝ × ℝ) hScale h
    exact Prod.ext (Int.cast_injective (congrArg Prod.fst hCast))
      (Int.cast_injective (congrArg Prod.snd hCast))
  have hFourier : packet7C3WardPeriodizedFourier D L J = A := by
    funext m
    change ((L : ℂ)^2)⁻¹ * J (momentum m) = A m
    simp only [J, hmom.eq_iff, A]
    split_ifs
    · exact inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne'))
    · exact mul_zero _
  have hzγ : ‖g / (p.discriminant : ℂ)‖ < γ :=
    hz.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨B, hB, hDom, v, hv⟩ := hRead D hWidth L hL hSide 1 (by decide : 0 < 1 + 1)
    (fun _ : Fin 1 => w) (fun _ => J) (fun _ => hJ) u hu.1 g hzγ
  let G (N : ℤ) (r : ℕ) := nativeUVRawOrder D g L N (r+1) (fun _ : Fin 1 => w) (fun _ => A) u
  have hDom' : ∀ᶠ N : ℤ in atTop, ∀ r, ‖G N r‖ ≤ B r := by
    simpa only [G, hFourier] using hDom
  have hv' (r : ℕ) : Tendsto (fun N => G N r) atTop (𝓝 (v r)) := by
    simpa only [G, hFourier] using hv r
  have hvSum : Summable v :=
    (hB.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun r => le_of_tendsto (hv' r).norm (hDom'.mono fun _ h => h r))).of_norm
  let N (M : ℕ) := (M : ℤ) + k + 1
  have hN : Tendsto N atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop ((m - k - 1).toNat)] with M hM
    dsimp only [N]
    omega
  let test (β : Fin u.card → Bool × Bool) :=
    packet7C3WardRetainedTest c L T a u β
      (fun _ : Fin 1 => packet7C3WardSpatialProfile T {n} A)
  have hAbs (β : Fin u.card → Bool × Bool) : Summable (fun r : ℕ =>
      ‖∫ᵛ y, test β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T (μ ⟨⟨u.card, hu⟩, r, β⟩)]‖) := by
    obtain ⟨_, K₀, hK₀⟩ := packet7C3WardRetainedTest_measurable_bounded c L T a u β
      (fun _ : Fin 1 => packet7C3WardSpatialProfile T {n} A)
      (fun _ => packet7C3WardSpatialProfile_continuous T {n} A)
    let l (r : ℕ) : NativeUVMarkedIndex := ⟨⟨u.card, hu⟩, r, β⟩
    let area := (volume : Measure (ReferenceUVSquareTorus T)) univ
    have hArea : area < ⊤ := measure_lt_top _ _
    have hMass' : (∑' r, nativeJetMass T κ ρ 1 1 (fun _ => []) (μ (l r))) < ⊤ := by
      have hinj : Function.Injective l := by
        intro r t h
        exact congrArg (fun j : NativeUVMarkedIndex => j.2.1) h
      exact (ENNReal.tsum_comp_le_tsum_of_injective hinj (fun j =>
        nativeJetMass T κ ρ 1 1 (fun _ => []) (μ j))).trans_lt
        (hμ.trans_lt ENNReal.ofReal_lt_top)
    apply tsum_enorm_ne_top_iff_summable_norm.mp
    have hRow (r : ℕ) :
        ‖∫ᵛ y, test β y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_restoreCoefficient T (μ (l r))]‖ₑ ≤
          (ENNReal.ofReal K₀ * area) * nativeJetMass T κ ρ 1 1 (fun _ => []) (μ (l r)) := by
      let U := μ (l r)
      have : IsFiniteMeasure U.variation := by
        dsimp only [U, μ, nativeUVMarkedMeasure, l]
        rw [VectorMeasure.variation_smul]
        have := finite u.card hu β r
        infer_instance
      have hVar : (referenceUV_restoreCoefficient T U).variation univ ≤
          area * U.variation univ := by
        refine (referenceUV_restoreCoefficient_variation_le T U univ).trans_eq ?_
        rw [Measure.map_apply (referenceUV_restoreLift_measurable T) MeasurableSet.univ,
          Set.preimage_univ, Measure.prod_apply MeasurableSet.univ]
        simp only [Set.preimage_univ, lintegral_const, area]
        exact mul_comm _ _
      have hWeight : U.variation univ ≤ nativeJetMass T κ ρ 1 1 (fun _ => []) U := by
        rw [nativeJetMass]
        simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_mul, one_smul]
        refine le_trans ?_ (le_mul_of_one_le_left' ?_)
        · simpa only [lintegral_one] using lintegral_mono (μ := U.variation)
            (referenceUV_torusSteinerWeight_one_le T κ (half_pos hη).le)
        · exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ hρ₁)
      have hInt := VectorMeasure.enorm_integral_le_of_enorm_le_const
        (μ := referenceUV_restoreCoefficient T U) (B := ContinuousLinearMap.mul ℝ ℂ) (f := test β)
        (C := ENNReal.ofReal K₀) (Filter.Eventually.of_forall fun y => by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hK₀ y))
      simp only [ContinuousLinearMap.opENorm_mul, mul_one] at hInt
      refine hInt.trans ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (hVar.trans (mul_le_mul' le_rfl hWeight))
    have h := ENNReal.tsum_le_tsum hRow
    rw [ENNReal.tsum_mul_left] at h
    exact (h.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hArea)
      hMass')).ne
  have hF (r : ℕ) : cal * v r = F r := by
    have hOrder := nativeUVRawOrder_tendsto_of_pinnedLimits D g L hL k hσ hk hSide top (htop L hL)
      w {n} A (fun m hm => ite_eq_right (by simpa using hm)) (r+1) u
      (fun β => V u.card hu β (r+1)) (fun β => finite u.card hu β r)
      (fun β => hEtv u.card hu β r)
    have he := tendsto_nhds_unique ((hv' r).comp hN) hOrder
    change v r = (z^(r+1) *
      ((σ : ℂ) * (L : ℂ)^2 / ((p.sqrtDisc : ℂ) * (T : ℂ)^2))) *
      ∑ β, ∫ᵛ y, test β y
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (V u.card hu β (r+1))] at he
    rw [nativeUVInteraction_pinnedFactor_eq σ L p.sqrtDisc hσ hL p.sqrtDisc_pos] at he
    rw [he, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    let U := V u.card hu β (r+1)
    have : IsFiniteMeasure U.variation := finite u.card hu β r
    have : IsFiniteMeasure (referenceUV_restoreCoefficient T U).variation :=
      isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
    obtain ⟨hm, K₀, hK₀⟩ := packet7C3WardRetainedTest_measurable_bounded c L T a u β
      (fun _ : Fin 1 => packet7C3WardSpatialProfile T {n} A)
      (fun _ => packet7C3WardSpatialProfile_continuous T {n} A)
    change (cal * (z^(r+1)*q)) * (∫ᵛ y, test β y
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T U]) =
      ∫ᵛ y, test β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient T ((z^(r+1)*(cal*q)) • U)]
    rw [referenceUV_restoreCoefficient_smul, pair_smul_coefficient _ _ hm K₀ hK₀]
    congr 1
    ring
  have hSum := (hvSum.hasSum.mul_left cal).congr_fun fun r => (hF r).symm
  refine ⟨hAbs, ?_⟩
  change Tendsto _ atTop (𝓝 (∑' r, F r))
  rw [hSum.tsum_eq]
  refine ((tendsto_tsum_of_dominated_convergence hB hv' hDom').const_mul cal).congr' ?_
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hVac'
  filter_upwards [eventually_ge_atTop (N M₀), hDom'] with Q hQ hDomQ
  let M := (Q-k-1).toNat
  have hMQ : N M = Q := by dsimp [N, M] at *; omega
  have hMM : M₀ ≤ M := by dsimp [N, M] at *; omega
  have hV := hM₀ M hMM
  change ∀ t ∈ closedBall (0 : ℂ) (3/2 : ℝ), scalarPart
    (gmt20NativeUVWeight p packet7C3UVProfile c packet7Gaussian (t*g) L (N M)) ≠ 0 at hV
  rw [hMQ] at hV
  have h := nativeUVCalibratedTransferInsertion_coord_hasSum_orders_of_vacuum D g w hL Q n u
    (Finset.card_pos.mp (by omega : 0 < u.card)) hV
  have hTail := (hasSum_nat_add_iff' 1).mpr h
  simp only [Finset.range_one, Finset.sum_singleton] at hTail
  have hG : Summable (G Q) :=
    (hB.of_nonneg_of_le (fun _ => norm_nonneg _) hDomQ).of_norm
  exact (hG.hasSum.mul_left cal).unique hTail

end TiltedIsing.Impl.Reference.Packet7R1
