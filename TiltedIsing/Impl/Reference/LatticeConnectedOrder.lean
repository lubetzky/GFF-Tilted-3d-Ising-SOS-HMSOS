-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeReconstructedWord
public import TiltedIsing.Impl.Reference.LatticeMixedNormalized
import TiltedIsing.Impl.Reference.LatticeSamplerGeometry
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedShells
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import TiltedIsing.Impl.Reference.NativeSuccessorMixedOrder
import all TiltedIsing.Impl.Reference.LatticeConnectedReconstruction
import all TiltedIsing.Impl.Reference.LatticeSamplingDifference
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import Mathlib.Tactic

/-! # Signed native connected orders reconstructed on the lattice -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem reconstructRow_coeff_integrable {J : Type*} [Fintype J]
    (P : J → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : J → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ‖P i x z‖ₑ) ≤ B i)
    (U : VectorMeasure (J → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    Integrable (fun z : J → ℤ × ℤ =>
      ∫ᵛ x, (∏ i, P i (x i) (z i)) ∂[ContinuousLinearMap.mul ℝ ℂ; U]) Measure.count := by
  classical
  let g (z : J → ℤ × ℤ) (x : J → ℝ × ℝ) := ∏ i, P i (x i) (z i)
  have hg (z : J → ℤ × ℤ) : Measurable (g z) :=
    Finset.measurable_prod _ fun i _ => (hP i (z i)).comp (measurable_pi_apply i)
  refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_count]
  refine (ENNReal.tsum_le_tsum (fun z => reconstructRow_integral_enorm_le U (g z))).trans_lt ?_
  rw [← lintegral_tsum fun z => (hg z).enorm.aemeasurable]
  refine (lintegral_mono (g := fun _ => ∏ i, (B i : ℝ≥0∞)) fun x => ?_).trans_lt ?_
  · simp only [g, ← ofReal_norm, norm_prod,
      ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simpa only [ofReal_norm] using
      reconstructRow_tsum_prod_le (fun i z => ‖P i (x i) z‖ₑ) (fun i => B i) (fun i => hrow i (x i))
  · rw [lintegral_const, ← ENNReal.ofNNReal_finsetProd]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

/-- Absolute summability of the interpolation rows gives finite lattice
variation for every finite signed input. -/
theorem nativeJetReconstructRow_finite_of_row_le {J : Type*} [Fintype J]
    (site : ℤ × ℤ → ℝ × ℝ) (P : J → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : J → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ‖P i x z‖ₑ) ≤ B i)
    (U : VectorMeasure (J → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    IsFiniteMeasure (nativeJetReconstructRow site P U).variation := by
  have hc := reconstructRow_coeff_integrable P hP B hrow U
  unfold nativeJetReconstructRow nativeJetLatticeRowMeasure
  let : IsFiniteMeasure (Measure.count.withDensityᵥ
      (fun z : J → ℤ × ℤ =>
        ∫ᵛ x, (∏ i, P i (x i) (z i)) ∂[ContinuousLinearMap.mul ℝ ℂ; U])).variation := by
    rw [Measure.variation_withDensityᵥ hc]
    exact ⟨by simpa [MeasureTheory.withDensity_apply] using
      (hasFiniteIntegral_iff_enorm.mp hc.2)⟩
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le

/-- The signed difference can be reconstructed using only the unweighted
row bound for linearity. The weighted estimate can then be applied to
the signed difference after integration. -/
theorem nativeJetReconstructRow_sub_of_row_le {J : Type*} [Fintype J]
    (site : ℤ × ℤ → ℝ × ℝ) (P : J → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : J → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ‖P i x z‖ₑ) ≤ B i)
    (U V : VectorMeasure (J → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation] :
    nativeJetReconstructRow site P U - nativeJetReconstructRow site P V =
      nativeJetReconstructRow site P (U - V) := by
  unfold nativeJetReconstructRow
  rw [← nativeJetLatticeRowMeasure_sub _ _ _ _
    (reconstructRow_coeff_integrable P hP B hrow U)
    (reconstructRow_coeff_integrable P hP B hrow V)]
  congr 1
  funext z
  symm
  exact VectorMeasure.integral_sub_vectorMeasure
    (reconstructRow_test_integrable P hP B hrow U z)
    (reconstructRow_test_integrable P hP B hrow V z)

private theorem unweighted_row_le_of_weighted
    (R κ : ℝ) (hκ : 0 ≤ κ) (site : ℤ × ℤ → ℝ × ℝ)
    (P : (ℝ × ℝ) → ℤ × ℤ → ℂ) (B : ℝ≥0)
    (hrow : ∀ x, (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) (R • site z)) *
      ‖P x z‖ₑ) ≤ B) (x : ℝ × ℝ) :
    (∑' z, ‖P x z‖ₑ) ≤ B := by
  refine (ENNReal.tsum_le_tsum (g := fun z => ENNReal.ofReal
    (referenceUV_steinerEdgeWeight κ (R • x) (R • site z)) * ‖P x z‖ₑ) fun z => ?_).trans (hrow x)
  refine (one_mul _).symm.le.trans (mul_le_mul' (ENNReal.one_le_ofReal.mpr ?_) le_rfl)
  unfold referenceUV_steinerEdgeWeight
  exact one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (le_add_of_nonneg_right dist_nonneg)) (Real.one_le_exp (by positivity))

private theorem reconstructedOrder_mass_le {K : Type*} [Fintype K] {m : ℕ}
    (f : K → ℕ) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hR : 0 < R)
    (ζ : ℂ) (site : ℤ × ℤ → ℝ × ℝ) (P : (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ z, Measurable (fun x => P x z)) (B : ℝ≥0)
    (hrow : ∀ x, (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (R • x) (R • site z)) *
      ‖P x z‖ₑ) ≤ B)
    (U : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ k, ¬ (0 < f k ∧ Even (f k)) → U k = 0) (E : ℝ≥0∞) :
    let a := (B : ℝ) * (ρ * Real.sqrt (‖ζ‖/2))
    (∑ k, ENNReal.ofReal ((a * Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k)+m)) *
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(U k).variation) ≤
        ENNReal.ofReal (R^2) * E →
    (∑ k, nativeJetMass T κ ρ (R/2) R (dirs k)
      (ζ^(f k/2) • nativeJetReconstructRow site (fun _ => P) (U k))) ≤ 4 * (B : ℝ≥0∞)^m * E := by
  classical
  intro a hE
  let w k := ENNReal.ofReal ((a * Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k)+m)) *
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • x l) ∂(U k).variation
  have hscale : ENNReal.ofReal (4/R^2) * ENNReal.ofReal (R^2) = 4 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
    norm_num
  calc
    _ ≤ ∑ k, (B : ℝ≥0∞)^m * ENNReal.ofReal (4/R^2) * w k := by
      apply Finset.sum_le_sum
      intro k _
      by_cases hk : 0 < f k ∧ Even (f k)
      · let : Nonempty (Fin (f k) ⊕ Fin m) := ⟨.inl ⟨0, hk.1⟩⟩
        apply nativeJetMass_pretrim_le_of_reconstruction hk.2 T κ ρ R hρ hR ζ B B
        have hw := nativeJetReconstructRow_weight_le T κ R hκ site (fun _ => P)
          (fun _ => hP) (fun _ => B) (fun _ => hrow) (U k)
        simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
          pow_add] using hw
      · have hzero : nativeJetReconstructRow site (fun _ => P) (U k) = 0 := by
          rw [hU k hk]
          unfold nativeJetReconstructRow nativeJetLatticeRowMeasure
          simp only [VectorMeasure.integral_zero_vectorMeasure]
          change ((Measure.count : Measure ((Fin (f k) ⊕ Fin m) → ℤ × ℤ)).withDensityᵥ
            (0 : ((Fin (f k) ⊕ Fin m) → ℤ × ℤ) → ℂ)).map _ = 0
          rw [withDensityᵥ_zero, VectorMeasure.map_zero]
        simp [hzero, nativeJetMass]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul' le_rfl hE).trans_eq ?_
      calc
        _ = (B : ℝ≥0∞)^m * (ENNReal.ofReal (4/R^2) * ENNReal.ofReal (R^2)) * E := by ac_rfl
        _ = _ := by rw [hscale, mul_comm ((B : ℝ≥0∞)^m) 4]

/-- A normalized native connected order in the square position chart admits signed
lattice coefficients at the working degree weight and the pretrim spatial radius.
The same map acts on each aligned input, so the difference bound charges the
single changed vertex in the normalized signed order. The small outgoing plateau
condition is explicit, and the native position map has a uniform displacement bound. -/
theorem selectedNativeLatticeConnectedOrder_of_small_plateau :
    ∃ δ > (0 : ℝ),
    ∀ {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b),
    ∃ θ Γ κ₀ ρ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ρ₀ ∧
      ∀ (ρ : ℝ), ρ₀ ≤ ρ →
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let R := ((2 : ℝ)^j)⁻¹
      let e := nativeUVC3PositionEquiv (packet7C3Parameters D) (c/2) (packet7C3PositionScale_pos D)
      let d₀ := jetEnlargedSamplingRadius D (j+1)
      let site := e ∘ rgIntegerDisplacement
      ‖nativeStepRatio D g j‖ ≤ 1/2 → d₀ ≤ δ →
      ∀ {L : ℝ}, 0 < L →
      ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      ∀ (ζ : ℂ), ‖ζ‖ ≤ 17/16 →
      ∀ {r m : ℕ}, 0 < r →
      ∀ (f src : Fin (r+1) → ℕ), (∀ l, Even (f l)) →
      ∀ (β : ∀ l, Fin (f l) → Bool × Bool)
        (dirs : ∀ l, Fin (f l) → List (Fin 2)), (∀ l u, (dirs l u).length ≤ 2) →
      ∀ (keep : Fin m ≃ Σ l, Fin (src l)),
      let Inputs := ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ
      let K := ∀ l, Finset (Fin (f l))
      let M l (U : VectorMeasure ((Fin (f l) ⊕ Fin (src l)) → ℝ × ℝ) ℂ) :=
        nativeJetMass (T L) κ ρ R R (dirs l) U
      ∃ (n : K → ℕ) (γ : ∀ k, Fin (n k) → Bool × Bool)
        (d : ∀ k, Fin (n k) → List (Fin 2))
        (C₀ C : ∀ k, Inputs → VectorMeasure ((Fin (n k) ⊕ Fin m) → ℝ × ℝ) ℂ),
        (∀ k, n k = ∑ l, (k l).card) ∧ (∀ k u, (d k u).length ≤ 2) ∧
        (∀ (U : Inputs) [∀ l, IsFiniteMeasure (U l).variation],
          (∀ k, IsFiniteMeasure (C₀ k U).variation ∧ IsFiniteMeasure (C k U).variation) ∧
          (∀ k, ¬ (0 < n k ∧ Even (n k)) → C k U = 0) ∧
          (∀ (test : (q : ℕ) → (Fin q → Bool × Bool) → (Fin q → List (Fin 2)) →
              ((Fin q ⊕ Fin m) → ℝ × ℝ) → ℂ),
            (∀ q γ d, Measurable (test q γ d)) →
            (∀ q γ d, ∃ B : ℝ, ∀ y, ‖test q γ d y‖ ≤ B) →
            ∀ k, (∫ᵛ y, test (n k) (γ k) (d k) y
                ∂[ContinuousLinearMap.mul ℝ ℂ; C₀ k U]) =
              (r.factorial : ℂ)⁻¹ *
                nativeMixedLabelledTorusSubsetPair D g j L 0 β dirs keep U k test) ∧
          (∀ k (a : ℂ),
            let Q := nativeReceivingLowModeProjection c L (j+1)
            Q (nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k) (C k U)) =
              Q (rescaleEven ζ (nativeSuccessorPairedJetWord c L (T L) a (γ k) (d k) (C₀ k U)))) ∧
          (∀ k E, MeasurableSet E →
            Disjoint E (range (fun z : (Fin (n k) ⊕ Fin m) → ℤ × ℤ => site ∘ z)) →
            C k U E = 0) ∧
          (∑ k, nativeJetMass (T L) κ ρ (R/2) R (d k) (C k U)) ≤
            4 * (4/3 : ℝ≥0∞)^m * (ENNReal.ofReal θ ^ r * ∏ l, M l (U l))) ∧
        ∀ (U V : Inputs) [∀ l, IsFiniteMeasure (U l).variation]
          [∀ l, IsFiniteMeasure (V l).variation],
          (∑ k, nativeJetMass (T L) κ ρ (R/2) R (d k) (C k U - C k V)) ≤
            4 * (4/3 : ℝ≥0∞)^m * (ENNReal.ofReal θ ^ r *
              ∑ l, ∏ a, M a (if a = l then U a - V a else if a < l then U a else V a)) := by
  classical
  obtain ⟨κ₂, δ, hκ₂, hδ, Hrow⟩ := exists_nativeJetSiteCorrectedSampler_chartWeight 2 (by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro W support b s P
  obtain ⟨θ, Γ, κ₁, hθ, hΓ, hκ₁, H⟩ := selectedMixedLabelledNormalizedSubsets P
  obtain ⟨ρ₀, hρ₀, Hρ⟩ := exists_nativeJetSiteCorrectedSampler_degree Γ
  refine ⟨θ, Γ, min κ₁ κ₂, ρ₀, hθ, hΓ, lt_min hκ₁ hκ₂, hρ₀, ?_⟩
  intro ρ hρmin i g j D c T R e d₀ site hz hsmall L hL _ _ κ hκ hcap ζ hζ
    r m hr f src hf β dirs hdirs keep Inputs K M
  let B : ℝ≥0 := 4/3
  have hB : (B : ℝ≥0∞) = 4/3 := by norm_num [B, ENNReal.coe_div]
  let F x z := nativeJetSiteCorrectedSampler D (j+1) nativeJetFloorSite (e.symm x) z
  have hF z : Measurable (fun x => F x z) := siteCorrectedSampler_measurable D (j+1) e z
  have hrow (x : ℝ × ℝ) : (∑' z, ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ (R • x) (R • site z)) * ‖F x z‖ₑ) ≤ B := by
    rw [hB]
    simpa only [F, site, Function.comp_apply, e.apply_symm_apply] using
      Hrow D (j+1) hsmall e R κ (nativeJetC3Position_scaled_le_outgoingPlateau D j) hκ (hcap.trans (min_le_right _ _)) (e.symm x)
  have hunweighted := unweighted_row_le_of_weighted R κ hκ site F B hrow
  have hρ : 0 < ρ := hρ₀.trans_le hρmin
  let a := (B : ℝ) * (ρ * Real.sqrt (‖ζ‖/2))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hres : a + 4 * Real.sqrt Γ ≤ ρ := by
    have hq : Real.sqrt (‖ζ‖/2) ≤ 3/4 := by
      apply (Real.sqrt_le_left (by norm_num)).2
      linarith
    have hbase := Hρ ζ hζ
    have hinc := mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hρmin)
    have h : (4/3 : ℝ) * (ρ * Real.sqrt (‖ζ‖/2)) + 4 * Real.sqrt Γ ≤ ρ := by
      nlinarith only [hbase, hinc]
    simpa [a, B] using h
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨n, γ, d, C, hn, hd, hC, hDiff⟩ :=
    H i g j hz hL κ hκ (hcap.trans (min_le_left _ _)) hr f src hf β dirs hdirs keep
  let lift k (U : VectorMeasure ((Fin (n k) ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    ζ^(n k/2) • nativeJetReconstructRow site (fun _ => F) U
  refine ⟨n, γ, d, C, fun k U => lift k (C k U), hn, hd, ?_, ?_⟩
  · intro U _
    obtain ⟨hfin, hzero, hpair, hmass⟩ := hC U
    have hLiftFinite (k : K) : IsFiniteMeasure
        (nativeJetReconstructRow site (fun _ => F) (C k U)).variation := by
      let := hfin k
      exact nativeJetReconstructRow_finite_of_row_le site (fun _ => F)
        (fun _ => hF) (fun _ => B) (fun _ => hunweighted) (C k U)
    refine ⟨?_, ?_, hpair, ?_, ?_, ?_⟩
    · intro k
      let := hLiftFinite k
      refine ⟨hfin k, ?_⟩
      dsimp [lift]
      rw [VectorMeasure.variation_smul]
      infer_instance
    · intro k hk
      dsimp only [lift]
      rw [hzero k hk]
      unfold nativeJetReconstructRow nativeJetLatticeRowMeasure
      simp only [VectorMeasure.integral_zero_vectorMeasure]
      change ζ^(n k/2) • (((Measure.count : Measure ((Fin (n k) ⊕ Fin m) → ℤ × ℤ)).withDensityᵥ
        (0 : ((Fin (n k) ⊕ Fin m) → ℤ × ℤ) → ℂ)).map _) = 0
      rw [withDensityᵥ_zero, VectorMeasure.map_zero, smul_zero]
    · intro k a Q
      let := hfin k
      let := hLiftFinite k
      dsimp only [lift]
      rw [← nativeSuccessorPairedJetWord_rescaleEven]
      dsimp only [Q, nativeReceivingLowModeProjection]
      rw [torus_rescale, torus_rescale]
      apply congrArg (rescaleEven ζ)
      exact nativeJetSiteCorrectedSampler_receivingWord_of_row_le D (j+1) L hL a B
        (fun x => by simpa only [F, e.symm_apply_apply] using hunweighted (e x))
        (γ k) (d k) (C k U) (hLiftFinite k)
    · intro k E hE hDisjoint
      dsimp [lift]
      rw [smul_apply, nativeJetReconstructRow_apply_eq_zero_of_disjoint _ _ _ E
        hE hDisjoint, smul_zero]
    · rw [← hB]
      apply reconstructedOrder_mass_le n d (T L) κ ρ R hκ hρ.le hR ζ site F hF B hrow
        (fun k => C k U) hzero
      simpa only [M, nativeJetMass, a, mul_assoc, R, T, c, D, Pi.smul_apply] using hmass a ρ ha hres
  · intro U V _ _
    have hsub (k : K) : lift k (C k U) - lift k (C k V) = lift k (C k U - C k V) := by
      let := (hC U).1 k
      let := (hC V).1 k
      dsimp [lift]
      rw [← smul_sub, nativeJetReconstructRow_sub_of_row_le site (fun _ => F)
        (fun _ => hF) (fun _ => B) (fun _ => hunweighted)]
    simp_rw [hsub]
    rw [← hB]
    apply reconstructedOrder_mass_le n d (T L) κ ρ R hκ hρ.le hR ζ site F hF B hrow
      (fun k => C k U - C k V)
    · intro k hk
      rw [(hC U).2.1 k hk, (hC V).2.1 k hk, sub_zero]
    · simpa only [M, nativeJetMass, a, mul_assoc, R, T, c, D, Pi.smul_apply] using hDiff U V a ρ ha hres

/-- A single outer-scale condition suffices for the small outgoing plateau
at every depth on the selected member. The inverse adapted map is bounded
by the physical support constant. -/
theorem packet7R1_selectedOutgoingPlateau_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) :
    jetEnlargedSamplingRadius (packet7C3SelectedChart P i) (j+1) ≤
      max 1 (16 * support) * (s.val/2) * ((2 : ℝ)^j)⁻¹ := by
  let D := packet7C3SelectedChart P i
  let O := P.O i.1 i.2
  let F := P.fast i.1
  have hA : O.A = dressedSourceAdaptedCoordinateEquiv F.toSmall i.2 := by
    apply ContinuousLinearEquiv.ext
    funext q
    rw [(P.chart i.1 i.2).2.2.2.2.1 q]
    change physicalDispersionCoordinateMap
        (dressedDispersionSourceFamilySetup F.toSmall.toSourceFamily
          (F.toSmall.sourceParameter i.2)) q =
      dressedSourceAdaptedCoordinateMap F.toSmall i.2 q
    rw [show F.toSmall.sourceParameter i.2 = i.2 from Subtype.ext rfl]
    simp [physicalDispersionCoordinateMap, dressedSourceAdaptedCoordinateMap,
      physicalDispersionLinearPlusCLM_apply]
  have hmatrix : (dressedSourceChartControl F.source).matrixBound ≤ support :=
    (le_add_of_nonneg_right (dressedSourcePointEstimate F.source).pointBound_pos.le).trans
      ((P.support_eq i.1).le)
  have hinv : ‖O.A.symm.toContinuousLinearMap‖ ≤ 8 * support := by
    rw [hA]
    refine (dressedSourceAdaptedCoordinateEquiv_inverse_norm_le _ _).trans ?_
    rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
    change 2 * (4 * (dressedSourceChartControl F.source).matrixBound) ≤ 8 * support
    linarith only [hmatrix]
  have hInD : ‖jetAdaptedMomentumInverse D‖ ≤ 16 * support := by
    refine (jetAdaptedMomentumInverse_norm_le D).trans ?_
    change 2 * ‖O.A.symm.toContinuousLinearMap‖ ≤ 16 * support
    linarith only [hinv]
  have hs := congrArg (fun a => a.val/2) (P.chart i.1 i.2).1
  change D.shell.dStar.val = s.val/2 at hs
  change jetEnlargedSamplingRadius D (j+1) ≤ _
  unfold jetEnlargedSamplingRadius
  have hscale : 2 * infraredScale D.shell (j+1) = (s.val/2) * ((2 : ℝ)^j)⁻¹ := by
    unfold infraredScale
    rw [hs, pow_succ, div_mul_eq_div_div]
    ring
  simp only [hscale, mul_assoc]
  exact mul_le_mul_of_nonneg_right (max_le_max le_rfl hInD) (by positivity [s.property])

end TiltedIsing.Impl.Reference.Packet7R1
