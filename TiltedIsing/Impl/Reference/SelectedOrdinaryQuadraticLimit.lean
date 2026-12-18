-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistoryPointwise
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import Mathlib.Tactic

/-! # Kinetic limits of signed ordinary receiving coefficients -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private abbrev PairPositions := (Fin 2 ⊕ Fin 0) → ℝ × ℝ

private def pairDisplacement (x : PairPositions) : ℝ × ℝ := x (.inl 1) - x (.inl 0)

private theorem pairDisplacement_continuous : Continuous pairDisplacement :=
  (continuous_apply _).sub (continuous_apply _)

private theorem pairKineticPhase_continuous (T : ℝ) :
    Continuous (nativeKineticPhaseTwo T ∘ pairDisplacement) := by
  unfold nativeKineticPhaseTwo twoPointFourierPhase dot
  fun_prop (disch := exact pairDisplacement_continuous)

private theorem pairKineticPhase_bounded (T : ℝ) (x : PairPositions) :
    ‖nativeKineticPhaseTwo T (pairDisplacement x)‖ ≤ |T / (4 * Real.pi)| * 4 := by
  have h (n : ℤ × ℤ) :
      ‖twoPointFourierPhase (adaptedMode T n) (pairDisplacement x)‖ = 1 := by
    simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  rw [nativeKineticPhaseTwo, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl) |>.trans_eq ?_
  norm_num [h]

private theorem pairKineticPhase_weightedPow_le {T : ℝ} [Fact (0 < T)] (r : ℝ)
    (hr : 0 < r) (κ : ℝ) (hκ : 0 ≤ κ) [Fact (0 < r*T)]
    (p : ℕ) (hp : p ≤ 2) (x : PairPositions) :
    ‖nativeKineticPhaseTwo T (pairDisplacement x)‖ₑ ^ p ≤
      ENNReal.ofReal (r⁻¹ ^ p) *
        referenceUV_torusSteinerWeight (r*T) κ (fun l => r • x l) := by
  let d := ‖referenceUV_toSquareTorus T (pairDisplacement x)‖
  let q (l : Fin 2 ⊕ Fin 0) := referenceUV_toSquareTorus (r*T) (r • x l)
  have hdist : dist (q (.inl 1)) (q (.inl 0)) = r*d := by
    rw [dist_eq_norm]
    change ‖referenceUV_toSquareTorus (r*T) (r • x (.inl 1)) -
      referenceUV_toSquareTorus (r*T) (r • x (.inl 0))‖ = _
    rw [← show referenceUV_toSquareTorus (r*T) (r • x (.inl 1) - r • x (.inl 0)) =
      referenceUV_toSquareTorus (r*T) (r • x (.inl 1)) -
        referenceUV_toSquareTorus (r*T) (r • x (.inl 0)) from
      Prod.ext (AddCircle.coe_sub _ _ _) (AddCircle.coe_sub _ _ _), ← smul_sub]
    change ‖referenceUV_toSquareTorus (r*T) (r • pairDisplacement x)‖ = r*d
    simp only [d, referenceUV_toSquareTorus, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.norm_def, AddCircle.norm_coe_mul, abs_of_pos hr]
    exact (mul_max_of_nonneg _ _ hr.le).symm
  have hweight : ENNReal.ofReal ((r*d)^p) ≤
      referenceUV_torusSteinerWeight (r*T) κ (fun l => r • x l) := by
    classical
    let S := Finset.univ.image q
    have hS : S.Nonempty := Finset.univ_nonempty.image _
    have hdiam : r*d ≤ Metric.diam (↑S : Set (ReferenceUVSquareTorus (r*T))) := by
      rw [← hdist]
      exact Metric.dist_le_diam_of_mem S.finite_toSet.isBounded
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    apply ENNReal.ofReal_le_ofReal
    change (r*d)^p ≤ referenceUV_steinerWeight κ S
    unfold referenceUV_steinerWeight
    exact ((pow_le_pow_left₀ (by positivity [show 0 ≤ d from norm_nonneg _])
      (hdiam.trans (by linarith)) p).trans
      (pow_le_pow_right₀ (by linarith [Metric.diam_nonneg (s := (↑S : Set (ReferenceUVSquareTorus (r*T))))]) hp)).trans
      (le_mul_of_one_le_right (by positivity)
        (Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg S hS])))
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  refine (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (norm_nativeKineticPhaseTwo_le_torus Fact.out _) p)).trans ?_
  refine le_trans ?_ (mul_le_mul' le_rfl hweight)
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]

private theorem pairKineticPhase_integral_eq_mesh (T : ℝ)
    (μ : VectorMeasure PairPositions ℂ) [IsFiniteMeasure μ.variation] :
    (∫ᵛ x, nativeKineticPhaseTwo T (pairDisplacement x) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      twoPointFourierMeshTwo T (μ.map pairDisplacement) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let f (n : ℤ × ℤ) := twoPointFourierPhase (adaptedMode T n)
  have hf (n : ℤ × ℤ) : Continuous (f n) := by unfold f twoPointFourierPhase dot; fun_prop
  have hInt (n : ℤ × ℤ) : μ.Integrable (f n ∘ pairDisplacement) :=
    Integrable.of_bound ((hf n).comp pairDisplacement_continuous).aestronglyMeasurable 1
      (ae_of_all _ fun x => by
        simp [f, twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I])
  have hMap (n : ℤ × ℤ) : twoPointFourier (μ.map pairDisplacement) (adaptedMode T n) =
      ∫ᵛ x, f n (pairDisplacement x) ∂[B; μ] :=
    VectorMeasure.integral_map pairDisplacement_continuous.measurable (hf n).aestronglyMeasurable (hInt n)
  unfold twoPointFourierMeshTwo
  simp_rw [hMap]
  change (∫ᵛ x, (T / (4 * Real.pi)) • (((f (0,0) ∘ pairDisplacement -
      f (0,-1) ∘ pairDisplacement) + f (-1,0) ∘ pairDisplacement -
      f (-1,-1) ∘ pairDisplacement) x) ∂[B; μ]) = _
  rw [VectorMeasure.integral_fun_smul,
    VectorMeasure.integral_sub (((hInt (0,0)).sub (hInt (0,-1))).add (hInt (-1,0))) (hInt (-1,-1)),
    VectorMeasure.integral_add ((hInt (0,0)).sub (hInt (0,-1))) (hInt (-1,0)),
    VectorMeasure.integral_sub (hInt (0,0)) (hInt (0,-1))]
  rfl

/-- The signed kinetic mesh of a retained quadratic coefficient converges
to its plane first moment. A uniform weighted torus mass suffices for
the moving coefficient. No rate of total-variation convergence in the
period is needed. The radius factor is measured on the receiving shell. -/
theorem selectedOrdinaryQuadraticPhase_tendsto
    (t r κ M : ℝ) (ht : 0 < t) (hr : 0 < r) (hκ : 0 ≤ κ)
    (μ : ℝ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation]
    (hν : Integrable (fun x => ‖x (.inl 1) - x (.inl 0)‖^2) ν.variation)
    (hVar : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0))
    (hMass : ∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
        ∂(μ L).variation) ≤ ENNReal.ofReal M) :
    Tendsto (fun L => ∫ᵛ x, nativeKineticPhaseTwo (t*L) (x (.inl 1) - x (.inl 0))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ L]) atTop
      (𝓝 (twoPointFourierFirstMomentTwo (ν.map (fun x => x (.inl 1) - x (.inl 0))))) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (L : ℝ) := nativeKineticPhaseTwo (t*L) ∘ pairDisplacement
  let N := ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal M +
    ∫⁻ x, ENNReal.ofReal (‖pairDisplacement x‖^2) ∂ν.variation
  have hνFinite : (∫⁻ x, ENNReal.ofReal (‖pairDisplacement x‖^2) ∂ν.variation) < ⊤ := by
    simpa only [pairDisplacement, ← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using
      (hasFiniteIntegral_iff_enorm.mp hν.hasFiniteIntegral)
  have hN : N ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top, hνFinite.ne⟩
  have hMeasure : IsFiniteMeasure (ν.map pairDisplacement).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hMoment : Integrable (fun x : ℝ × ℝ => ‖x‖^2) (ν.map pairDisplacement).variation :=
    ((integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      pairDisplacement_continuous.measurable.aemeasurable).2 hν).mono_measure
        VectorMeasure.variation_map_le
  have hFixed : Tendsto (fun L => ∫ᵛ x, F L x ∂[B; ν]) atTop
      (𝓝 (twoPointFourierFirstMomentTwo (ν.map pairDisplacement))) :=
    ((twoPointFourierMeshTwo_tendsto_firstMoment _ hMoment).comp
      (tendsto_id.const_mul_atTop ht)).congr fun L =>
        (pairKineticPhase_integral_eq_mesh (t*L) ν).symm
  have hDifference : Tendsto (fun L => (∫ᵛ x, F L x ∂[B; μ L]) -
      ∫ᵛ x, F L x ∂[B; ν]) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero, tendsto_order]
    refine ⟨fun a ha => (not_lt_zero ha).elim, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hδN⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ * N < ε/2 := by
      have hcont : Tendsto (fun d : ℝ => ENNReal.ofReal d * N) (𝓝[>] 0) (𝓝 0) := by
        simpa only [ENNReal.ofReal_zero, zero_mul] using
          ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)) (Or.inr hN)
      have hpos : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
      exact ((hcont.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))).and hpos).exists.imp
        fun _ h => ⟨h.2, h.1⟩
    have hSmall : Tendsto (fun L => ENNReal.ofReal ((4*δ)⁻¹) * VectorMeasure.etvDist (μ L) ν)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hVar (Or.inr ENNReal.ofReal_ne_top)
    filter_upwards [hMass, eventually_gt_atTop (0 : ℝ),
      hSmall.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne'))] with L hMass hL hSmall
    let T := t*L
    have hT : 0 < T := mul_pos ht hL
    let periodPositive : Fact (0 < T) := ⟨hT⟩
    let scaledPeriodPositive : Fact (0 < r*T) := ⟨mul_pos hr hT⟩
    have hInt (σ : VectorMeasure PairPositions ℂ) [IsFiniteMeasure σ.variation] :
        σ.Integrable (F L) :=
      Integrable.of_bound (pairKineticPhase_continuous T).aestronglyMeasurable _
        (ae_of_all _ (pairKineticPhase_bounded T))
    have hμSq : (∫⁻ x, ‖F L x‖ₑ^2 ∂(μ L).variation) ≤
        ENNReal.ofReal (r⁻¹ ^ 2) * ENNReal.ofReal M := by
      refine (lintegral_mono (pairKineticPhase_weightedPow_le r hr κ hκ 2 le_rfl)).trans ?_
      let W (x : PairPositions) := referenceUV_torusSteinerWeight (r*T) κ (fun l => r • x l)
      have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
        (Measurable.of_eval fun k => (measurable_pi_apply k).const_smul r)
      change (∫⁻ x, ENNReal.ofReal (r⁻¹ ^ 2) * W x ∂(μ L).variation) ≤ _
      rw [lintegral_const_mul _ hW]
      exact mul_le_mul' le_rfl (hMass hT)
    have hνSq : (∫⁻ x, ‖F L x‖ₑ^2 ∂ν.variation) ≤
        ∫⁻ x, ENNReal.ofReal (‖pairDisplacement x‖^2) ∂ν.variation := by
      apply lintegral_mono
      intro x
      change ‖F L x‖ₑ^2 ≤ ENNReal.ofReal (‖pairDisplacement x‖^2)
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        ((norm_nativeKineticPhaseTwo_le hT _).trans (show |(pairDisplacement x).2| ≤ ‖pairDisplacement x‖ by
          rw [← Real.norm_eq_abs]
          exact norm_snd_le (pairDisplacement x))) 2)
    let σ := (μ L - ν).variation
    have hSq : (∫⁻ x, ‖F L x‖ₑ^2 ∂σ) ≤ N := by
      refine (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans ?_
      rw [lintegral_add_measure]
      exact add_le_add hμSq hνSq
    have hB : ‖B‖ₑ ≤ 1 := by
      simpa only [← ofReal_norm, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    rw [← VectorMeasure.integral_sub_vectorMeasure (hInt (μ L)) (hInt ν)]
    refine lt_of_le_of_lt ?_ (by simpa only [ENNReal.add_halves] using ENNReal.add_lt_add hδN hSmall)
    calc
      _ ≤ ‖B‖ₑ * ∫⁻ x, ‖F L x‖ₑ ∂σ :=
        VectorMeasure.enorm_integral_le_lintegral_enorm
      _ ≤ ∫⁻ x, ENNReal.ofReal δ * ‖F L x‖ₑ^2 + ENNReal.ofReal ((4*δ)⁻¹) ∂σ := by
        refine (mul_le_of_le_one_left' hB).trans (lintegral_mono fun x => ?_)
        change ‖F L x‖ₑ ≤ ENNReal.ofReal δ * ‖F L x‖ₑ^2 + ENNReal.ofReal ((4*δ)⁻¹)
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul hδ.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have he : (4*δ)⁻¹ * (4*δ) = 1 := inv_mul_cancel₀ (by positivity)
        apply le_of_mul_le_mul_right _ (by positivity : 0 < 4*δ)
        nlinarith only [sq_nonneg (2*δ*‖F L x‖-1), he]
      _ ≤ ENNReal.ofReal δ * N + ENNReal.ofReal ((4*δ)⁻¹) * VectorMeasure.etvDist (μ L) ν := by
        have hMeas : Measurable (fun x => ‖F L x‖ₑ^2) :=
          (pairKineticPhase_continuous T).measurable.enorm.pow_const 2
        rw [lintegral_add_left (f := fun x => ENNReal.ofReal δ * ‖F L x‖ₑ^2)
          (measurable_const.mul hMeas), lintegral_const_mul _ hMeas, lintegral_const]
        exact add_le_add (mul_le_mul' le_rfl hSq) le_rfl
  change Tendsto (fun L => ∫ᵛ x, F L x ∂[B; μ L]) atTop
    (𝓝 (twoPointFourierFirstMomentTwo (ν.map pairDisplacement)))
  simpa only [zero_add, sub_add_cancel] using hDifference.add hFixed

/-- On the actual native exterior fields, the kinetic contribution of
a signed quadratic output converges to its signed displacement moment.
The two admissible orders have the same sign in the kinetic stencil. -/
theorem selectedOrdinaryQuadraticRetainedRead_tendsto
    (D : AdaptedInfraredCutoffData) (r κ M : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ)
    (β : Fin 2 → Bool × Bool)
    (μ : ℝ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L, IsFiniteMeasure (μ L).variation] [IsFiniteMeasure ν.variation]
    (hν : Integrable (fun x => ‖x (.inl 1) - x (.inl 0)‖^2) ν.variation)
    (hVar : Tendsto (fun L => VectorMeasure.etvDist (μ L) ν) atTop (𝓝 0)) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (t^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let good := (β 0 = (true,true) ∧ β 1 = (true,false)) ∨
      (β 0 = (true,false) ∧ β 1 = (true,true))
    (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
        ∂(μ L).variation) ≤ ENNReal.ofReal M) →
    Tendsto (fun L => (↑(t*L) : ℂ)^2 * ∫ᵛ x,
      nativeCenteredRetainedRead c L (t*L) a (nativeKineticTestTwo c L) 2 β (x ∘ Sum.inl)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ L]) atTop
      (𝓝 (if good then (Q.sqrtDisc : ℂ) *
        twoPointFourierFirstMomentTwo (ν.map fun x => x (.inl 1) - x (.inl 0)) else 0)) := by
  classical
  intro c t Q a good hMass
  let B := ContinuousLinearMap.mul ℝ ℂ
  let G (L : ℝ) (x : PairPositions) :=
    nativeCenteredRetainedRead c L (t*L) a (nativeKineticTestTwo c L) 2 β (x ∘ Sum.inl)
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hPair : ∀ᶠ L : ℝ in atTop, ∀ x, (↑(t*L) : ℂ)^2 * G L x =
      if good then (Q.sqrtDisc : ℂ) * nativeKineticPhaseTwo (t*L) (pairDisplacement x) else 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hL hMode x
    exact nativeKineticTestTwo_retainedPair_area D hL hMode β (x ∘ Sum.inl)
  have hEq : ∀ᶠ L : ℝ in atTop, (↑(t*L) : ℂ)^2 * (∫ᵛ x, G L x ∂[B; μ L]) =
      if good then (Q.sqrtDisc : ℂ) *
        (∫ᵛ x, nativeKineticPhaseTwo (t*L) (pairDisplacement x) ∂[B; μ L]) else 0 := by
    filter_upwards [hPair] with L hL
    have hArea : (↑(t*L) : ℂ)^2 = (↑((t*L)^2) : ℂ) := (Complex.ofReal_pow _ _).symm
    rw [hArea, ← Complex.real_smul, ← VectorMeasure.integral_fun_smul]
    simp_rw [Complex.real_smul, ← hArea, hL]
    split_ifs
    · simpa only [Complex.real_smul, Function.comp_apply] using
        VectorMeasure.integral_fun_smul (μ L) B Q.sqrtDisc
          (nativeKineticPhaseTwo (t*L) ∘ pairDisplacement)
    · simp only [VectorMeasure.integral_zero]
  by_cases hgood : good
  · rw [ite_eq_left hgood]
    refine ((selectedOrdinaryQuadraticPhase_tendsto t r κ M ht hr hκ μ ν hν hVar hMass).const_mul
      (Q.sqrtDisc : ℂ)).congr' ?_
    filter_upwards [hEq] with L hL
    exact (hL.trans (ite_eq_left hgood)).symm
  · rw [ite_eq_right hgood]
    apply tendsto_const_nhds.congr'
    filter_upwards [hEq] with L hL
    exact (hL.trans (ite_eq_right hgood)).symm

/-- The signed kinetic contribution of one degree-two retained word
is bounded by its incoming scaled Steiner mass times `sqrtDisc / r`.
The bound is uniform in the period, so it supplies the summand
majorant for the connected-order series. -/
theorem selectedOrdinaryQuadraticRetainedRead_enorm_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (r κ : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ)
    [Fact (0 < r*((packet7InitialRadius D/2)*L))]
    (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let T := t*L
    let a : ℂ := ((Real.sqrt (t^3 * Q.sqrtDisc))⁻¹ : ℝ)
    ‖(T : ℂ)^2 * ∫ᵛ x, nativeCenteredRetainedRead c L T a (nativeKineticTestTwo c L) 2 β
      (x ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤
      ENNReal.ofReal (Q.sqrtDisc / r) *
        ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun l => r • x l) ∂μ.variation := by
  classical
  intro c t Q T a
  let hT : Fact (0 < T) := ⟨mul_pos (half_pos (packet7Radius_pos D)) hL⟩
  let W (x : PairPositions) := referenceUV_torusSteinerWeight (r*T) κ (fun l => r • x l)
  let B := ContinuousLinearMap.mul ℝ ℂ
  let G (x : PairPositions) := nativeCenteredRetainedRead c L T a
    (nativeKineticTestTwo c L) 2 β (x ∘ Sum.inl)
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
    (Measurable.of_eval fun k => (measurable_pi_apply k).const_smul r)
  have hB : ‖B‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  have hArea : (T : ℂ)^2 = (↑(T^2) : ℂ) := (Complex.ofReal_pow _ _).symm
  change ‖(T : ℂ)^2 * (∫ᵛ x, G x ∂[B; μ])‖ₑ ≤ _
  rw [hArea, ← Complex.real_smul, ← VectorMeasure.integral_fun_smul]
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans ?_
  refine (mul_le_of_le_one_left' hB).trans ?_
  change (∫⁻ x, ‖T^2 • G x‖ₑ ∂μ.variation) ≤ ENNReal.ofReal (Q.sqrtDisc / r) * ∫⁻ x, W x ∂μ.variation
  rw [← lintegral_const_mul _ hW]
  apply lintegral_mono
  intro x
  change ‖T^2 • G x‖ₑ ≤ ENNReal.ofReal (Q.sqrtDisc / r) * W x
  rw [Complex.real_smul, ← hArea]
  have h := nativeKineticTestTwo_retainedPair_area D hL hMode β (x ∘ Sum.inl)
  change (T : ℂ)^2 * G x = _ at h
  rw [h]
  split_ifs
  · rw [enorm_mul, ← ofReal_norm (x := (Q.sqrtDisc : ℂ)), Complex.norm_of_nonneg Q.sqrtDisc_pos.le,
      show Q.sqrtDisc / r = Q.sqrtDisc * r⁻¹ from div_eq_mul_inv _ _,
      ENNReal.ofReal_mul Q.sqrtDisc_pos.le, mul_assoc]
    exact mul_le_mul' le_rfl (by
      simpa only [W, pairDisplacement, Function.comp_apply, pow_one] using
        pairKineticPhase_weightedPow_le r hr κ hκ 1 (by omega) x)
  · simp

private theorem nativeKineticTestTwo_sourceProbe_eq_zero_of_degree_ne
    (c L : ℝ) (n : ℤ × ℤ) {k : ℕ} (hk : k ≠ 2) (v : Fin k → Gen (irDim c L)) :
    nativeSourceProbe c L n 1 1 (ExteriorAlgebra.ιMulti ℂ k v) = 0 := by
  classical
  unfold nativeSourceProbe
  split
  · rename_i hn
    let p := irEquiv c L (⟨n,hn⟩,(1 : ℤˣ))
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    have hu : u.card = 2 := by simp [u, (phiIdx_false_lt_true p).ne']
    have hz : (basis _).coord u (ExteriorAlgebra.ιMulti ℂ k v) = 0 :=
      coord_wedge_eq_zero_of_card_ne v u (2*irDim c L) (by omega) (by
        rw [hu]
        exact Ne.symm hk)
    simp only [LinearMap.smul_apply]
    change (_ : ℂ) • ((basis _).coord u (ExteriorAlgebra.ιMulti ℂ k v)) = 0
    rw [hz, smul_zero]
  · simp

/-- The actual four-mode kinetic test kills every retained word of
degree other than two, including the vacuum word. -/
theorem nativeKineticTestTwo_retainedRead_eq_zero_of_degree_ne
    (c L T : ℝ) (a : ℂ) {k : ℕ} (hk : k ≠ 2)
    (β : Fin k → Bool × Bool) (y : Fin k → ℝ × ℝ) :
    nativeCenteredRetainedRead c L T a (nativeKineticTestTwo c L) k β y = 0 := by
  simp only [nativeCenteredRetainedRead, nativeKineticTestTwo, LinearMap.smul_apply,
    LinearMap.sub_apply, LinearMap.add_apply, nativeKineticTestTwo_sourceProbe_eq_zero_of_degree_ne c L _ hk,
    add_zero, sub_zero, smul_zero]

/-- The native four-mode kinetic stencil is invariant under a common
translation of the retained positions at every exterior degree. -/
theorem nativeKineticTestTwo_retainedRead_translate
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (k : ℕ) (β : Fin k → Bool × Bool) (y : Fin k → ℝ × ℝ) (b : ℝ × ℝ) :
    let c := packet7InitialRadius D
    let t := c/2
    let T := t*L
    let a : ℂ := ((Real.sqrt (t^3 * (packet7C3Parameters D).sqrtDisc))⁻¹ : ℝ)
    let read := nativeKineticTestTwo c L
    nativeCenteredRetainedRead c L T a read k β (fun l => y l+b) =
      nativeCenteredRetainedRead c L T a read k β y := by
  intro c t T a read
  by_cases hk : k = 2
  · subst k
    have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
    apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hT.ne'))
    have hp (u : Fin 2 → ℝ × ℝ) : (T : ℂ)^2 *
        nativeCenteredRetainedRead c L T a read 2 β u = _ :=
      nativeKineticTestTwo_retainedPair_area D hL hMode β u
    rw [hp, hp, add_sub_add_right_eq_sub]
  · rw [nativeKineticTestTwo_retainedRead_eq_zero_of_degree_ne _ _ _ _ hk,
      nativeKineticTestTwo_retainedRead_eq_zero_of_degree_ne _ _ _ _ hk]

/-- All four slow stencil momenta lie in the same incoming mask, so
applying that mask preserves the signed kinetic test. -/
theorem nativeKineticTestTwo_lowModeProjection
    (c L : ℝ) (j : ℕ)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      ∃ hn : n ∈ irModes c L, irEquiv c L (⟨n,hn⟩,(1 : ℤˣ)) ∈ lowShellModes c L j)
    (Y : Alg (irDim c L)) :
    nativeKineticTestTwo c L (nativeReceivingLowModeProjection c L j Y) = nativeKineticTestTwo c L Y := by
  classical
  have h (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      nativeSourceProbe c L n 1 1 (nativeReceivingLowModeProjection c L j Y) =
        nativeSourceProbe c L n 1 1 Y := by
    obtain ⟨hn, hp⟩ := hMode n hn
    let p := irEquiv c L (⟨n,hn⟩,(1 : ℤˣ))
    let u : Finset (Fin (4*irDim c L)) := {phiIdx p true, phiIdx p false}
    have hu : ∀ i ∈ u, blockMode i ∈ lowShellModes c L j := by
      simp only [u, Finset.mem_insert, Finset.mem_singleton]
      rintro i (rfl | rfl) <;> simpa only [blockMode_phi] using hp
    have hc : (basis _).coord u (nativeReceivingLowModeProjection c L j Y) = (basis _).coord u Y := by
      rw [nativeReceivingLowModeProjection_eq]
      simp only [Module.Basis.coord_apply, repr_torus]
      rw [Finset.prod_eq_one (fun i hi => ite_eq_left (hu i hi)), one_mul]
    simpa only [nativeSourceProbe, dite_eq_left hn, LinearMap.smul_apply, u, p] using
      congrArg (fun z : ℂ => (((L : ℂ)^2 * (if phiIdx p true < phiIdx p false then 1 else -1)) : ℂ) • z) hc
  simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply,
    h (0,0) (by simp), h (0,-1) (by simp), h (-1,0) (by simp), h (-1,-1) (by simp)]

end TiltedIsing.Impl.Reference.Packet7R1
