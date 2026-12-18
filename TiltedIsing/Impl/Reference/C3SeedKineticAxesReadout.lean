-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedChiralKineticTransport
public import TiltedIsing.Impl.Reference.C3SeedKineticSeries
public import TiltedIsing.Impl.Reference.C3SeedKineticAxesVolume
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import all TiltedIsing.Impl.Reference.C3SeedFourierSeries
import all TiltedIsing.Impl.Reference.C3WardUVKineticMoment
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import TiltedIsing.Impl.Reference.C3NativeRun
import Mathlib.Tactic

/-! # Both native kinetic axes in the quadratic germ -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TiltedIsing.Impl.RG

private theorem axisDisplacement_map (first : Bool)
    (D : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ × ℝ) (hD : Measurable D)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (μ.map fun x => if first then (D x).swap else D x) =
      if first then (μ.map D).map Prod.swap else μ.map D := by
  cases first
  · rfl
  · ext A hA
    change (μ.map (Prod.swap ∘ D)) A = ((μ.map D).map Prod.swap) A
    rw [VectorMeasure.map_apply _ (continuous_swap.measurable.comp hD) hA,
      VectorMeasure.map_apply _ continuous_swap.measurable hA,
      VectorMeasure.map_apply _ hD (continuous_swap.measurable hA)]
    rfl

private theorem chiralUVTest_hasDerivAt (χ first : Bool)
    (β : Fin 2 → Bool × Bool) (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] :
    let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
    let D' (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := if first then (D x).swap else D x
    Integrable (fun x : ℝ × ℝ => ‖x‖^2) (μ.map D').variation →
    HasDerivAt (fun t : ℝ => packet7C3ChiralUVQuadraticTest χ
      (if first then (t,0) else (0,t)) β μ)
      (if (β 0 = (χ,true) ∧ β 1 = (χ,false)) ∨ (β 0 = (χ,false) ∧ β 1 = (χ,true)) then
        twoPointFourierFirstMomentTwo (μ.map D') else 0) 0 := by
  intro D D' hMoment
  let finiteDisplacement : IsFiniteMeasure (μ.map D').variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  let finiteRaw : IsFiniteMeasure (μ.map D).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hPhase (t : ℝ) :
      twoPointFourier (μ.map D) (if first then (t,0) else (0,t)) =
        twoPointFourier (μ.map D') (0,t) := by
    rw [show μ.map D' = _ from axisDisplacement_map first D hD μ]
    cases first
    · rfl
    · exact (packet7C3TwoPointFourier_map_swap (μ.map D) (0,t)).symm
  have hNeg (t : ℝ) : -(if first then (t,0) else (0,t) : ℝ × ℝ) =
      if first then (-t,0) else (0,-t) := by cases first <;> simp
  have hFourier := twoPointFourier_hasDerivAt_axisTwo (μ.map D') hMoment
  unfold packet7C3ChiralUVQuadraticTest
  by_cases hA : β 0 = (χ,true) ∧ β 1 = (χ,false)
  · simp only [ite_eq_left hA, ite_eq_left (Or.inl hA)]
    exact hFourier.congr_of_eventuallyEq (.of_forall hPhase)
  by_cases hB : β 0 = (χ,false) ∧ β 1 = (χ,true)
  · have hComp := hFourier.scomp_of_eq (x := 0) (hasDerivAt_neg' (0 : ℝ)) neg_zero.symm
    simp only [ite_eq_right hA, ite_eq_left hB, ite_eq_left (Or.inr hB)]
    have hSigned : HasDerivAt (fun t : ℝ => -twoPointFourier (μ.map D') (0,-t))
        (twoPointFourierFirstMomentTwo (μ.map D')) 0 := by
      simpa only [Function.comp_apply, neg_one_smul, neg_neg, Pi.neg_apply] using hComp.fun_neg
    exact hSigned.congr_of_eventuallyEq (.of_forall fun t => by
      change -twoPointFourier (μ.map D) (-(if first then (t,0) else (0,t))) =
        -twoPointFourier (μ.map D') (0,-t)
      rw [hNeg, hPhase])
  · simp only [ite_eq_right hA, ite_eq_right hB, not_or.mpr ⟨hA,hB⟩, ite_false]
    exact hasDerivAt_const _ _

/-- Both kinetic slopes of the ordinary seed are the negatives
of the native local values in the corresponding oriented chirality.
The chart and inverse width apply before differentiating. -/
theorem packet7C3Pretrim_hasDerivAt_negNativeGrad_of_seedOrders
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    let Side := {L : ℝ // 1 ≤ L}
    let X := (Fin 2 ⊕ Fin 0) → ℝ × ℝ
    ∃ η > 0, ∀ (G : AdaptedInfraredCutoffData) (hWidth : packet7InitialRadius G / 2 ∈ K),
      let c := packet7InitialRadius G
      let P := packet7C3Parameters G
      let w : K := ⟨c/2,hWidth⟩
      let D (x : X) := x (.inl 1) - x (.inl 0)
      ∀ (U₀ : (Fin 2 → Bool × Bool) → Side → ℕ → VectorMeasure X ℂ)
        (V₀ : (Fin 2 → Bool × Bool) → ℕ → VectorMeasure X ℂ),
        (∀ β (L : Side) top r,
          let hL := zero_lt_one.trans_le L.property
          let _positivePeriod : Fact (0 < L.val) := ⟨hL⟩
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U₀ β L r)
            (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r Fin.elim0 β (.inl 0)))
              atTop (𝓝 0)) →
        (∀ β r, Tendsto (fun L : Side => VectorMeasure.etvDist (U₀ β L r) (V₀ β r))
          atTop (𝓝 0)) →
        ∀ γ C : ℝ, 0 < γ → 0 < C →
        (∀ β r, (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂((V₀ β (r+1)).map D).variation) ≤
          ENNReal.ofReal (C/γ^(r+1))) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < min η γ →
        let u := g / (P.discriminant : ℂ)
        ∀ (ν : ∀ f : ℕ, (Fin f → Bool × Bool) →
            VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (hV : ∀ β, (∑' r : ℕ, (u^(r+1) • V₀ β (r+1)).variation univ) ≠ ⊤),
          (∀ β, ν 2 β = (packet7C3SeedPhysicalFactor G 2 : ℂ) •
            referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V₀ β (r+1)) (hV β)) →
          let N := packet7C3OrdinaryPhysicalCoefficients G ν
          (∀ b, IsFiniteMeasure (referencePlanar_endpointMarks N 1 b).variation) →
          (∀ b, ∀ᵐ x ∂(referencePlanar_endpointMarks N 1 b).variation, x 0 = 0) →
          ∀ (a : Fin 2) (first : Bool),
            let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G a)
            let grad := (limitLocalValues c
              (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g)).grad ω
            HasDerivAt (fun t : ℝ => (o4PretrimEndpoint G N).symbol 1 (jetQuadraticLabels a)
              (fun _ => P.chart (if first then (t,0) else (0,t))))
              (-(if first then grad.1 else grad.2)) 0 := by
  intro Side X
  obtain ⟨η,hη,HNative⟩ := packet7C3Native_grad_tendsto_of_seedOrders_on_compact K hK hpos
  refine ⟨η,hη,?_⟩
  intro G hWidth c P w D U₀ V₀ hCut hVol γ C hγ hC hMoment g hg u ν hV hν N hN hPin a first ω grad
  let s := c/2
  let m := packet7C3SeedPhysicalFactor G 2
  let E β := referenceUV_sumCoefficients (fun r : ℕ => u^(r+1) • V₀ β (r+1)) (hV β)
  let f := fun z : ℝ × ℝ => Complex.I * (z.2 : ℂ)
  let χ := decide (ω = 1)
  have hχ : decide (referenceLatticeOrientedFlavor G a = 0) = χ := by
    unfold χ ω packet7C3Chirality
    split_ifs <;> simp_all
  let keep (β : Fin 2 → Bool × Bool) :=
    (β 0 = (χ,true) ∧ β 1 = (χ,false)) ∨ (β 0 = (χ,false) ∧ β 1 = (χ,true))
  let D' (x : X) := if first then (D x).swap else D x
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hD' : Measurable D' := by
    cases first
    · exact hD
    · exact continuous_swap.measurable.comp hD
  have hMoment' β r : (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂((V₀ β (r+1)).map D').variation) ≤
      ENNReal.ofReal (C/γ^(r+1)) := by
    rw [show (V₀ β (r+1)).map D' = _ from axisDisplacement_map first D hD _]
    cases first
    · exact hMoment β r
    · exact (packet7C3TwoPointFourier_weight_map_swap_le _).trans (hMoment β r)
  have hγu : ‖u‖ₑ < ENNReal.ofReal γ := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hγ).2 (hg.trans_le (min_le_right _ _))
  have hBound β r : (ENNReal.ofReal γ)^(r+1) *
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂((V₀ β (r+1)).map D').variation) ≤ ENNReal.ofReal C := by
    refine (mul_le_mul' le_rfl (hMoment' β r)).trans_eq ?_
    rw [← ENNReal.ofReal_pow hγ.le, ← ENNReal.ofReal_mul (pow_nonneg hγ.le _),
      mul_div_cancel₀ _ (pow_ne_zero _ hγ.ne')]
  have hSeries β := packet7C3Seed_firstMomentTwo_hasSum_of_geometricDisplacement D' hD'
    (fun r => V₀ β (r+1)) u (hV β) hγu ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (hBound β)
  have hTerm β (r : ℕ) :
      twoPointFourierFirstMomentTwo (u^(r+1) • (V₀ β (r+1)).map D') =
        u^(r+1) * twoPointFourierFirstMomentTwo ((V₀ β (r+1)).map D') := by
    have hFin : IsFiniteMeasure ((V₀ β (r+1)).map D').variation := by
      constructor
      rw [← lintegral_one]
      exact (lintegral_mono (fun _ => le_add_of_nonneg_right bot_le) |>.trans
        (hMoment' β r)).trans_lt ENNReal.ofReal_lt_top
    have hSecond := (wardKinetic_second_moment _ (by positivity) (hMoment' β r)).1
    exact seedPair_complex_smul _ f (firstMoment_integrable_of_secondMoment _ hSecond) _
  have hEval β : HasSum (fun r : ℕ => u^(r+1) *
        (if keep β then twoPointFourierFirstMomentTwo ((V₀ β (r+1)).map D') else 0))
        (if keep β then twoPointFourierFirstMomentTwo ((E β).map D') else 0) := by
    by_cases h : keep β
    · simpa only [ite_eq_left h, ← hTerm] using (hSeries β).2
    · simp only [ite_eq_right h, mul_zero, hasSum_zero]
  have hSum := hasSum_sum (s := Finset.univ) (fun β _ => hEval β)
  have hNative := HNative G hWidth U₀ V₀ hCut hVol g (hg.trans_le (min_le_left _ _)) ω first
  have hCoeff :
      (if first then grad.1 else grad.2) =
        (P.sqrtDisc : ℂ) * ∑ β, if keep β then
          twoPointFourierFirstMomentTwo ((E β).map D') else 0 := by
    have hLim := hNative.limUnder_eq
    have hLocal : (if first then grad.1 else grad.2) =
        ∑' r : ℕ, (u^(r+1) * (P.sqrtDisc : ℂ)) *
          ∑ β, if keep β then twoPointFourierFirstMomentTwo ((V₀ β (r+1)).map D') else 0 := by
      cases first <;> exact hLim
    rw [hLocal]
    have hR := (hSum.mul_left (P.sqrtDisc : ℂ))
    rw [← hR.tsum_eq]
    apply tsum_congr
    intro r
    rw [← Finset.mul_sum]
    ring
  have hEvalFin β : IsFiniteMeasure (E β).variation :=
    referencePlanar_endpointSeries_finite _ (hV β)
  have hνFin β : IsFiniteMeasure (ν 2 β).variation := by
    rw [hν β, VectorMeasure.variation_smul]
    let finiteEval := hEvalFin β
    infer_instance
  have hνMom β : Integrable (fun x : ℝ × ℝ => ‖x‖^2) ((ν 2 β).map D').variation := by
    rw [hν β, VectorMeasure.map_smul, VectorMeasure.variation_smul]
    exact (hSeries β).1.smul_measure (by simp)
  have hνRead β : twoPointFourierFirstMomentTwo ((ν 2 β).map D') =
      (m : ℂ) * twoPointFourierFirstMomentTwo ((E β).map D') := by
    rw [hν β, VectorMeasure.map_smul]
    let finiteEval := hEvalFin β
    let finiteMapped : IsFiniteMeasure ((E β).map D').variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    exact seedPair_complex_smul _ f (firstMoment_integrable_of_secondMoment _ (hSeries β).1) _
  let axis (t : ℝ) := if first then (t,0) else (0,t)
  have hNativeTest β : HasDerivAt (fun t : ℝ => packet7C3ChiralUVQuadraticTest χ (axis t) β (ν 2 β))
      (if keep β then twoPointFourierFirstMomentTwo ((ν 2 β).map D') else 0) 0 := by
    let finiteν := hνFin β
    exact chiralUVTest_hasDerivAt χ first β _ (hνMom β)
  have hOne : s⁻¹ * m = P.sqrtDisc := by
    change s⁻¹ * packet7C3SeedPhysicalFactor G 2 = P.sqrtDisc
    rw [packet7C3SeedPhysicalFactor_two G]
    exact inv_mul_cancel_left₀ (packet7C3PositionScale_pos G).ne' _
  have hDeriv : HasDerivAt
      (fun t : ℝ => o4ContinuumEndpointSymbol N 1 (jetQuadraticLabels a) (fun _ => P.chart (axis t)))
      (-(if first then grad.1 else grad.2)) 0 := by
    have hPhase (t : ℝ) :
        o4ContinuumEndpointSymbol N 1 (jetQuadraticLabels a) (fun _ => P.chart (axis t)) =
          -∑ β, packet7C3ChiralUVQuadraticTest χ (axis (s⁻¹*t)) β (ν 2 β) := by
      rw [packet7C3ContinuumQuadratic_eq_neg_chiralNativeTests G ν a _ hνFin, hχ]
      rw [show (packet7C3Parameters G).chartInv (P.chart (axis t)) = axis t from P.chartInv_chart _]
      have hAxis : s⁻¹ • axis t = axis (s⁻¹*t) := by
        cases first <;> simp [axis, Prod.smul_mk, smul_eq_mul]
      rw [show (packet7InitialRadius G / 2)⁻¹ • axis t = axis (s⁻¹*t) from hAxis]
    simp_rw [hPhase]
    rw [hCoeff]
    have hLin : HasDerivAt (fun t : ℝ => s⁻¹ * t) s⁻¹ 0 := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul s⁻¹
    have hLocal β := (hNativeTest β).scomp_of_eq (x := 0) hLin (mul_zero _).symm
    have hDerivSum := (HasDerivAt.fun_sum (u := Finset.univ)
      (fun β _ => hLocal β)).fun_neg
    have hScale : (∑ β, s⁻¹ • (if keep β then twoPointFourierFirstMomentTwo ((ν 2 β).map D') else 0)) =
        (P.sqrtDisc : ℂ) * ∑ β, if keep β then twoPointFourierFirstMomentTwo ((E β).map D') else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      by_cases h : keep β
      · simp only [ite_eq_left h, hνRead, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, hOne]
      · simp only [ite_eq_right h, smul_zero, mul_zero]
    simpa only [Function.comp_apply, hScale] using hDerivSum
  apply hDeriv.congr_of_eventuallyEq
  have hCont : Continuous (fun t : ℝ => P.chart (axis t)) := by
    cases first
    · change Continuous (fun t : ℝ => P.chart (0,t))
      unfold chart
      fun_prop
    · change Continuous (fun t : ℝ => P.chart (t,0))
      unfold chart
      fun_prop
  have hZero : P.chart (axis 0) = 0 := by cases first <;> ext <;> simp [axis, chart]
  have hRad := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff G 0).1
  have hNear : ∀ᶠ t : ℝ in 𝓝 0, ‖P.chart (axis t)‖ < jetEnlargedSamplingRadius G 0 :=
    ((hZero ▸ hCont.norm.continuousAt.tendsto : Tendsto (fun t : ℝ => ‖P.chart (axis t)‖)
      (𝓝 0) (𝓝 ‖(0 : ℝ × ℝ)‖))).eventually (gt_mem_nhds (by simpa using hRad))
  filter_upwards [hNear] with t ht
  exact o4PretrimEndpoint_quadratic_of_finitePinned G N a _ ht.le hN hPin

end TiltedIsing.Impl.Reference
