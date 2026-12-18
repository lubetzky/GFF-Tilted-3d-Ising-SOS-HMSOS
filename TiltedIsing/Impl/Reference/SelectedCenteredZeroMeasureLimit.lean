-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import TiltedIsing.Impl.Reference.SelectedCenteredPlacementLimit
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredInputSeries
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Variation limits of the actual shell-zero incoming words -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem tendsto_c3_side_variation {X : Type*} [MeasurableSpace X]
    (t : ℝ) (ht : 0 < t) (U : {T : ℝ // 1 ≤ T} → VectorMeasure X ℂ) (V : VectorMeasure X ℂ)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ T in atTop, VectorMeasure.etvDist (U T) V ≤ ε) :
    Tendsto (fun L : ℝ => VectorMeasure.etvDist (if hL : 1 ≤ t*L then U ⟨t*L,hL⟩ else 0) V)
      atTop (𝓝 0) := by
  have hL : Tendsto (fun L : ℝ => t*L) atTop atTop := tendsto_id.const_mul_atTop ht
  apply tendsto_order.mpr
  refine ⟨fun q hq => ((not_lt_of_ge (show (0 : ℝ≥0∞) ≤ q from zero_le)) hq).elim, fun q hq => ?_⟩
  obtain ⟨ε,hε⟩ := exists_between hq
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.mp (h ε hε.1)
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop T₀.val] with L hSide hLarge
  rw [dite_eq_left hSide]
  exact (hT₀ ⟨t*L,hSide⟩ hLarge).trans_lt hε.2

private theorem tendsto_scaledCoefficient_variation {X : Type*} [MeasurableSpace X] (a : ℂ)
    (F : ℝ → VectorMeasure X ℂ) (G : VectorMeasure X ℂ)
    (h : Tendsto (fun L => VectorMeasure.etvDist (F L) G) atTop (𝓝 0)) :
    Tendsto (fun L => VectorMeasure.etvDist (a • F L) (a • G)) atTop (𝓝 0) := by
  refine (show Tendsto (fun L => ‖a‖ₑ * VectorMeasure.etvDist (F L) G) atTop (𝓝 0) by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := ‖a‖ₑ) h
      (Or.inr enorm_ne_top)).congr fun L => ?_
  unfold VectorMeasure.etvDist
  rw [← smul_sub, centeredVariation_smul]

private theorem tendsto_centeredZeroMeasure_of_orders (z γ : ℂ)
    (U : (L : ℝ) → (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K : ℝ → ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (Kplane : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (hU : ∀ f hf β r, Tendsto (fun L => VectorMeasure.etvDist (U L f hf β r) (V f hf β r))
      atTop (𝓝 0))
    (hK : ∀ w, Tendsto (fun L => VectorMeasure.etvDist (K L w) (Kplane w)) atTop (𝓝 0)) :
    ∀ l, Tendsto (fun L => VectorMeasure.etvDist (nativeCenteredZeroMeasure z γ (U L) (K L) l)
      (nativeCenteredZeroMeasure z γ V Kplane l)) atTop (𝓝 0) := by
  intro l
  cases l with
  | inl v =>
    let f := v.1.val
    let hf : 2 ≤ f := v.1.property.1
    let β : Fin f → Bool × Bool := v.2.2
    let r := v.2.1+1
    let F (L : ℝ) := U L f hf β r
    let G := V f hf β r
    let a := (1+z)⁻¹ ^ (f/2) * γ^r
    change Tendsto (fun L => VectorMeasure.etvDist (a • F L) (a • G)) atTop (𝓝 0)
    have h : Tendsto (fun L => VectorMeasure.etvDist (F L) G) atTop (𝓝 0) := hU f hf β r
    exact tendsto_scaledCoefficient_variation a F G h
  | inr w =>
    change Tendsto (fun L => VectorMeasure.etvDist ((-(1+z)⁻¹) • K L w)
      ((-(1+z)⁻¹) • Kplane w)) atTop (𝓝 0)
    exact tendsto_scaledCoefficient_variation (-(1+z)⁻¹) (fun L => K L w) (Kplane w) (hK w)

private theorem centeredMeasure_limit_finite {X : Type*} [MeasurableSpace X]
    (U : ℝ → VectorMeasure X ℂ) (V : VectorMeasure X ℂ)
    (hU : ∀ L, IsFiniteMeasure (U L).variation)
    (hlim : Tendsto (fun L => VectorMeasure.etvDist (U L) V) atTop (𝓝 0)) :
    IsFiniteMeasure V.variation := by
  obtain ⟨L,hL⟩ := (hlim.eventually_lt_const (by simp : (0 : ℝ≥0∞) < ⊤)).exists
  haveI finiteU := hU L
  haveI finiteDiff : IsFiniteMeasure (U L - V).variation := ⟨hL⟩
  have he : V = U L - (U L - V) := by abel
  rw [he]
  exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le

/-- The actual ordinary exponent used at the first absorbed shell
has signed, fixed-index incoming limits after including the kinetic
subtraction and the incoming field division. The finite family sums
to the actual native exterior coordinates. Every fixed tuple of
these words has a signed outgoing-pair limit, and one geometric
envelope bounds all the weighted variations before the period. -/
theorem selectedCenteredZeroInput_measureLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let J := rescaleEven (1+z)⁻¹
            (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
              nativeCenteredKinetic Q c L 0 z)
          let B l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (U L l)
          (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (U L l).variation univ) ≤
            ENNReal.ofReal (C * ‖g‖) ∧
          (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (B l)) ((basis _).coord u J))) ∧
        (∀ (L : ℝ), 1 ≤ t*L → ∀ l,
          ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) * (U L l).variation univ ≤
            ENNReal.ofReal (C*‖g‖) * match l with
              | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
              | .inr _ => 1) ∧
        ∀ (w : ℤˣ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ) (n : ℕ)
          (p : Fin (n+1) → NativeCenteredZeroIndex),
          ∃ v : ℂ, Tendsto (fun L : ℝ =>
            let T := t*L
            if hT : 0 < T then
              letI : Fact (0 < T) := ⟨hT⟩
              let C := Matrix.diagonal fun l => nativeReceivingCovariance D g L 0 l *
                (1 + τ * nativeCenteredCovarianceDirection D g w L 0 x l)
              ∫ᵛ y, nativeOutgoingProbe D g w L 1
                (phiEmbed (gaussianCovarianceJointCumulant C
                  (fun i => splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ (nativeCenteredZeroDegree (p i))
                    (fun l => packet7C3RetainedPositionProbe c L T a (nativeCenteredZeroColors (p i) l)
                      (y i (.inl l))))))))
                ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
                  (fun i => referenceUV_restoreCoefficient T (U L (p i)))]
            else 0) atTop (𝓝 v) := by
  classical
  have hρle : ρ ≤ 24*ρ := by linarith
  have hρBig : 1 ≤ 24*ρ := hρ.trans hρle
  obtain ⟨d,C,κ,hd,hC,hκ,U,Uplane,hPlane,hU⟩ :=
    selectedCenteredZeroInput_signedBudget P (24*ρ) (zero_lt_one.trans_le hρBig)
  obtain ⟨dz,Cz,hdz,hCz,hGuard⟩ := selectedNativeUV_kinetic_le P
  let δ := min d dz/4
  have hδ : 0 < δ := div_pos (lt_min hd hdz) (by norm_num)
  refine ⟨δ,C,hδ,hC,?_⟩
  intro i g hg D Q c t z a
  have hδU : 2*δ < d := by
    dsimp only [δ]
    linarith [min_le_left d dz]
  have hδZ : 2*δ < dz := by
    dsimp only [δ]
    linarith [min_le_right d dz]
  have hgU : ‖g‖ < d := hg.trans (by linarith)
  have hgZ : ‖g‖ < dz := hg.trans (by linarith)
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
  let Side := {T : ℝ // 1 ≤ T}
  let width : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let γ := g / (Q.discriminant : ℂ)
  let μ (L : ℝ) := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z a
  let μplane (ω : ℤˣ) :=
    (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
      nativeCenteredKineticPositions
  let Ut (L : ℝ) (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :=
    if h : 1 ≤ t*L then U f hf β width ⟨t*L,h⟩ r else 0
  let Kt (L : ℝ) (w : ℤˣ) := if 1 ≤ t*L then μ L w else 0
  let A (L : ℝ) := nativeCenteredZeroMeasure z γ (Ut L) (Kt L)
  let V := nativeCenteredZeroMeasure z γ (fun f hf β r => Uplane f hf β width r) μplane
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have htL : Tendsto (fun L : ℝ => t*L) atTop atTop := tendsto_id.const_mul_atTop ht
  have hAu (L : ℝ) (h : 1 ≤ t*L) :
      A L = nativeCenteredZeroMeasure z γ (fun f hf β r => U f hf β width ⟨t*L,h⟩ r) (μ L) := by
    simp only [A, Ut, Kt, dite_eq_left h, ite_eq_left h]
  have hA (L : ℝ) (l : NativeCenteredZeroIndex) : IsFiniteMeasure (A L l).variation := by
    by_cases h : 1 ≤ t*L
    · have hL := pos_of_mul_pos_right (zero_lt_one.trans_le h) ht.le
      have hm := (((hU i g hgU).2 L hL h).2.2.2.2 hρBig).1
      change (∑' l, ENNReal.ofReal ((24*ρ)^(nativeCenteredZeroDegree l)) *
        (nativeCenteredZeroMeasure z γ (fun f hf β r => U f hf β width ⟨t*L,h⟩ r) (μ L) l).variation univ) ≤
        ENNReal.ofReal (C * ‖g‖) at hm
      rw [← hAu L h] at hm
      have hl := (ENNReal.le_tsum
        (f := fun l => ENNReal.ofReal ((24*ρ)^(nativeCenteredZeroDegree l)) * (A L l).variation univ) l)
        |>.trans hm
      have hweight : 1 ≤ ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρBig)
      exact ⟨((le_mul_of_one_le_left' hweight).trans hl).trans_lt ENNReal.ofReal_lt_top⟩
    · have he : A L l = 0 := by
        cases l <;> simp only [A, Ut, Kt, nativeCenteredZeroMeasure, dite_eq_right h, ite_eq_right h,
          smul_zero] <;> rfl
      rw [he, VectorMeasure.variation_zero]
      infer_instance
  have hlim (l : NativeCenteredZeroIndex) :
      Tendsto (fun L => VectorMeasure.etvDist (A L l) (V l)) atTop (𝓝 0) := by
    refine tendsto_centeredZeroMeasure_of_orders z γ Ut _ Kt μplane (fun f hf β r => ?_) (fun w => ?_) l
    · exact tendsto_c3_side_variation t ht (fun T => U f hf β width T r) (Uplane f hf β width r)
        (fun ε hε => (hPlane f hf β r ε hε).mono fun T hT => hT width)
    · refine (((hU i g hgU).1 w).2.comp htL).congr' ?_
      filter_upwards [htL.eventually_ge_atTop 1] with L hL
      simp only [Kt, ite_eq_left hL, Function.comp_apply, μ]
      rfl
  have hV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation :=
    centeredMeasure_limit_finite (fun L => A L l) (V l) (fun L => hA L l) (hlim l)
  have hWeight (l : NativeCenteredZeroIndex) : ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) ≤
      ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hρ) hρle _)
  have hMass (L : ℝ) (h : 1 ≤ t*L) :
      (∑' l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) * (A L l).variation univ) ≤
        ENNReal.ofReal (C*‖g‖) := by
    have hL := pos_of_mul_pos_right (zero_lt_one.trans_le h) ht.le
    have hv := (((hU i g hgU).2 L hL h).2.2.2.2 hρBig).1
    rw [hAu L h]
    exact (ENNReal.tsum_le_tsum fun l => mul_le_mul' (hWeight l) le_rfl).trans hv
  refine ⟨A,V,hA,hV,hlim,?_,?_,?_⟩
  · intro L hL hSide
    have h := ((hU i g hgU).2 L hL hSide).2.2.2.2 hρBig
    refine ⟨hMass L hSide, ?_⟩
    simpa only [hAu L hSide] using h.2
  · intro L hSide l
    have hL := pos_of_mul_pos_right (zero_lt_one.trans_le hSide) ht.le
    let g₀ : ℂ := (2*δ : ℝ)
    let z₀ := nativeStepRatio D g₀ 0
    let γ₀ := g₀ / (Q.discriminant : ℂ)
    let U₀ := Ut L
    let K₀ := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z₀ a
    have hn : ‖g₀‖ = 2*δ := Complex.norm_of_nonneg (by positivity)
    have hg₀U : ‖g₀‖ < d := hn ▸ hδU
    have hg₀Z : ‖g₀‖ < dz := hn ▸ hδZ
    have hDisc : (Q.discriminant : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Q.discriminant_pos'.ne'
    have hg₀ : g₀ ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
    have hγ₀ : γ₀ ≠ 0 := div_ne_zero hg₀ hDisc
    have hγ : ‖γ‖ ≤ ‖γ₀‖/2 := by
      simp only [γ, γ₀, norm_div, hn]
      have he : 2*δ / ‖(Q.discriminant : ℂ)‖ / 2 = δ / ‖(Q.discriminant : ℂ)‖ := by ring
      rw [he]
      exact div_le_div_of_nonneg_right hg.le (norm_nonneg _)
    have hfactor : C * ‖g₀‖ * (‖γ‖/‖γ₀‖) = C*‖g‖ := by
      simp only [γ, γ₀, norm_div]
      rw [div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hDisc)]
      field_simp [norm_ne_zero_iff.mpr hg₀]
    have h₀ (k : NativeCenteredZeroIndex) :
        ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree k) *
          (nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ k).variation univ ≤ ENNReal.ofReal (C*‖g₀‖) := by
      have hb := (((hU i g₀ hg₀U).2 L hL hSide).2.2.2.2 hρBig).1
      refine (ENNReal.le_tsum (f := fun k => ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree k) *
        (nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ k).variation univ) k).trans ?_
      simpa only [U₀, Ut, dite_eq_left hSide] using hb
    have h (k : NativeCenteredZeroIndex) :
        ENNReal.ofReal (ρ^nativeCenteredZeroDegree k) * (A L k).variation univ ≤
          ENNReal.ofReal (C*‖g₀‖*(‖γ‖/‖γ₀‖)) := by
      rw [hfactor]
      exact (ENNReal.le_tsum (f := fun k => ENNReal.ofReal (ρ^nativeCenteredZeroDegree k) *
        (A L k).variation univ) k).trans (hMass L hSide)
    have he := nativeCenteredZeroMeasure_envelope_of_comparison
      (hGuard i g hgZ).2.1 (hGuard i g₀ hg₀Z).2.1 hγ₀ hγ U₀ (Kt L) K₀
      ρ (C*‖g₀‖) (zero_le_one.trans hρ) (by positivity) h₀ h l
    rw [hfactor] at he
    exact he
  · intro w x τ n p
    have hEven (l : NativeCenteredZeroIndex) : Even (nativeCenteredZeroDegree l) := by
      cases l with
      | inl l => exact l.1.property.2
      | inr l => change Even 2; decide
    letI finiteU (L : ℝ) (i : Fin (n+1)) : IsFiniteMeasure (A L (p i)).variation := hA L (p i)
    letI finiteV (i : Fin (n+1)) : IsFiniteMeasure (V (p i)).variation := hV (p i)
    exact tendsto_nativeCenteredPair_wordIntegral_of_variation (fun i => hEven (p i))
      D g w 0 (hGuard i g hgZ).2.1 x τ (fun i => nativeCenteredZeroColors (p i))
      (fun L i => A L (p i)) (fun i => V (p i)) (fun i => hlim (p i))

end TiltedIsing.Impl.Reference.Packet7R1
