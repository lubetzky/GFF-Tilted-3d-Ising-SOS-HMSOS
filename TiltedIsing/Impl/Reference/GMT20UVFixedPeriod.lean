-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVFourierProbes
public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointLimit
import TiltedIsing.Impl.RG.ReferenceUVTorusRestorationPairing
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import Mathlib.Tactic

/-! # Pairing the fixed-period UV limit with native exterior words -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

private theorem signedHaarTest_measurable_bounded
    {f : ℕ} (L : ℝ) [Fact (0 < L)]
    (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : ∀ y, ‖F y‖ ≤ K) :
    let T := fun y => ∫ a : ReferenceUVSquareTorus L,
      F (referenceUV_restoreLift L (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))
    Measurable T ∧ ∀ y, ‖T y‖ ≤ K * (volume : Measure (ReferenceUVSquareTorus L)).real univ := by
  intro T
  let G (p : ReferenceUVSquareTorus L × ((Fin f ⊕ Fin 0) → ℝ × ℝ)) :=
    F (referenceUV_restoreLift L p) * referenceUV_liftSign (referenceUV_restoreLiftImages L p)
  have hG : Measurable G := (hF.comp (referenceUV_restoreLift_measurable L)).mul
    ((measurable_of_countable (referenceUV_liftSign (f := f) (q := 0))).comp
      (referenceUV_restoreLiftImages_measurable L))
  refine ⟨hG.stronglyMeasurable.integral_prod_left'.measurable, fun y => ?_⟩
  apply norm_integral_le_of_norm_le_const
  filter_upwards [] with a
  have hs : ‖referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))‖ = 1 := by
    simpa only [toReal_enorm, ENNReal.toReal_one] using
      congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_restoreLiftImages L (a,y)))
  rw [norm_mul, hs, mul_one]
  exact hK _

/-- The pinned pairing uses a signed Haar average of the fixed native
word test. This accounts for the antiperiodic wrap signs in the restoration. -/
theorem gmt20NativeUVStepLog_coord_eq_pinnedPairing
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (hFourier : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L V)
    (N r : ℕ) (S : Finset (Fin (4 * irDim 2 L))) (j : Fin S.card ⊕ Fin 0) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    let X := substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)
    let F := fun (β : Fin S.card → Bool × Bool) (y : (Fin S.card ⊕ Fin 0) → ℝ × ℝ) =>
      (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card
        (fun i => gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
      (stepLogCoefficient C X (r+1))) =
      (g / (P.discriminant : ℂ))^(r+1) *
        (∑ β, ∫ᵛ y, (∫ a : ReferenceUVSquareTorus L,
          F β (referenceUV_restoreLift L (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y)))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusCoefficient
            (r := r+1) L hL V (Fin.elim0 : Fin 0 → Bool) β N 0 N j]) := by
  intro P C X F
  rw [gmt20NativeUVStepLog_coord_eq_retainedPairing α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL
    V hV hEven hFourier N r S j]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  let positiveOrder : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
  let W := referenceUV_torusCoefficient (r := r+1) L hL V (Fin.elim0 : Fin 0 → Bool) β N 0 N j
  let finiteW : IsFiniteMeasure W.variation :=
    referenceUV_torusCoefficient_finiteVariation (r := r+1) L hL V _ _ N 0 N j
  obtain ⟨hF, K, hK⟩ := gmt20NativeUVRetainedPositionProbe_test_measurable_bounded P L hL S β
  rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL V hV]
  exact referenceUV_restoreCoefficient_complexPair L W (F β) hF K hK

private theorem pair_tendsto_of_variation
    {Ω : Type*} [MeasurableSpace Ω] (μ : VectorMeasure Ω ℂ) [IsFiniteMeasure μ.variation]
    (W : ℕ → VectorMeasure Ω ℂ) (hW : ∀ N, IsFiniteMeasure (W N).variation)
    (hΔ : Tendsto (fun N => (μ - W N).variation univ) atTop (𝓝 0))
    (F : Ω → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ y, ‖F y‖ ≤ C) :
    Tendsto (fun N => ∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; W N]) atTop
      (𝓝 (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ])) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hfin (N : ℕ) : IsFiniteMeasure (μ - W N).variation := by
    have := hW N
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have hreal : Tendsto (fun N => (μ - W N).variation.real univ) atTop (𝓝 0) := by
    simpa only [Measure.real_def, ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).tendsto.comp hΔ
  have herr (N : ℕ) :
      ‖(∫ᵛ y, F y ∂[B; W N]) - (∫ᵛ y, F y ∂[B; μ])‖ ≤
        C * ‖B‖ * (μ - W N).variation.real univ := by
    have := hW N
    have := hfin N
    rw [norm_sub_rev, ← VectorMeasure.integral_sub_vectorMeasure
      (Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC))
      (Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC))]
    exact VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall hC)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero] using tendsto_const_nhds.mul hreal)
    (fun _ => norm_nonneg _) herr

/-- At fixed period the weighted tree bounds give a limit of each
positive-even native connected coefficient at every coupling order. -/
theorem gmt20NativeUVStepLog_coord_tendsto_of_endpointBounds
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (hFourier : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L V)
    (κ ε ρ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hρ : 0 < ρ)
    (γ B : ℝ≥0∞) (hγ : γ ≠ 0) (hγt : γ ≠ ⊤) (hBt : B ≠ ⊤)
    (hAbs : ∀ N : ℕ, referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ 0)
      (referenceUV_torusSteinerInputMass L hL V N 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B)
    (hcut : ∀ N : ℕ,
      referenceUV_torusNormalizedCutoffDifference L hL (N+1) 0 (N+1) N V κ ε ρ γ ≤
        2*B*(3/4 : ℝ≥0∞)^N)
    (S : Finset (Fin (4 * irDim 2 L))) (hS : 2 ≤ S.card ∧ Even S.card) (r : ℕ) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let A (N : ℤ) := (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
      (stepLogCoefficient (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N)
        (substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)) r))
    ∃ a : ℂ, Tendsto A atTop (𝓝 a) := by
  intro P A
  cases r with
  | zero =>
    refine ⟨0, tendsto_const_nhds.congr fun N => ?_⟩
    simp [A, stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  | succ r =>
    let Ω := (Fin S.card ⊕ Fin 0) → ℝ × ℝ
    let j : Fin S.card ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by have := hS.1; omega⟩
    let anchor : Nonempty (Fin S.card ⊕ Fin 0) := ⟨j⟩
    let W (N : ℕ) (β : Fin S.card → Bool × Bool) : VectorMeasure Ω ℂ :=
      referenceUV_torusCoefficient (r := r+1) L hL V Fin.elim0 β N 0 N j
    let z := g / (P.discriminant : ℂ)
    let F (β : Fin S.card → Bool × Bool) (y : Ω) :=
      (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card (fun i =>
        gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
    let T (β : Fin S.card → Bool × Bool) (y : Ω) :=
      ∫ a : ReferenceUVSquareTorus L,
        F β (referenceUV_restoreLift L (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))
    let D := ContinuousLinearMap.mul ℝ ℂ
    have hlim (β : Fin S.card → Bool × Bool) :
        ∃ a : ℂ, Tendsto (fun N : ℕ => ∫ᵛ y, T β y ∂[D; W N β]) atTop (𝓝 a) := by
      obtain ⟨μ, hμ, hUV⟩ := referenceUV_torusEndpointCoefficient_limit hS L hL V
        κ ε ρ hκ hε hρ γ B hγ hγt hBt hAbs hcut (r+1) Fin.elim0 β
      let U := (γ^(r+1)*(ENNReal.ofReal ρ)^0*(ENNReal.ofReal ε⁻¹)^S.card)⁻¹
      let w := referenceUV_torusSteinerWeight (I := Fin S.card ⊕ Fin 0) L κ
      have hw := referenceUV_torusSteinerWeight_one_le (I := Fin S.card ⊕ Fin 0) L κ hκ
      have hU : U ≠ ⊤ := by
        apply ENNReal.inv_ne_top.mpr
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hγ) (by simp))
          (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (inv_pos.mpr hε))))
      let θ : ℝ≥0∞ := 3/4
      have hθ : θ < 1 := by
        apply (ENNReal.toReal_lt_toReal (by dsimp [θ]; finiteness) ENNReal.one_ne_top).mp
        norm_num [θ, ENNReal.toReal_div]
      have hθinv : (1-θ)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt (tsub_pos_of_lt hθ))
      have hwμ : μ.variation univ ≤ ∫⁻ x, w x ∂μ.variation := by
        rw [← lintegral_one]
        exact lintegral_mono hw
      have finiteμ : IsFiniteMeasure μ.variation := ⟨lt_top_iff_ne_top.mpr <|
        ne_top_of_le_ne_top (by
          have hfin : (B+2*B*(1-θ)⁻¹)*U ≠ ⊤ := by finiteness
          exact hfin) (hwμ.trans hμ)⟩
      have hvar : Tendsto (fun N => (μ - W N β).variation univ) atTop (𝓝 0) := by
        let C := 2*B*U*(1-θ)⁻¹
        have hC : C ≠ ⊤ := by unfold C; finiteness
        have hgeo : Tendsto (fun N : ℕ => C*θ^N) atTop (𝓝 0) := by
          simpa only [mul_zero] using (ENNReal.Tendsto.const_mul
            (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ) (Or.inr hC))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeo
          (fun _ => zero_le) (fun N => ?_)
        rw [← lintegral_one]
        refine (lintegral_mono hw).trans ((hUV N).trans_eq ?_)
        simp only [C, θ, U, pow_zero, mul_one]
        ac_rfl
      obtain ⟨hm, K, hK⟩ := gmt20NativeUVRetainedPositionProbe_test_measurable_bounded P L hL S β
      obtain ⟨hmT, hbT⟩ := signedHaarTest_measurable_bounded L (F β) hm K hK
      let positiveOrder : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
      refine ⟨∫ᵛ y, T β y ∂[D; μ], pair_tendsto_of_variation μ (fun N => W N β) ?_ hvar
        (T β) hmT _ hbT⟩
      intro N
      exact referenceUV_torusCoefficient_finiteVariation (r := r+1) L hL V _ _ N 0 N j
    choose a ha using hlim
    refine ⟨z^(r+1) * ∑ β, a β, ?_⟩
    have ht : Tendsto (fun N : ℕ => z^(r+1) * ∑ β, ∫ᵛ y, T β y ∂[D; W N β]) atTop
        (𝓝 (z^(r+1) * ∑ β, a β)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ (fun β _ => ha β))
    have hn : Tendsto Int.toNat atTop atTop :=
      tendsto_atTop_atTop.mpr fun k => ⟨(k : ℤ), fun n hn => Int.ofNat_le.mp (hn.trans (Int.self_le_toNat n))⟩
    refine (ht.comp hn).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with N hN
    have he (n : ℕ) : A (n : ℤ) = z^(r+1) * ∑ β, ∫ᵛ y, T β y ∂[D; W n β] :=
      gmt20NativeUVStepLog_coord_eq_pinnedPairing α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL
        V hV hEven hFourier n r S j
    exact (he N.toNat).symm.trans (congrArg A (Int.toNat_of_nonneg hN))

/-- The finite native connected coefficients vanish on odd words. -/
theorem gmt20NativeUVStepLog_coord_eq_zero_of_odd
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (hFourier : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L V)
    (N r : ℕ) (S : Finset (Fin (4 * irDim 2 L))) (hS : Odd S.card) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
      (stepLogCoefficient (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N)
        (substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)) r)) = 0 := by
  intro P
  cases r with
  | zero => simp [stepLogCoefficient, firstSourceOrdinaryLogCoefficient]
  | succ r =>
    have hpos : 0 < S.card := by
      obtain ⟨k, hk⟩ := hS
      omega
    let j : Fin S.card ⊕ Fin 0 := .inl ⟨0, hpos⟩
    rw [gmt20NativeUVStepLog_coord_eq_pinnedPairing α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL
      V hV hEven hFourier N r S j]
    simp only [referenceUV_torusCoefficient_eq_zero_of_odd hS, VectorMeasure.integral_zero_vectorMeasure,
      Finset.sum_const_zero, mul_zero]

/-- The positive-fermion tree mass pays a geometric majorant of the
same native connected coefficients that appear in the finite logarithm. -/
theorem gmt20NativeUVStepLog_coord_geometric_of_endpointMass
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (hFourier : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L V)
    (κ ε ρ γ : ℝ) (hκ : 0 ≤ κ) (hε : 0 < ε) (hγ : 0 < γ)
    (B : ℝ≥0∞) (hBt : B ≠ ⊤)
    (hAbs : ∀ N : ℕ, referenceUV_uvNormScale 0 *
      referenceUV_uvJointMass (ENNReal.ofReal γ) (referenceUV_sourceFugacity ρ 0)
      (referenceUV_torusSteinerInputMass L hL V N 0 N κ (referenceUV_fermionFugacity ε 0)) ≤ B)
    (S : Finset (Fin (4 * irDim 2 L))) (hS : 2 ≤ S.card ∧ Even S.card) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    ∃ K ≥ (0 : ℝ), ∀ n r : ℕ,
      ‖(basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius n) 2 L
        (stepLogCoefficient (gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L n)
          (substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L n)) r))‖ ≤
        K * (‖g / (P.discriminant : ℂ)‖ / γ)^r := by
  intro P
  let Ω := (Fin S.card ⊕ Fin 0) → ℝ × ℝ
  let j : Fin S.card ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by have := hS.1; omega⟩
  let anchor : Nonempty (Fin S.card ⊕ Fin 0) := ⟨j⟩
  let F (β : Fin S.card → Bool × Bool) (y : Ω) :=
    (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card (fun i =>
      gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
  let T (β : Fin S.card → Bool × Bool) (y : Ω) :=
    ∫ a : ReferenceUVSquareTorus L,
      F β (referenceUV_restoreLift L (a,y)) * referenceUV_liftSign (referenceUV_restoreLiftImages L (a,y))
  let D := ContinuousLinearMap.mul ℝ ℂ
  let E := (ε⁻¹)^S.card
  have hE : 0 < E := pow_pos (inv_pos.mpr hε) _
  have ht (β : Fin S.card → Bool × Bool) : ∃ K : ℝ, ∀ y, ‖T β y‖ ≤ K := by
    obtain ⟨hm, K, hK⟩ := gmt20NativeUVRetainedPositionProbe_test_measurable_bounded P L hL S β
    obtain ⟨_, hb⟩ := signedHaarTest_measurable_bounded L (F β) hm K hK
    exact ⟨_, hb⟩
  choose K hK using ht
  have hK₀ (β : Fin S.card → Bool × Bool) : 0 ≤ K β := (norm_nonneg _).trans (hK β 0)
  let M := ∑ β, K β * ‖D‖ * (B.toReal / E)
  have hM : 0 ≤ M := Finset.sum_nonneg fun β _ =>
    mul_nonneg (mul_nonneg (hK₀ β) (norm_nonneg D)) (div_nonneg ENNReal.toReal_nonneg hE.le)
  refine ⟨M, hM, fun N r => ?_⟩
  cases r with
  | zero => simpa [stepLogCoefficient, firstSourceOrdinaryLogCoefficient] using hM
  | succ r =>
    let W (β : Fin S.card → Bool × Bool) : VectorMeasure Ω ℂ :=
      referenceUV_torusCoefficient (r := r+1) L hL V Fin.elim0 β N 0 N j
    have hW (β : Fin S.card → Bool × Bool) : (W β).variation.real univ ≤
        (B.toReal / E) / γ^(r+1) := by
      have h := referenceUV_torusEndpointCoefficient_weightedVariation_le hS L hL V N N
        (r+1) κ ε ρ (ENNReal.ofReal γ) B (hAbs N) Fin.elim0 β
      dsimp only at h
      simp only [pow_zero, mul_one, referenceUV_fermionFugacity, zpow_zero, Real.sqrt_one,
        one_div] at h
      have hw := referenceUV_torusSteinerWeight_one_le (I := Fin S.card ⊕ Fin 0) L κ hκ
      have hv : (W β).variation univ ≤ ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(W β).variation := by
        rw [← lintegral_one]
        exact lintegral_mono hw
      let a := ENNReal.ofReal γ ^ (r+1) * ENNReal.ofReal E
      have hA : a ≠ ⊤ := by unfold a; finiteness
      have ha : a * (W β).variation univ ≤ B := (mul_le_mul' (le_rfl (a := a)) hv).trans h
      have hb := ENNReal.toReal_mono hBt ha
      simp only [a, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hγ.le,
        ENNReal.toReal_ofReal hE.le, ← Measure.real_def] at hb
      apply (le_div_iff₀ (pow_pos hγ _)).mpr
      apply (le_div_iff₀ hE).mpr
      exact (le_of_eq (by ring)).trans hb
    have hsum : ‖∑ β, ∫ᵛ y, T β y ∂[D; W β]‖ ≤ M / γ^(r+1) := by
      refine (norm_sum_le _ _).trans ?_
      unfold M
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun β _ => ?_
      let positiveOrder : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
      let finiteW : IsFiniteMeasure (W β).variation :=
        referenceUV_torusCoefficient_finiteVariation (r := r+1) L hL V _ _ N 0 N j
      calc
        _ ≤ K β * ‖D‖ * (W β).variation.real univ :=
          VectorMeasure.norm_integral_le_of_norm_le_const (Eventually.of_forall (hK β))
        _ ≤ K β * ‖D‖ * ((B.toReal / E) / γ^(r+1)) :=
          mul_le_mul_of_nonneg_left (hW β) (mul_nonneg (hK₀ β) (norm_nonneg D))
        _ = _ := by rw [mul_div_assoc]
    rw [gmt20NativeUVStepLog_coord_eq_pinnedPairing α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL
      V hV hEven hFourier N r S j, norm_mul, norm_pow, div_pow]
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.Reference

