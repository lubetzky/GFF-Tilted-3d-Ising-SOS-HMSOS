-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneInput
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledInput
import TiltedIsing.Impl.Reference.NativeCoefficientLift
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.PositionShellMassLimit
import TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import Mathlib.Tactic

/-! # Receiving-mask readout of the prepared ordinary seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The two representations of the depth-zero kinetic subtraction
give the same prepared action on the actual receiving mask. -/
private theorem ordinaryZeroSeed_projection_eq (D : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) :
    let P := packet7C3Parameters D
    let c := packet7InitialRadius D
    let z := nativeStepRatio D g 0
    let Q := nativeReceivingLowModeProjection c L 0
    let V := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
    Q (rescaleEven (1+z)⁻¹ (V - nativeCenteredKinetic P c L 0 z)) =
      Q (gmt20NativeShellInput P c L z (gmt20NativePotential P packet7C3UVProfile
        c packet7Gaussian g 0 L)) := by
  intro P c z Q V
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  have hK : Q K = Q (nativeCenteredKinetic P c L 0 z) :=
    masked_localKinetic_eq P (packet7Radius_pos D) L 0 z
  have hR (Y : Alg (irDim c L)) :
      Q (rescaleEven (1+z)⁻¹ Y) = rescaleEven (1+z)⁻¹ (Q Y) :=
    torus_rescale (fun i => if blockMode i ∈ lowShellModes c L 0 then 1 else 0) (1+z)⁻¹ Y
  change Q (rescaleEven (1+z)⁻¹ (V - nativeCenteredKinetic P c L 0 z)) =
    Q (rescaleEven (1+z)⁻¹ (V - K))
  simp only [hR, map_sub, hK]

private theorem steinerWeight_half_le {G : Type*} [PseudoMetricSpace G]
    (κ R : ℝ) (hκ : 0 ≤ κ) (hR : 0 ≤ R) (X : Finset G) :
    referenceUV_steinerWeight (κ/2) X ≤
      (1+R^2)^2 * Real.exp (κ*R) +
        Real.exp (-κ*R) * referenceUV_steinerWeight κ X := by
  let s := referenceUV_steinerLength X
  by_cases hs : s ≤ R
  · have hdiam : Metric.diam (X : Set G) ≤ R^2 := by
      apply Metric.diam_le_of_forall_dist_le (sq_nonneg R)
      intro x hx y hy
      have hh := (referenceUV_sqrt_dist_le_steinerLength hx hy).trans hs
      nlinarith [Real.sq_sqrt (dist_nonneg (x := x) (y := y)), mul_nonneg
        (sub_nonneg.mpr hh) (add_nonneg hR (Real.sqrt_nonneg (dist x y)))]
    apply le_trans ?_ (le_add_of_nonneg_right (by
      unfold referenceUV_steinerWeight
      positivity))
    unfold referenceUV_steinerWeight
    have hexp : 2 * (κ/2) * s ≤ κ*R := by nlinarith [mul_le_mul_of_nonneg_left hs hκ]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le (sq_nonneg _)
  · apply le_trans ?_ (le_add_of_nonneg_left (by positivity))
    unfold referenceUV_steinerWeight
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have he := mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hs)) hκ
    change 2 * (κ/2) * s ≤ -κ*R + 2*κ*s
    linarith

/-- Unweighted variation convergence and a common weighted bound imply
variation convergence at half the spatial exponent. -/
theorem steinerVariation_half_tendsto {I : Type*} [Fintype I] [Nonempty I]
    {t κ : ℝ} (ht : 0 < t) (hκ : 0 < κ)
    (U : ℝ → VectorMeasure (I → ℝ × ℝ) ℂ) (V : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hlim : Tendsto (fun L => (U L - V).variation univ) atTop (𝓝 0))
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hstrong : ∀ (L : ℝ) (hSide : 1 ≤ t*L),
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L - V).variation) ≤ B) :
    Tendsto (fun L : ℝ => if hSide : 1 ≤ t*L then
        haveI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L - V).variation
      else 0) atTop (𝓝 0) := by
  classical
  have hExp : Tendsto (fun R : ℝ => Real.exp (-κ*R)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos hκ)).2 tendsto_id)
  have hTail : Tendsto (fun R : ℝ => ENNReal.ofReal (Real.exp (-κ*R)) * B) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp) (Or.inr hB)
  refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
  have hHalf : 0 < ε/2 := ENNReal.half_pos (ne_of_gt hε)
  obtain ⟨R, hR, hSmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (ENNReal.tendsto_nhds_zero.mp hTail (ε/2) hHalf)).exists
  let A := ENNReal.ofReal ((1+R^2)^2 * Real.exp (κ*R))
  have hMass : Tendsto (fun L => A * (U L - V).variation univ) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim (a := A)
      (Or.inr ENNReal.ofReal_ne_top)
  have hSide : ∀ᶠ L : ℝ in atTop, 1 ≤ t*L :=
    (tendsto_id.const_mul_atTop ht).eventually (eventually_ge_atTop 1)
  filter_upwards [hSide, ENNReal.tendsto_nhds_zero.mp hMass (ε/2) hHalf] with L hL hm
  rw [dite_eq_left hL]
  letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
  let w := referenceUV_torusSteinerWeight (I := I) (t*L) κ
  let a := ENNReal.ofReal (Real.exp (-κ*R))
  calc
    _ ≤ ∫⁻ x, A + a*w x ∂(U L - V).variation := by
      refine lintegral_mono fun x => ?_
      unfold A a w referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)]
      · exact ENNReal.ofReal_le_ofReal (steinerWeight_half_le κ R hκ.le hR _)
      · unfold referenceUV_steinerWeight
        positivity
    _ = A * (U L - V).variation univ + a * (∫⁻ x, w x ∂(U L - V).variation) := by
      rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul _
        (referenceUV_torusSteinerWeight_measurable _ _)]
    _ ≤ ε := ((add_le_add hm (mul_le_mul' le_rfl (hstrong L hL))).trans
      (add_le_add le_rfl hSmall)).trans_eq (ENNReal.add_halves ε)

/-- The signed depth-zero words with empty derivative lists reconstruct
the actual prepared ordinary action for every receiving-mask read.
The torus and plane words share the same labels and the same degree
and spatial mass bounds. -/
theorem selectedPositionOrdinaryZeroSeed_maskedReads_and_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ L₀ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 0 ≠ 0 ∧
      (∀ L ≥ L₀, ∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) ∧
      (∀ L > 0, 1 ≤ t*L → ((0 : ℤ),(0 : ℤ)) ∈ irModes c L →
        nativeReceivingVacuum D g L 0 ≠ 0) ∧
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
        Tendsto (fun L : ℝ => if hSide : 1 ≤ t*L then
          haveI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          ∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L l - V l).variation)
          else 0) atTop (𝓝 0) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let X := gmt20NativeShellInput Q c L z
            (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
          ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ,
            (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
            HasSum (fun l => read (nativeOrdinaryPairedJetWord c L T a
              (nativeCenteredZeroColors l) (fun _ => []) (U L l))) (read X)) ∧
        (∀ (L : ℝ) (hSide : 1 ≤ t*L),
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L l).variation)) ≤
              ENNReal.ofReal (C*‖g‖)) ∧
        (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) *
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation)) ≤ ENNReal.ofReal (C*‖g‖) := by
  obtain ⟨d₀,_,_,L₀,hd₀,_,_,HGuard⟩ := selectedCenteredZero_planeInputMass P ρ hρ
  obtain ⟨d,C,κ,hd,hC,hκ,H⟩ := selectedCenteredZeroInput_weightedMeasureLimit P ρ hρ
  refine ⟨min d₀ d,6*C,κ,L₀,lt_min hd₀ hd,by positivity,hκ,?_⟩
  intro i g hg D Q c t z a
  obtain ⟨hz, hDiv, hUV, hVac, _⟩ := HGuard i g (hg.trans_le (min_le_left _ _))
  obtain ⟨U,V,hU,hV,hlim,hreads,henvelope⟩ := H i g (hg.trans_le (min_le_right _ _))
  let e (l : NativeCenteredZeroIndex) := match l with
    | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
    | .inr _ => 1
  let M (l : NativeCenteredZeroIndex) := ENNReal.ofReal (C*‖g‖) * e l
  let price (l : NativeCenteredZeroIndex) := ENNReal.ofReal (ρ^nativeCenteredZeroDegree l)
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hM : (∑' l, M l) ≤ ENNReal.ofReal (6*C*‖g‖) := by
    refine (nativeCenteredZeroEnvelope_tsum_le (C*‖g‖)).trans_eq ?_
    rw [← show ENNReal.ofReal (6 : ℝ) = 6 by norm_num, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  have hnonempty (l : NativeCenteredZeroIndex) :
      Nonempty (Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) := by
    have hh : 0 < nativeCenteredZeroDegree l := by
      cases l with
      | inl k => exact zero_lt_two.trans_le k.1.property.1
      | inr w => exact Nat.zero_lt_succ 1
    exact ⟨.inl ⟨0,hh⟩⟩
  have hplane (l : NativeCenteredZeroIndex) : price l *
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V l).variation) ≤ M l := by
    letI := hnonempty l
    exact receivingPlane_steinerMass_le_of_tendsto ht hκ.le (fun L => U L l) (V l) (hlim l)
      _ _ ENNReal.ofReal_ne_top (fun L hL => henvelope L hL l)
  refine ⟨hz,hDiv,hUV,hVac,U,V,hU,hV,hlim,?_,?_,?_,(ENNReal.tsum_le_tsum hplane).trans hM⟩
  · let W (L : ℝ) (l : NativeCenteredZeroIndex) :=
      if hSide : 1 ≤ t*L then
        haveI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L l - V l).variation
      else 0
    have hstrong (l : NativeCenteredZeroIndex) (L : ℝ) (hSide : 1 ≤ t*L) :
        letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
        price l * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
          ∂(U L l - V l).variation) ≤ M l + M l := by
      letI := hnonempty l
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
      let S := referenceUV_torusSteinerWeight (I := Fin (nativeCenteredZeroDegree l) ⊕ Fin 0)
        (t*L) κ
      calc
        _ ≤ price l * (∫⁻ x, S x ∂((U L l).variation + (V l).variation)) :=
          mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
        _ = price l * (∫⁻ x, S x ∂(U L l).variation) +
            price l * (∫⁻ x, S x ∂(V l).variation) := by rw [lintegral_add_measure, mul_add]
        _ ≤ _ := add_le_add (henvelope L hSide l) ((mul_le_mul' le_rfl
          (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar (t*L) κ hκ.le))).trans
            (hplane l))
    have hsum : (∑' l, (M l + M l)) < ⊤ := by
      rw [ENNReal.tsum_add]
      exact ENNReal.add_lt_top.mpr ⟨hM.trans_lt ENNReal.ofReal_lt_top, hM.trans_lt ENNReal.ofReal_lt_top⟩
    have hw (L : ℝ) (l : NativeCenteredZeroIndex) : price l * W L l ≤ M l + M l := by
      unfold W
      split
      · rename_i hSide
        apply le_trans (mul_le_mul' le_rfl (lintegral_mono ?_)) (hstrong l L hSide)
        intro x
        unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
          referenceUV_steinerWeight
        apply ENNReal.ofReal_le_ofReal
        gcongr
        · letI := hnonempty l
          exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
        · linarith
      · simp
    have hW (l : NativeCenteredZeroIndex) : Tendsto (fun L => W L l) atTop (𝓝 0) := by
      letI := hnonempty l
      have hprice : 1 ≤ price l := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
      exact steinerVariation_half_tendsto ht hκ (fun L => U L l) (V l) (hlim l)
        (M l + M l) (ne_top_of_le_ne_top hsum.ne (ENNReal.le_tsum (f := fun k => M k + M k) l)) (fun L hL =>
          (le_mul_of_one_le_left' hprice).trans (hstrong l L hL))
    refine (tendsto_massSum_zero_of_envelope (fun L l => price l * W L l)
      (fun l => M l + M l) hsum (Eventually.of_forall hw) (fun l => by
        simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hW l) (a := price l)
          (Or.inr ENNReal.ofReal_ne_top))).congr fun L => ?_
    by_cases hL : 1 ≤ t*L <;> simp [W, hL, price]
  ·
    intro L hL hSide T X read hread
    letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
    let J := rescaleEven (1+z)⁻¹
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
        nativeCenteredKinetic Q c L 0 z)
    let row l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (U L l)
    have hsum := nativeReceiving_hasSum_of_coordinateReconstruction c L 0 X J row row
      (ordinaryZeroSeed_projection_eq D g L) (fun _ => rfl) (hreads L hL hSide).2.2 read hread
    rw [hread] at hsum
    simpa only [nativeOrdinaryPairedJetWord_nil, row] using hsum
  · intro L hL
    exact (ENNReal.tsum_le_tsum (henvelope L hL)).trans hM

end TiltedIsing.Impl.Reference.Packet7R1
