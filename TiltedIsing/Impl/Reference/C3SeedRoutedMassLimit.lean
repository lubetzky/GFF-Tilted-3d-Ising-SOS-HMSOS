-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedRoutedMass
public import TiltedIsing.Impl.Reference.C3SeedChiralKineticTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalPairLimit
import Mathlib.Tactic

/-! # The moving antiperiodic probes at zero momentum -/

public section

open Filter MeasureTheory
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

private theorem movingTwoPointFourier_tendsto
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    (U : ι → VectorMeasure (ℝ × ℝ) ℂ) (V : VectorMeasure (ℝ × ℝ) ℂ)
    (q : ι → ℝ × ℝ) (hq : Tendsto q l (𝓝 0))
    (hU : ∀ᶠ i in l, IsFiniteMeasure (U i).variation) [IsFiniteMeasure V.variation]
    (hVar : Tendsto (fun i => VectorMeasure.etvDist V (U i)) l (𝓝 0)) :
    Tendsto (fun i => twoPointFourier (U i) (q i)) l (𝓝 (twoPointFourier V 0)) := by
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (i : ι) := twoPointFourierPhase (q i)
  have hCont (p : ℝ × ℝ) : Continuous (twoPointFourierPhase p) := by
    unfold twoPointFourierPhase dot
    fun_prop
  have hNorm (p x : ℝ × ℝ) : ‖twoPointFourierPhase p x‖ = 1 := by
    simp [twoPointFourierPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hPoint (x : ℝ × ℝ) : Tendsto (fun i => F i x) l (𝓝 (twoPointFourierPhase 0 x)) := by
    have hc : Continuous (fun p : ℝ × ℝ => twoPointFourierPhase p x) := by
      unfold twoPointFourierPhase dot
      fun_prop
    exact hc.continuousAt.tendsto.comp hq
  have hPlane : Tendsto (fun i => ∫ᵛ x, F i x ∂[B; V]) l
      (𝓝 (twoPointFourier V 0)) :=
    VectorMeasure.tendsto_integral_filter_of_norm_le_const
      (Eventually.of_forall fun i => (hCont (q i)).aestronglyMeasurable)
      ⟨1, Eventually.of_forall fun i => ae_of_all _ fun x => (hNorm (q i) x).le⟩
      (ae_of_all _ hPoint)
  have hVar' : Tendsto (fun i => (V - U i).variation.real Set.univ) l (𝓝 0) := by
    simpa only [Measure.real_def, VectorMeasure.etvDist, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hVar
  have hErr : Tendsto (fun i => (∫ᵛ x, F i x ∂[B; U i]) -
        ∫ᵛ x, F i x ∂[B; V]) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun i => 1 * ‖B‖ * (V - U i).variation.real Set.univ)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hU] with i hi
      let _ : IsFiniteMeasure (V - U i).variation :=
        isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
      have hInt (μ : VectorMeasure (ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
          μ.Integrable (F i) :=
        Integrable.of_bound (hCont (q i)).aestronglyMeasurable 1
          (ae_of_all _ fun x => (hNorm (q i) x).le)
      rw [norm_sub_rev, ← VectorMeasure.integral_sub_vectorMeasure (hInt V) (hInt (U i))]
      exact VectorMeasure.norm_integral_le_of_norm_le_const (ae_of_all _ fun x => (hNorm (q i) x).le)
    · simpa only [mul_zero] using hVar'.const_mul (1 * ‖B‖)
  simpa only [sub_add_cancel, zero_add, twoPointFourier, F, B] using hErr.add hPlane

/-- The finite-period chiral Fourier formula gives the moving probe limit
once the evaluated pinned measures converge in variation. The physical
degree-two factor multiplies the measures before comparison with the
plane pretrim symbol. This applies to each of the four mass probes. -/
theorem packet7C3Native_twoPoint_tendsto_of_evaluatedChiralVolume
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : Fin 2) (n : ℤ × ℤ)
    (V : (f : ℕ) → (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (U : ℝ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius G
    let s := c / 2
    let P := packet7C3Parameters G
    let ω := packet7C3Chirality (referenceLatticeOrientedFlavor G w)
    let χ := decide (referenceLatticeOrientedFlavor G w = 0)
    let X := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
    (∀ β, IsFiniteMeasure (V 2 β).variation) →
    (∀ᶠ L in atTop, ∀ β, IsFiniteMeasure (U L β).variation) →
    (∀ β, Tendsto (fun L => VectorMeasure.etvDist (V 2 β) (U L β)) atTop (𝓝 0)) →
    (∀ᶠ L in atTop, twoPointKernel c L (X L) n ω =
      ∑ β, packet7C3ChiralUVQuadraticTest χ (adaptedMode (s*L) n) β (U L β)) →
    Tendsto (fun L => twoPointKernel c L (X L) n ω) atTop
      (𝓝 (-o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G V) 1
        (jetQuadraticLabels w) (fun _ => 0))) := by
  classical
  intro c s P ω χ X hV hU hVar hNative
  let D (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := x (.inl 1) - x (.inl 0)
  have hD : Measurable D := (measurable_pi_apply _).sub (measurable_pi_apply _)
  let q (L : ℝ) := adaptedMode (s*L) n
  have hq : Tendsto q atTop (𝓝 0) :=
    (GMT20Parameters.tendsto_adaptedMode n).comp (tendsto_id.const_mul_atTop
      (packet7C3PositionScale_pos G))
  have hMap (β : Fin 2 → Bool × Bool) :
      Tendsto (fun L => VectorMeasure.etvDist ((V 2 β).map D) ((U L β).map D))
        atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hVar β)
      (fun _ => zero_le) (fun L => ?_)
    have hSub : (V 2 β).map D - (U L β).map D = (V 2 β - U L β).map D := by
      ext E hE
      simp only [sub_apply, VectorMeasure.map_apply _ hD hE]
    rw [VectorMeasure.etvDist, VectorMeasure.etvDist, hSub]
    refine (VectorMeasure.variation_map_le Set.univ).trans_eq ?_
    rw [Measure.map_apply hD MeasurableSet.univ, Set.preimage_univ]
  have hTest (β : Fin 2 → Bool × Bool) :
      Tendsto (fun L => packet7C3ChiralUVQuadraticTest χ (q L) β (U L β)) atTop
        (𝓝 (packet7C3ChiralUVQuadraticTest χ 0 β (V 2 β))) := by
    let _ : IsFiniteMeasure (V 2 β).variation := hV β
    let _ : IsFiniteMeasure ((V 2 β).map D).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    have hFinite : ∀ᶠ L in atTop, IsFiniteMeasure ((U L β).map D).variation := by
      filter_upwards [hU] with L hL
      let _ : IsFiniteMeasure (U L β).variation := hL β
      exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    unfold packet7C3ChiralUVQuadraticTest
    split_ifs
    · exact movingTwoPointFourier_tendsto _ _ q hq hFinite (hMap β)
    · have hqNeg : Tendsto (fun L => -q L) atTop (𝓝 0) := by simpa using hq.neg
      simpa only [neg_zero] using
        (movingTwoPointFourier_tendsto _ _ (fun L => -q L) hqNeg hFinite (hMap β)).neg
    · exact tendsto_const_nhds
  have hSymbol := packet7C3ContinuumQuadratic_eq_neg_chiralNativeTests G V w 0 hV
  change _ = -∑ β, packet7C3ChiralUVQuadraticTest χ (s⁻¹ • P.chartInv 0) β (V 2 β) at hSymbol
  have hZero : P.chartInv 0 = 0 := by ext <;> simp [GMT20Parameters.chartInv]
  rw [hZero, smul_zero] at hSymbol
  rw [hSymbol, neg_neg]
  exact (tendsto_finsetSum Finset.univ fun β _ => hTest β).congr'
    (hNative.mono fun _ h => h.symm)

end TiltedIsing.Impl.Reference
