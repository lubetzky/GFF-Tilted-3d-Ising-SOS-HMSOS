-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryQuadraticLimit
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticSeries
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistoryPointwise
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Signed quadratic series for the next native ratio -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- A signed spatial reconstruction of the actual outgoing native quadratic
gives the plane kinetic slope and the bound on the recomputed native ratio.
The common envelope dominates the individual retained words before taking
the plane limit, with the derivative charged at the incoming spatial radius. -/
theorem selectedNativeKineticSuccessor_of_signedQuadraticSeries
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (r κ : ℝ) (hr : 0 < r) (hκ : 0 ≤ κ)
    {I : Type*} (β : I → Fin 2 → Bool × Bool)
    (μ : ℝ → I → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (ν : I → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (μ L i).variation] [∀ i, IsFiniteMeasure (ν i).variation]
    (hν : ∀ i, Integrable (fun x => ‖x (.inl 1) - x (.inl 0)‖^2) (ν i).variation)
    (hVar : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (μ L i) (ν i)) atTop (𝓝 0))
    (E : I → ℝ≥0∞) (hE : (∑' i, E i) ≠ ⊤) :
    let c := packet7InitialRadius D
    let t := c/2
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (t^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let V (L : ℝ) := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g (j+1) L
    let R (L : ℝ) (i : I) := (↑(t*L) : ℂ)^2 * ∫ᵛ x, nativeCenteredRetainedRead c L (t*L) a
      (nativeKineticTestTwo c L) 2 (β i) (x ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; μ L i]
    let J (i : I) := if (β i 0 = (true,true) ∧ β i 1 = (true,false)) ∨
      (β i 0 = (true,false) ∧ β i 1 = (true,true)) then
      (Q.sqrtDisc : ℂ) * twoPointFourierFirstMomentTwo ((ν i).map (fun x => x (.inl 1) - x (.inl 0)))
      else 0
    (∀ᶠ L : ℝ in atTop, ∀ hT : 0 < t*L,
      letI : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
      ∀ i, (∫⁻ x, referenceUV_torusSteinerWeight (r*(t*L)) κ (fun l => r • x l)
        ∂(μ L i).variation) ≤ E i) →
    (∀ᶠ L : ℝ in atTop, HasSum (R L) (nativeKineticTestTwo c L (V L))) →
    Tendsto (fun L => nativeKineticTestTwo c L (V L)) atTop (𝓝 (∑' i, J i)) ∧
      ‖nativeStepRatio D g (j+1)‖ₑ ≤ ENNReal.ofReal r⁻¹ * (∑' i, E i) := by
  classical
  intro c t Q a V R J hMass hSeries
  have hEf (i : I) : E i ≠ ⊤ :=
    ((ENNReal.le_tsum (f := E) i).trans_lt (lt_top_iff_ne_top.mpr hE)).ne
  let A := ENNReal.ofReal (Q.sqrtDisc / r)
  let B (i : I) := A * E i
  have hB : (∑' i, B i) ≠ ⊤ := by
    rw [show (∑' i, B i) = A * ∑' i, E i from ENNReal.tsum_mul_left]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hE
  have hBf (i : I) : B i ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hEf i)
  have hRlim (i : I) : Tendsto (fun L => R L i) atTop (𝓝 (J i)) := by
    apply selectedOrdinaryQuadraticRetainedRead_tendsto D r κ (E i).toReal hr hκ (β i)
      (fun L => μ L i) (ν i) (hν i) (hVar i)
    filter_upwards [hMass] with L hL hT
    simpa only [ENNReal.ofReal_toReal (hEf i)] using hL hT i
  have hRbound : ∀ᶠ L : ℝ in atTop, ∀ i, ‖R L i‖ₑ ≤ B i := by
    filter_upwards [hMass, eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D]
      with L hL hpos hMode i
    have hT : 0 < t*L := mul_pos (half_pos (packet7Radius_pos D)) hpos
    let periodPositive : Fact (0 < r*(t*L)) := ⟨mul_pos hr hT⟩
    refine (selectedOrdinaryQuadraticRetainedRead_enorm_le D hpos hMode r κ hr hκ (β i) (μ L i)).trans ?_
    exact mul_le_mul' le_rfl (hL hT i)
  have hBnorm (i : I) : ‖(B i).toReal‖ₑ = B i := by
    rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hBf i)]
  have hSummable : Summable (fun i => (B i).toReal) := by
    have h : (∑' i, ‖(B i).toReal‖ₑ) ≠ ⊤ := by simpa only [hBnorm] using hB
    simpa only [Real.norm_of_nonneg ENNReal.toReal_nonneg] using
      tsum_enorm_ne_top_iff_summable_norm.mp h
  have hLimit : Tendsto (fun L => nativeKineticTestTwo c L (V L)) atTop (𝓝 (∑' i, J i)) := by
    refine (tendsto_tsum_of_dominated_convergence hSummable hRlim ?_).congr'
      (hSeries.mono fun L hL => hL.tsum_eq)
    filter_upwards [hRbound] with L hL i
    simpa only [toReal_enorm] using ENNReal.toReal_mono (hBf i) (hL i)
  refine ⟨hLimit, ?_⟩
  have hJ (i : I) : ‖J i‖ₑ ≤ B i :=
    le_of_tendsto (hRlim i).enorm (hRbound.mono fun _ hL => hL i)
  have hJsum : ‖∑' i, J i‖ₑ ≤ A * ∑' i, E i := by
    rw [← show (∑' i, B i) = A * ∑' i, E i from ENNReal.tsum_mul_left]
    exact enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum hJ)
  rw [nativeStepRatio_succ_eq_of_kinetic_limit D g j _ hLimit, div_eq_mul_inv, enorm_mul,
    enorm_neg, ← ofReal_norm (x := (Q.sqrtDisc : ℂ)⁻¹), norm_inv,
    Complex.norm_of_nonneg Q.sqrtDisc_pos.le]
  refine (mul_le_mul' hJsum le_rfl).trans_eq ?_
  dsimp only [A]
  rw [mul_right_comm, ← ENNReal.ofReal_mul (div_nonneg Q.sqrtDisc_pos.le hr.le)]
  congr 2
  field_simp [Q.sqrtDisc_pos.ne', hr.ne']

end TiltedIsing.Impl.Reference.Packet7R1
