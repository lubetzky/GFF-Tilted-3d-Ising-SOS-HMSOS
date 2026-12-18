-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryFirstShellPlane
public import TiltedIsing.Impl.Reference.SelectedOrdinarySuccessorKineticPlane
public import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass
public import TiltedIsing.Impl.Reference.SelectedOrdinaryInputReadout
import TiltedIsing.Impl.Reference.GMT17NativeGeneratedTranslation
import all TiltedIsing.Impl.Reference.SelectedCenteredKinetic
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.ContinuumPinnedPair
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusSum
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Degree-weighted plane coefficients in the depth-one field units -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem retainedRead_rescaleEven (c L T : ℝ) (a u : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (n : ℕ) (β : Fin n → Bool × Bool) (y : Fin n → ℝ × ℝ) :
    nativeCenteredRetainedRead c L T a (read ∘ₗ rescaleEven u) n β y =
      u^(n/2) * nativeCenteredRetainedRead c L T a read n β y := by
  let p l := packet7C3RetainedPositionProbe c L T a (β l) (y l)
  have h := ExteriorAlgebra.ιMulti_range ℂ n (Set.mem_range_self p)
  change read (rescaleEven u (ExteriorAlgebra.ιMulti ℂ n p)) =
    u^(n/2) * read (ExteriorAlgebra.ιMulti ℂ n p)
  rw [GMT17Native.rescaleEven_of_degree u _ h, map_smul, smul_eq_mul]

private theorem coefficientPair_complex_smul {X : Type*} [MeasurableSpace X]
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (z : ℂ)
    (F : X → ℂ) (hF : Measurable F) (C : ℝ) (hC : ∀ x, ‖F x‖ ≤ C) :
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; z • μ]) =
      ∫ᵛ y, z * F y ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let m := μ.variation
  let a := ComplexMeasure.rnDeriv μ m
  have ha : Integrable a m := ComplexMeasure.integrable_rnDeriv μ m
  have hμ : m.withDensityᵥ a = μ := complex_withDensity_rnDeriv_variation μ
  have hzμ : m.withDensityᵥ (z • a) = z • μ := by
    rw [withDensityᵥ_smul, hμ]
  rw [← hzμ, ← hμ, referenceUV_pair_withDensityᵥ _ _ (ha.smul z) F hF C hC]
  rw [referenceUV_pair_withDensityᵥ _ _ ha (fun x => z*F x) (hF.const_mul z) (‖z‖*C)]
  · congr 1
    funext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg _)

/-- The connected ordinary terms entering depth one, expressed in the
outgoing field units, retain both the finite signed reconstruction and
their plane variation limits. One weighted bound holds on both carriers,
linear in the coupling for unary order and quadratic for higher orders. -/
theorem selectedOrdinaryFirstInput_ordinaryPlaneOrders
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ δ C₁ C₂ κ : ℝ, 0 < δ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let u := (1 + nativeStepRatio D g 1)⁻¹
        ∀ n : ℕ,
          let I := Fin (n+1) → NativeCenteredZeroIndex
          let K (p : I) := ∀ l, Finset (Fin (nativeCenteredZeroDegree (p l)))
          ∃ (f : ∀ p : I, K p → ℕ) (β : ∀ (p : I) (k : K p), Fin (f p k) → Bool × Bool)
            (ν : ℝ → ∀ (p : I) (k : K p), VectorMeasure ((Fin (f p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (νplane : ∀ (p : I) (k : K p), VectorMeasure ((Fin (f p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
            (E : I → ℝ≥0∞),
            (∀ L p k, IsFiniteMeasure (ν L p k).variation) ∧
            (∀ p k, IsFiniteMeasure (νplane p k).variation) ∧
            (∀ p k, Tendsto (fun L => VectorMeasure.etvDist (ν L p k) (νplane p k)) atTop (𝓝 0)) ∧
            let bound := if n = 0 then ENNReal.ofReal (C₁ * ‖g‖)
              else ENNReal.ofReal (C₂ * ‖g‖^2) * (2 : ℝ≥0∞)⁻¹ ^ (n-1)
            (∑' p, E p) ≤ bound ∧
            (∑' p, ∑ k, ENNReal.ofReal (a^(f p k)) *
              (∫⁻ x, referencePlanar_steinerWeight κ x ∂(νplane p k).variation)) ≤ bound ∧
            ∀ (L : ℝ), 0 < L → ∀ (hSide : 1 ≤ t*L), ‖adaptedMode L (0,0)‖ ≤ c →
            let T := t*L
            letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
            (∀ p, (∑ k, ENNReal.ofReal (a^(f p k)) *
              (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(ν L p k).variation)) ≤ E p) ∧
            ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
              (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
              let test := nativeCenteredRetainedRead c L T A read
              (∀ k γ (y : Fin k → ℝ × ℝ) z, test k γ (fun l => y l + z) = test k γ y) →
              let X := gmt20NativeShellInput Q c L (nativeStepRatio D g 0)
                (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 0 L)
              HasSum (fun p => (T : ℂ)^2 * ∑ k, ∫ᵛ y, test (f p k) (β p k) (y ∘ Sum.inl)
                ∂[ContinuousLinearMap.mul ℝ ℂ; ν L p k])
                (read (rescaleEven u
                  (stepLogCoefficient (nativeReceivingCovariance D g L 0) (substitute X) (n+1)))) := by
  classical
  have ha₂ : 1 ≤ 2*a := by linarith
  obtain ⟨d,C₁,C₂,κ,hd,hC₁,hC₂,hκ,H⟩ := selectedOrdinaryFirstShell_weightedPlaneOrders P (2*a) ha₂
  obtain ⟨dz,C,hdz,hC,hz⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  refine ⟨min d (min dz (2*C)⁻¹),C₁,C₂,κ,lt_min hd (lt_min hdz (by positivity)),hC₁,hC₂,hκ,?_⟩
  intro i g hg D c t Q A u n I K
  have hg₀ := hg.trans_le (min_le_left _ _)
  have hg₁ := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨_,_,hz₁⟩ := hz i g hg₁
  have hz₂ : ‖nativeStepRatio D g 1‖ ≤ 1/2 := hz₁.trans (by
    have h := hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [inv_eq_one_div, lt_div_iff₀ (show 0 < 2*C by positivity)] at h
    nlinarith only [h])
  obtain ⟨f,β,U,V,E,hFin,hPfin,hLim,hE,hReconstruct⟩ := H i g hg₀ n
  let ν L p k := u ^ (f p k/2) • U L p k
  let νplane p k := u ^ (f p k/2) • V p k
  have hν (L) (p) (k) : IsFiniteMeasure (ν L p k).variation := by
    have := hFin L p k
    dsimp only [ν]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hplane (p) (k) : IsFiniteMeasure (νplane p k).variation := by
    have := hPfin p k
    dsimp only [νplane]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hνlim (p) (k) : Tendsto (fun L => VectorMeasure.etvDist (ν L p k) (νplane p k)) atTop (𝓝 0) :=
    tendsto_scaledCoefficient_variation _ (fun L => U L p k) (V p k) (hLim p k)
  refine ⟨f,β,ν,νplane,E,hν,hplane,hνlim,?_⟩
  intro bound
  have hmass (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L) (hp : ‖adaptedMode L (0,0)‖ ≤ c) :
      let : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
      ∀ p, (∑ k, ENNReal.ofReal (a^(f p k)) *
        ∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(ν L p k).variation) ≤ E p := by
    intro hT p
    let : Fact (0 < t*L) := hT
    refine le_trans ?_ ((hReconstruct L hL hSide hp).1 p)
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [ν, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, ← mul_assoc, ← enorm_eq_nnnorm]
    exact mul_le_mul' (degreeWeight_pay_division (zero_lt_one.trans_le ha) hz₂ _) le_rfl
  refine ⟨hE,?_,?_⟩
  · have ht : 0 < t := half_pos (packet7Radius_pos D)
    let L (k : ℕ) := referencePlanar_side k / t
    have hL : Tendsto L atTop atTop := referencePlanar_side_tendsto.atTop_div_const ht
    have hPeriod (k : ℕ) : t*L k = referencePlanar_side k := mul_div_cancel₀ _ ht.ne'
    refine selectedOrdinaryPlaneMass_le_of_etvDist f a κ hκ.le (fun k => ν (L k)) νplane
      (fun p k => (hνlim p k).comp hL) bound ?_
    have hp : ∀ᶠ L : ℝ in atTop, ‖adaptedMode L (0,0)‖ ≤ c :=
      projectedTorus_lowestMode_tendsto.norm.eventually_le_const (by rw [norm_zero]; exact packet7Radius_pos D)
    filter_upwards [hL.eventually hp] with k hk
    have hs : 1 ≤ t*L k := (hPeriod k).symm ▸ referencePlanar_one_le_side k
    have hpos : 0 < L k := div_pos (referencePlanar_side_pos k) ht
    simpa only [referencePlanar_torusSteinerWeight, hPeriod k] using
      (ENNReal.tsum_le_tsum (hmass (L k) hpos hs hk)).trans hE
  · intro L hL hSide hp T
    let : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
    refine ⟨hmass L hL hSide hp, ?_⟩
    intro read hr hmask test htrans X
    let read' := read ∘ₗ rescaleEven u
    have hOne : rescaleEven (m := irDim c L) u 1 = 1 := by
      let p : Fin 0 → Gen (irDim c L) := Fin.elim0
      simpa only [ExteriorAlgebra.ιMulti_zero_apply, Nat.zero_div, pow_zero, one_smul] using
        GMT17Native.rescaleEven_of_degree u _ (ExteriorAlgebra.ιMulti_range ℂ 0 (Set.mem_range_self p))
    have hr' : read' 1 = 0 := by simp only [read', LinearMap.comp_apply, hOne, hr]
    have hmask' (Y : Alg (irDim c L)) : read' (nativeReceivingLowModeProjection c L 0 Y) = read' Y := by
      change read (rescaleEven u (nativeReceivingLowModeProjection c L 0 Y)) = read (rescaleEven u Y)
      rw [← show nativeReceivingLowModeProjection c L 0 (rescaleEven u Y) =
        rescaleEven u (nativeReceivingLowModeProjection c L 0 Y) from torus_rescale _ _ _, hmask]
    have htrans' (k γ y w) :
        nativeCenteredRetainedRead c L T A read' k γ (fun l => y l + w) =
          nativeCenteredRetainedRead c L T A read' k γ y := by
      have hShift : nativeCenteredRetainedRead c L T A read k γ (fun l => y l + w) =
          nativeCenteredRetainedRead c L T A read k γ y := htrans k γ y w
      simp only [read', retainedRead_rescaleEven, hShift]
    refine ((hReconstruct L hL hSide hp).2 read' hr' hmask' htrans').congr_fun ?_
    intro p
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have : IsFiniteMeasure (U L p k).variation := hFin L p k
    let F (y : (Fin (f p k) ⊕ Fin 0) → ℝ × ℝ) := test (f p k) (β p k) (y ∘ Sum.inl)
    obtain ⟨hF₀,B,hB⟩ := nativeCenteredRetainedRead_measurable_bounded c L T A read (f p k) (β p k)
    have hF : Measurable F := hF₀.comp
      (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin (f p k) ⊕ Fin 0))
    simpa only [read', retainedRead_rescaleEven] using
      (coefficientPair_complex_smul (U L p k) (u^(f p k/2)) F hF B (fun y => hB (y ∘ Sum.inl)))

end TiltedIsing.Impl.Reference.Packet7R1
