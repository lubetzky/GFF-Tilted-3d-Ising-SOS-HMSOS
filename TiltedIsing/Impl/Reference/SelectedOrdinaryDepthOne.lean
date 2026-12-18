-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadoutPlane
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass
import Mathlib.Tactic

/-! # The signed spatial coefficient family of the depth-one ordinary input -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- On the guarded first successor, the signed plane families used
in the ordinary budget reconstruct tests of the actual finite-period
input. The compensated degree-two coefficient enters the first
connected order, and the positive-field coefficients carry the
outgoing field division. -/
theorem selectedOrdinaryFirstInput_signedPlaneOrders
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ δ C₁ C₂ Ck κ κk : ℝ, 0 < δ ∧ 0 < C₁ ∧ 0 < C₂ ∧ 0 < Ck ∧ 0 < κ ∧ 0 < κk ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let t := c/2
        let Q := packet7C3Parameters D
        let A : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
        let z := nativeStepRatio D g 1
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let I n := Fin (n+1) → NativeCenteredZeroIndex
        let K (n : ℕ) (p : I n) := ∀ l, Finset (Fin (nativeCenteredZeroDegree (p l)))
        let M (n : ℕ) := if n = 0 then ENNReal.ofReal (C₁ * ‖g‖)
          else ENNReal.ofReal (C₂ * ‖g‖^2) * (2 : ℝ≥0∞)⁻¹ ^ (n-1)
        let μ (L : ℝ) (w : ℤˣ) := (-(1+z)⁻¹) •
          nativeCenteredC3KineticCoefficient Q t (t*L) 1 z A w
        let μplane (w : ℤˣ) := (-(1+z)⁻¹) •
          (volume.withDensityᵥ (shellInverseFourierInterpolation
            (fun q => A^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 1 z w q))).map
              nativeCenteredKineticPositions
        ∃ (f : ∀ n p, K n p → ℕ) (β : ∀ n p k, Fin (f n p k) → Bool × Bool)
          (ν : ℝ → ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (νplane : ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (E : ∀ n, I n → ℝ≥0∞),
          ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 1 ≠ 0 ∧
          (∀ w, IsFiniteMeasure (μplane w).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (μ L w) (μplane w)) atTop (𝓝 0) ∧
            (∫⁻ x, referencePlanar_steinerWeight κk x ∂(μplane w).variation) ≤
              ENNReal.ofReal (Ck * ‖g‖)) ∧
          (∀ L n p k, IsFiniteMeasure (ν L n p k).variation) ∧
          (∀ n p k, IsFiniteMeasure (νplane n p k).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (ν L n p k) (νplane n p k)) atTop (𝓝 0)) ∧
          (∀ n, (∑' p, E n p) ≤ M n) ∧
          (∀ n, (∑' p, ∑ k, ENNReal.ofReal (a^(f n p k)) *
            (∫⁻ x, referencePlanar_steinerWeight κ x ∂(νplane n p k).variation)) ≤ M n) ∧
          ∀ᶠ L : ℝ in atTop, ∀ (hSide : 1 ≤ t*L),
            let T := t*L
            letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
            nativeReceivingVacuum D g L 0 ≠ 0 ∧
            (∀ w, IsFiniteMeasure (μ L w).variation ∧
              (∫⁻ x, referenceUV_torusSteinerWeight T κk x ∂(μ L w).variation) ≤
                ENNReal.ofReal (Ck * ‖g‖)) ∧
            (∀ n p, (∑ k, ENNReal.ofReal (a^(f n p k)) *
              (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(ν L n p k).variation)) ≤ E n p) ∧
            ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
              (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
              (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
              let test := nativeCenteredRetainedRead c L T A read
              (∀ k γ (y : Fin k → ℝ × ℝ) w, test k γ (fun l => y l + w) = test k γ y) →
              let R n := ∑' p, (T : ℂ)^2 * ∑ k, ∫ᵛ y, test (f n p k) (β n p k) (y ∘ Sum.inl)
                ∂[ContinuousLinearMap.mul ℝ ℂ; ν L n p k]
              let S := ∑ w : ℤˣ, read (nativeCenteredPairedWord c L T A
                (fun i : Fin 2 => (decide (w = 1), i = 0)) (μ L w))
              HasSum (fun n => R n + if n = 0 then S else 0)
                (read (gmt20NativeShellInput Q c L z (V 1 L))) := by
  classical
  obtain ⟨d,C₁,C₂,κ,hd,hC₁,hC₂,hκ,H⟩ := selectedOrdinaryFirstInput_ordinaryPlaneOrders P a ha
  obtain ⟨dk,Ck,κk,hdk,hCk,hκk,HK⟩ := selectedOrdinaryFirstInput_kineticPlaneBudget P
  obtain ⟨dr,hdr,HR⟩ := selectedOrdinaryFirstInput_test_hasSum P
  refine ⟨min d (min dk dr),C₁,C₂,Ck,κ,κk,lt_min hd (lt_min hdk hdr),hC₁,hC₂,hCk,hκ,hκk,?_⟩
  intro i g hg D c t Q A z V I K M μ μplane
  simp only [lt_min_iff] at hg
  obtain ⟨_,hKplane,hKfin⟩ := HK i g hg.2.1
  obtain ⟨hz,hDiv,hR⟩ := HR i g hg.2.2
  have hOrd n := H i g hg.1 n
  choose f β U Uplane E hFin hPlane hLim hE hPlaneMass hTest using hOrd
  have hKplane' (w : ℤˣ) :
      IsFiniteMeasure (μplane w).variation ∧
      Tendsto (fun L => VectorMeasure.etvDist (μ L w) (μplane w)) atTop (𝓝 0) ∧
      (∫⁻ x, referencePlanar_steinerWeight κk x ∂(μplane w).variation) ≤
        ENNReal.ofReal (Ck * ‖g‖) := by
    have ht : 0 < t := half_pos (packet7Radius_pos D)
    let L (k : ℕ) := referencePlanar_side k / t
    have hL : Tendsto L atTop atTop := referencePlanar_side_tendsto.atTop_div_const ht
    refine ⟨(hKplane w).1,(hKplane w).2,?_⟩
    refine (steinerVariation_le_liminf_of_etvDist κk hκk.le (fun k => μ (L k) w)
      (μplane w) ((hKplane w).2.comp hL)).trans ?_
    refine (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun k => ?_))
    have hPeriod : t*L k = referencePlanar_side k := mul_div_cancel₀ _ ht.ne'
    let : Fact (0 < t*L k) := ⟨hPeriod.symm ▸ referencePlanar_side_pos k⟩
    have hBound := (hKfin (L k) w).2
    change (∫⁻ x, referenceUV_torusSteinerWeight (t*L k) κk x ∂(μ (L k) w).variation) ≤ _ at hBound
    simpa only [referencePlanar_torusSteinerWeight, hPeriod] using hBound
  refine ⟨f,β,fun L n => U n L,Uplane,E,hz,hDiv,hKplane',fun L n => hFin n L,
    fun n p k => ⟨hPlane n p k,hLim n p k⟩,hE,hPlaneMass,?_⟩
  have hp : ∀ᶠ L : ℝ in atTop, ‖adaptedMode L (0,0)‖ ≤ c :=
    (eventually_zeroMode_mem D).mono fun L hL =>
      (norm_le_planeNorm _).trans ((Finset.mem_filter.mp hL).2.le)
  filter_upwards [hR, hp, eventually_gt_atTop (0 : ℝ)] with L hRead hMode hL
  intro hSide T
  let : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  have hK := hKfin L
  refine ⟨hRead.1,hK,fun n p => (hTest n L hL hSide hMode).1 p,?_⟩
  intro read hr hm₀ hm₁ test ht R S
  have hraw (w : ℤˣ) : IsFiniteMeasure (nativeCenteredC3KineticCoefficient Q t T 1 z A w).variation := by
    let b := -(1+z)⁻¹
    have hb : b ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hDiv)
    have : IsFiniteMeasure (μ L w).variation := (hK w).1
    have he : nativeCenteredC3KineticCoefficient Q t T 1 z A w = b⁻¹ • μ L w := by
      dsimp only [μ]
      rw [show -(1+z)⁻¹ = b from rfl, smul_smul, inv_mul_cancel₀ hb, one_smul]
    rw [he, VectorMeasure.variation_smul]
    refine ⟨?_⟩
    change (‖b⁻¹‖₊ : ℝ≥0∞) * (μ L w).variation Set.univ < ⊤
    exact (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)).lt_top
  have hKin := nativeOrdinaryFirstInput_kinetic_test_eq D g hL read hraw hm₁
  refine (hRead.2 read hr).congr_fun fun n => ?_
  have hOrd := ((hTest n L hL hSide hMode).2 read hr hm₀ ht).tsum_eq
  by_cases hn : n = 0
  · subst n
    simp only [ite_true, sub_eq_add_neg, map_add]
    exact congrArg₂ (· + ·) hOrd hKin.symm
  · simp only [hn, ite_false, sub_zero, add_zero]
    exact hOrd

end TiltedIsing.Impl.Reference.Packet7R1
