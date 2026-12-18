-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryFirstShellWords
public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadoutPlane
import TiltedIsing.Impl.Reference.SelectedOrdinaryTranslation
import TiltedIsing.Impl.Reference.SelectedOrdinaryHaarCoordinates
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPreparedPlane
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroBudget
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredWordPairing
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Individual word bounds for the actual prepared first successor -/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The prepared depth-one input uses the individual signed connected words
with the outgoing field divisor and the separate localized kinetic subtraction.
The same words reconstruct each positive even slow coordinate and have a
summable cutoff-independent envelope and individual plane limits. -/
theorem selectedOrdinaryFirstInput_wordEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 1 ≤ a) :
    ∃ δ C Ck κ κk : ℝ, 0 < δ ∧ 0 < C ∧ 0 < Ck ∧ 0 < κ ∧ 0 < κk ∧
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
        let μ (L : ℝ) (w : ℤˣ) := (-(1+z)⁻¹) •
          nativeCenteredC3KineticCoefficient Q t (t*L) 1 z A w
        let μplane (w : ℤˣ) := (-(1+z)⁻¹) •
          (volume.withDensityᵥ (shellInverseFourierInterpolation
            (fun q => A^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 1 z w q))).map
              nativeCenteredKineticPositions
        ∃ (f : ∀ n p, K n p → ℕ) (β : ∀ n p k, Fin (f n p k) → Bool × Bool)
          (ν : ℝ → ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (νplane : ∀ n p k, VectorMeasure ((Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) ℂ)
          (E : ∀ n p, K n p → ℝ≥0∞),
          ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 1 ≠ 0 ∧
          (∀ w, IsFiniteMeasure (μplane w).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (μ L w) (μplane w)) atTop (𝓝 0) ∧
            (∫⁻ x, referencePlanar_steinerWeight κk x ∂(μplane w).variation) ≤
              ENNReal.ofReal (Ck * ‖g‖)) ∧
          (∀ L n p k, IsFiniteMeasure (ν L n p k).variation) ∧
          (∀ n p k, IsFiniteMeasure (νplane n p k).variation ∧
            Tendsto (fun L => VectorMeasure.etvDist (ν L n p k) (νplane n p k)) atTop (𝓝 0)) ∧
          (∑' n, ∑' p, ∑ k, E n p k) ≤ ENNReal.ofReal (C * ‖g‖) ∧
          ∀ᶠ L : ℝ in atTop, ∀ (hSide : 1 ≤ t*L),
            let T := t*L
            letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
            nativeReceivingVacuum D g L 0 ≠ 0 ∧
            (∀ w, IsFiniteMeasure (μ L w).variation ∧
              (∫⁻ x, referenceUV_torusSteinerWeight T κk x ∂(μ L w).variation) ≤
                ENNReal.ofReal (Ck * ‖g‖)) ∧
            (∀ n p k, ENNReal.ofReal (a^(f n p k)) *
              (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(ν L n p k).variation) ≤ E n p k) ∧
            ∀ u : Finset (Fin (4*irDim c L)), u.Nonempty →
              (∀ l ∈ u, InPhiBlock l) → Even u.card →
              let read := (basis (irDim c L)).coord u
              (∀ Y, read (nativeReceivingLowModeProjection c L 0 Y) = read Y) →
              (∀ Y, read (nativeReceivingLowModeProjection c L 1 Y) = read Y) →
              let R n := ∑' p, ∑ k, if Even (f n p k) then
                read (nativeCenteredPairedWord c L T A (β n p k) (ν L n p k)) else 0
              let S := ∑ w : ℤˣ, read (nativeCenteredPairedWord c L T A
                (fun i : Fin 2 => (decide (w = 1), i = 0)) (μ L w))
              HasSum (fun n => R n + if n = 0 then S else 0)
                (read (gmt20NativeShellInput Q c L z (V 1 L))) := by
  classical
  have ha₂ : 1 ≤ 2*a := by linarith
  obtain ⟨d,C,κ,hd,hC,hκ,H⟩ := selectedOrdinaryFirstShell_wordEnvelope P (2*a) ha₂
  obtain ⟨dk,Ck,κk,hdk,hCk,hκk,HK⟩ := selectedOrdinaryFirstInput_kineticPlaneBudget P
  obtain ⟨dr,hdr,HR⟩ := selectedOrdinaryFirstInput_test_hasSum P
  obtain ⟨dt,hdt,HT⟩ := selectedOrdinaryInput_translate P
  refine ⟨min (min d dk) (min dr dt),C,Ck,κ,κk,
    lt_min (lt_min hd hdk) (lt_min hdr hdt),hC,hCk,hκ,hκk,?_⟩
  intro i g hg D c t Q A z V I K μ μplane
  simp only [lt_min_iff] at hg
  obtain ⟨_,hKplane,hKfin⟩ := HK i g hg.1.2
  obtain ⟨hz,hDiv,hRead⟩ := HR i g hg.2.1
  obtain ⟨f,β,U,Uplane,E,_,hU,hUPlane,hE,hOrd⟩ := H i g hg.1.1
  let u := (1+z)⁻¹
  let ν L n p k := u ^ (f n p k/2) • U L n p k
  let νplane n p k := u ^ (f n p k/2) • Uplane n p k
  have hFin (L n p k) : IsFiniteMeasure (ν L n p k).variation := by
    have := hU L n p k
    dsimp only [ν]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hPlane n p k : IsFiniteMeasure (νplane n p k).variation := by
    have := (hUPlane n p k).1
    dsimp only [νplane]
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hLim n p k : Tendsto (fun L => VectorMeasure.etvDist (ν L n p k) (νplane n p k)) atTop (𝓝 0) :=
    tendsto_scaledCoefficient_variation _ (fun L => U L n p k) (Uplane n p k) (hUPlane n p k).2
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
  refine ⟨f,β,ν,νplane,E,hz,hDiv,hKplane',hFin,
    fun n p k => ⟨hPlane n p k,hLim n p k⟩,hE,?_⟩
  filter_upwards [hRead,hOrd,eventually_gt_atTop (0 : ℝ)] with L hLRead hLOrd hL
  intro hSide T
  let periodPositive : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
  obtain ⟨hMass,hOrders⟩ := hLOrd hSide
  have hK := hKfin L
  refine ⟨hLRead.1,hK,?_,?_⟩
  · intro n p k
    refine le_trans ?_ (hMass n p k)
    simp only [ν, VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def,
      smul_eq_mul, ← mul_assoc, ← enorm_eq_nnnorm]
    exact mul_le_mul' (degreeWeight_pay_division (zero_lt_one.trans_le ha) hz _) le_rfl
  · intro w hw hPhi hEven read hlow₀ hlow₁ R S
    let X := gmt20NativeShellInput Q c L z (V 1 L)
    have hX (y : ℝ × ℝ) : nativeOrdinaryTranslate c L T y X = X :=
      HT i g hg.2.2 L hL hSide 1 z T y
    let N : Prop := ∀ y, (∏ l ∈ w, nativeCenteredRetainedTranslation c L T y l) = 1
    by_cases hN : N
    · have hr : read 1 = 0 := by
        change (basis _).coord w (1 : Alg (irDim c L)) = 0
        rw [← basis_empty, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
        simp [Ne.symm (Finset.nonempty_iff_ne_empty.mp hw)]
      have htrans (n β y b) :
          nativeCenteredRetainedRead c L T A read n β (fun l => y l + b) =
            nativeCenteredRetainedRead c L T A read n β y :=
        nativeCenteredRetainedRead_coord_translate_of_neutral c L T A w hN n β y b
      let read' := read ∘ₗ rescaleEven u
      have hOne : rescaleEven (m := irDim c L) u 1 = 1 := by
        let p : Fin 0 → Gen (irDim c L) := Fin.elim0
        simpa only [ExteriorAlgebra.ιMulti_zero_apply, Nat.zero_div, pow_zero, one_smul] using
          GMT17Native.rescaleEven_of_degree u _ (ExteriorAlgebra.ιMulti_range ℂ 0 (Set.mem_range_self p))
      have hr' : read' 1 = 0 := by simp only [read', LinearMap.comp_apply, hOne, hr]
      have hmask' (Y : Alg (irDim c L)) : read' (nativeReceivingLowModeProjection c L 0 Y) = read' Y := by
        change read (rescaleEven u (nativeReceivingLowModeProjection c L 0 Y)) = read (rescaleEven u Y)
        rw [← show nativeReceivingLowModeProjection c L 0 (rescaleEven u Y) =
          rescaleEven u (nativeReceivingLowModeProjection c L 0 Y) from torus_rescale _ _ _, hlow₀]
      have htrans' (k γ y w) :
          nativeCenteredRetainedRead c L T A read' k γ (fun l => y l + w) =
            nativeCenteredRetainedRead c L T A read' k γ y := by
        have hShift : nativeCenteredRetainedRead c L T A read k γ (fun l => y l + w) =
            nativeCenteredRetainedRead c L T A read k γ y := htrans k γ y w
        simp only [read', retainedRead_rescaleEven, hShift]
      have hraw (χ : ℤˣ) : IsFiniteMeasure (nativeCenteredC3KineticCoefficient Q t T 1 z A χ).variation := by
        let b := -(1+z)⁻¹
        have hb : b ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hDiv)
        have : IsFiniteMeasure (μ L χ).variation := (hK χ).1
        have he : nativeCenteredC3KineticCoefficient Q t T 1 z A χ = b⁻¹ • μ L χ := by
          dsimp only [μ]
          rw [show -(1+z)⁻¹ = b from rfl, smul_smul, inv_mul_cancel₀ hb, one_smul]
        rw [he, VectorMeasure.variation_smul]
        infer_instance
      have hKin := nativeOrdinaryFirstInput_kinetic_test_eq D g hL read hraw hlow₁
      have hOrdinary (n : ℕ) :
          R n = read' (stepLogCoefficient (nativeReceivingCovariance D g L 0)
            (substitute (gmt20NativeShellInput Q c L (nativeStepRatio D g 0) (V 0 L))) (n+1)) := by
        rw [← (hOrders read' hr' hmask' htrans' n).tsum_eq]
        unfold R
        apply tsum_congr
        intro p
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        let finiteCoeff := hFin L n p k
        have : IsFiniteMeasure (U L n p k).variation := hU L n p k
        let F (y : (Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) :=
          nativeCenteredRetainedRead c L T A read (f n p k) (β n p k) (y ∘ Sum.inl)
        obtain ⟨hF₀,B,hB⟩ := nativeCenteredRetainedRead_measurable_bounded c L T A read (f n p k) (β n p k)
        have hF : Measurable F := hF₀.comp
          (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin (f n p k) ⊕ Fin 0))
        by_cases he : Even (f n p k)
        · rw [ite_eq_left he, nativeCenteredPairedWord_coord_eq_haarNeutral c L T A w he,
            ite_eq_left hN]
          congr 1
          simpa only [read', retainedRead_rescaleEven] using
            (coefficientPair_complex_smul (U L n p k) (u^(f n p k/2)) F hF B
              (fun y => hB (y ∘ Sum.inl)))
        · rw [ite_eq_right he]
          have hne : w.card ≠ f n p k := fun h => he (h ▸ hEven)
          have hzero (y : (Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) : F y = 0 := by
            change ((Module.Basis.ExteriorAlgebra (Pi.basisFun ℂ (Fin (4*irDim c L)))).coord w)
              (ExteriorAlgebra.ιMulti ℂ (f n p k) (fun l =>
                packet7C3RetainedPositionProbe c L T A (β n p k l) (y (.inl l)))) = 0
            exact coord_wedge_eq_zero_of_card_ne _ w (2*irDim c L) (by omega) hne
          change 0 = (T : ℂ)^2 * ∫ᵛ y, nativeCenteredRetainedRead c L T A read'
            (f n p k) (β n p k) (y ∘ Sum.inl) ∂[ContinuousLinearMap.mul ℝ ℂ; U L n p k]
          have hzero' (y : (Fin (f n p k) ⊕ Fin 0) → ℝ × ℝ) :
              nativeCenteredRetainedRead c L T A read' (f n p k) (β n p k) (y ∘ Sum.inl) = 0 := by
            rw [show read' = read ∘ₗ rescaleEven u from rfl, retainedRead_rescaleEven]
            exact mul_eq_zero_of_right _ (hzero y)
          simp only [hzero', VectorMeasure.integral_zero, mul_zero]
      refine (hLRead.2 read hr).congr_fun fun n => ?_
      by_cases hn : n = 0
      · subst n
        simp only [ite_true, sub_eq_add_neg, map_add]
        exact congrArg₂ (· + ·) (hOrdinary 0) hKin.symm
      · simp only [hn, ite_false, sub_zero, add_zero]
        exact hOrdinary n
    · have hx : read X = 0 := by
        by_contra hn
        exact hN (nativeOrdinaryTranslate_neutral_of_coord_ne_zero c L T X hX w hPhi hn)
      change HasSum (fun n => R n + if n = 0 then S else 0) (read X)
      have hR (n : ℕ) : R n = 0 := by
        unfold R
        refine (tsum_congr fun p => Finset.sum_eq_zero fun k _ => ?_).trans tsum_zero
        let finiteCoeff := hFin L n p k
        by_cases h : Even (f n p k)
        · rw [ite_eq_left h, nativeCenteredPairedWord_coord_eq_haarNeutral c L T A w h, ite_eq_right hN]
        · rw [ite_eq_right h]
      have hS : S = 0 := by
        apply Finset.sum_eq_zero
        intro χ _
        let finiteKinetic := (hK χ).1
        change (basis _).coord w (nativeCenteredPairedWord c L T A _ (μ L χ)) = 0
        rw [nativeCenteredPairedWord_coord_eq_haarNeutral c L T A w (by decide : Even 2), ite_eq_right hN]
      simpa only [hx,hR,hS,ite_self,add_zero] using (hasSum_zero : HasSum (fun _ : ℕ => (0 : ℂ)) 0)

end TiltedIsing.Impl.Reference.Packet7R1
