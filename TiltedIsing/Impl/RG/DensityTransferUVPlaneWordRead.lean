-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedUVTransferMass
public import TiltedIsing.Impl.RG.DensityTransferUnit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVWords
public import TiltedIsing.Impl.RG.FiniteWindowLift
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import TiltedIsing.Impl.RG.DensityTransferFreeSeed
import TiltedIsing.Impl.Reference.C3QuarticUniformUVGuard
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.NativeUVMarkedPlane
import TiltedIsing.Impl.Reference.NativeUVMarkedPeriodMass
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartMeasures
import all TiltedIsing.Impl.Reference.NativeUVInputC3DisplacementLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.NativeUVWordReconstruction
import all TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import Mathlib.Tactic

/-! # Moving UV transfer reads on aligned plane words -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The positive-order one-source words on the selected chart have one
weighted plane comparison and give the signed cutoff read at every
transfer, including transfers that vary with the period. -/
theorem selectedNativeUVTransfer_positiveOrders_planeWordRead
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κT κ d C : ℝ, 0 < κT ∧ 0 < κ ∧ 0 < d ∧ 0 < C ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ),
      g ∈ ball (0 : ℂ) d → ∀ w : ℤˣ,
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let T (L : ℝ) := c/2*L
      let cal := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
      ∃ (μ : ℝ → ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ)
        (ν : ∀ l : NativeUVMarkedIndex, VectorMeasure ((Fin l.1.val ⊕ Fin 1) → ℝ × ℝ) ℂ),
        (∑' l, ENNReal.ofReal (ρ ^ l.1.val) *
          (∫⁻ x, referencePlanar_steinerWeight (2*κ) x ∂(ν l).variation)) ≤ ENNReal.ofReal (C*‖g‖) ∧
        Tendsto (fun L => nativeJetFamilyMassAt (fun l : NativeUVMarkedIndex => l.1.val) (T L)
          κ ρ 1 1 (fun _ _ => []) (fun l => μ L l - ν l)) atTop (𝓝 0) ∧
        ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) [Fact (0 < T L)] [Fact (0 < (1 : ℝ)*T L)],
          nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) (T L)
            κT ρ 1 1 (fun _ _ => []) (μ L) ≤ ENNReal.ofReal (C*‖g‖) ∧
          ∀ (n : ℤ × ℤ) (u : Finset (Fin (4*irDim c L))) (_hu : 2 ≤ u.card ∧ Even u.card),
            let window : Window := ⟨D, L, hL, 0⟩
            let read (l : NativeUVMarkedIndex) := (basis _).coord u
              (finiteWindowTransferWord window l.2.2 (fun _ => []) (fun _ => n) (μ L l))
            HasSum read (∑' l, read l) ∧
            Tendsto (fun N : ℤ => (basis _).coord u
              (nativeUVCalibratedTransferInsertion D g w L N n -
                cal • nativeSourceUnitAtTransfer D 0 w L 0 n)) atTop (𝓝 (∑' l, read l)) := by
  classical
  let x := s.val / (4*(1+b*s.val))
  have hx : 0 < x := by unfold x; positivity [s.property, P.hb]
  let K := Icc x (1/2)
  have hK : K ⊆ Ioi 0 := fun _ h => hx.trans_le h.1
  obtain ⟨κ₀, d₀, C₀, hκ₀, hd₀, hC₀, hPlane⟩ :=
    nativeUV_markedPlaneComparison_on_compact K isCompact_Icc hK ρ hρ
  obtain ⟨κT, dT, CT, hκT, hdT, hCT, hRaw⟩ :=
    selectedNativeUVInteraction_signedWords_with_pinnedLimits_eventually P ρ (zero_lt_one.trans_le hρ)
  obtain ⟨dc, hdc, hCal⟩ := selectedNativeUVRestart_initialColumn_guards P
  obtain ⟨γ, hγ, hOrders⟩ :=
    nativeUVCalibratedTransferInsertion_coord_tendsto_of_pinnedLimits K isCompact_Icc hK
  obtain ⟨dv, hdv, hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_compact_disc K isCompact_Icc hK
    (s.val^2) (sq_pos_of_pos s.property)
  let C := max CT (C₀ * (s.val^2)⁻¹ * (x*s.val)⁻¹)
  let d := min (min dc (dv/2)) (min dT (s.val^2 * min d₀ γ))
  have hC : 0 < C := hCT.trans_le (le_max_left _ _)
  refine ⟨κT, κ₀/2, d, 2*C, hκT, half_pos hκ₀,
    lt_min (lt_min hdc (half_pos hdv)) (lt_min hdT (by positivity [s.property, lt_min hd₀ hγ])),
    by positivity, ?_⟩
  intro i g hg w D c T cal
  let t := c/2
  let Q := packet7C3Parameters D
  let z := g / (Q.discriminant : ℂ)
  let q := ((t*Q.sqrtDisc : ℝ) : ℂ)⁻¹
  obtain ⟨ht, k, hk, top, hTop⟩ := packet7C3_selectedTopCarrier D
  have hw : t ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hz : ‖z‖ < min d₀ γ :=
    (norm_selected_div_discriminant_le P i g).trans_lt
      ((div_lt_iff₀ (sq_pos_of_pos s.property)).mpr
        (((mem_ball_zero_iff.mp hg).trans_le
          ((min_le_right ..).trans (min_le_right ..))).trans_eq (mul_comm _ _)))
  let χ : Fin 1 → Bool := fun _ => decide (w = 1)
  obtain ⟨F, hCut, hVol⟩ := hPlane ⟨t, hw⟩ top
  obtain ⟨V, hMassV, hCmp⟩ := hVol χ z q (hz.le.trans (min_le_left ..)) t ht
  let U (L : ℝ) := nativeUVMarkedMeasure z q
    (fun f hf β r => F ⟨max 1 (t*L), le_max_left _ _⟩ f hf χ β r)
  obtain ⟨_, _, hcal⟩ := hCal i w g (ball_subset_ball ((min_le_left ..).trans (min_le_left ..)) hg)
  have hcn : ‖cal‖ₑ ≤ 2 := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hcal
  have hScale (m : ℝ≥0∞) (hm : m ≤ ENNReal.ofReal (C*‖g‖)) :
      ‖cal‖ₑ * m ≤ ENNReal.ofReal ((2*C)*‖g‖) := by
    refine (mul_le_mul' hcn hm).trans_eq ?_
    rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  refine ⟨fun L l => cal • U L l, fun l => cal • V l, ?_, ?_, ?_⟩
  · simp only [show 2*(κ₀/2) = κ₀ by ring, VectorMeasure.variation_smul,
      lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul, ← enorm_eq_nnnorm]
    simp_rw [mul_left_comm (ENNReal.ofReal (ρ^_)) ‖cal‖ₑ]
    rw [ENNReal.tsum_mul_left]
    apply hScale _ (hMassV.trans (ENNReal.ofReal_le_ofReal ?_))
    have hq : ‖q‖ ≤ (x*s.val)⁻¹ := by
      dsimp [q]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos ht Q.sqrtDisc_pos).le]
      exact (inv_le_inv₀ (mul_pos ht Q.sqrtDisc_pos) (mul_pos hx s.property)).mpr
        (mul_le_mul hw.1 (packet7C3SelectedChart_sqrtDisc_ge P i) s.property.le ht.le)
    calc
      C₀*‖z‖*‖q‖ ≤ C₀*(‖g‖/s.val^2)*(x*s.val)⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left (norm_selected_div_discriminant_le P i g) hC₀.le)
          hq (norm_nonneg _) (by positivity [s.property])
      _ = (C₀*(s.val^2)⁻¹*(x*s.val)⁻¹)*‖g‖ := by ring
      _ ≤ C*‖g‖ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  · have h := ENNReal.Tendsto.const_mul hCmp (a := ‖cal‖ₑ) (Or.inr enorm_ne_top)
    rw [mul_zero] at h
    apply h.congr
    intro L
    change ‖cal‖ₑ * nativeJetFamilyMassAt _ (T L) (κ₀/2) ρ 1 1 _ _ = _
    by_cases hL : 0 < T L
    · simp only [nativeJetFamilyMassAt, one_mul, dite_eq_left hL, ← smul_sub,
        nativeJetFamilyMass, nativeJetMass_smul_eq, ENNReal.tsum_mul_left, U]
    · simp only [nativeJetFamilyMassAt, one_mul, dite_eq_right hL, mul_zero]
  · have hΔ : s.val^2 ≤ Q.discriminant := Q.sqrtDisc_sq ▸
      pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2
    obtain ⟨L₀, N₀, hV⟩ := hVac D hw hΔ
    filter_upwards [hRaw i g (ball_subset_ball ((min_le_right ..).trans (min_le_left ..)) hg) w,
      (tendsto_id.const_mul_atTop ht).eventually_ge_atTop 1,
      eventually_ge_atTop L₀] with L hRawL hSide hL₀
    intro hL _ _
    change 1 ≤ t*L at hSide
    obtain ⟨_, M, _, hMass, _, _, B, hM, hB⟩ := hRawL
    let U₀ f hf β r := F ⟨t*L, hSide⟩ f hf χ β r
    have hEq f hf β r : B f hf β r = U₀ f hf β r :=
      eq_of_etvDist_cutoffLimits _ _ _ (hB f hf β r top) (hCut ⟨t*L,hSide⟩ f hf χ β r)
    have hUL : U L = M := by
      rw [hM]
      funext l
      simp only [U, U₀, nativeUVMarkedMeasure, max_eq_right hSide, hEq, z, q, t, Q, c, D]
    let words (l : NativeUVMarkedIndex) := cal • U L l
    have hWords : nativeJetFamilyMass (fun l : NativeUVMarkedIndex => l.1.val) (T L)
        κT ρ 1 1 (fun _ _ => []) words ≤ ENNReal.ofReal ((2*C)*‖g‖) := by
      simp only [nativeJetFamilyMass, words, nativeJetMass_smul_eq, ENNReal.tsum_mul_left, hUL]
      exact hScale _ (hMass.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left ..) (norm_nonneg _))))
    refine ⟨hWords, ?_⟩
    intro n u hu window read
    let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
    let A (p : ℤ × ℤ) : ℂ := if p = n then 1 else 0
    let f : {f : ℕ // 2 ≤ f ∧ Even f} := ⟨u.card, hu⟩
    let hFinite (l : NativeUVMarkedIndex) : IsFiniteMeasure (words l).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κT ρ 1 1 hκT.le
        (zero_lt_one.trans_le hρ) zero_lt_one (zero_lt_two.trans_le l.1.property.1) (fun _ => [])
        (words l) ((ENNReal.le_tsum l).trans_lt (hWords.trans_lt ENNReal.ofReal_lt_top))
    obtain ⟨E, hE, hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass window
      (fun l : NativeUVMarkedIndex => l.1.val) κT ρ 1 1 hκT.le (zero_lt_one.trans_le hρ) zero_lt_one
      u (Finset.card_pos.mp (zero_lt_two.trans_le hu.1))
      (fun l => l.2.2) (fun _ _ => []) (fun _ _ => Nat.zero_le _) words
      (hWords.trans_lt ENNReal.ofReal_lt_top)
    have hAbs : Summable (fun l => ‖read l‖) :=
      tsum_enorm_ne_top_iff_summable_norm.mp
        ((ENNReal.tsum_le_tsum (hBound (fun _ => n))).trans_lt hE).ne
    have hTsum : (∑' l, read l) = ∑' r : ℕ, ∑ β : Fin u.card → Bool × Bool, read ⟨f,r,β⟩ := by
      rw [hAbs.of_norm.tsum_sigma, tsum_eq_single f]
      · rw [Summable.tsum_prod', tsum_congr]
        · intro r
          rw [tsum_fintype]
        · exact hAbs.of_norm.comp_injective (fun _ _ heq => (Sigma.mk.inj heq).2.eq)
        · intro _
          exact Summable.of_finite
      · intro f' hf'
        have hz (l : ℕ × (Fin f'.val → Bool × Bool)) : read ⟨f',l⟩ = 0 :=
          finiteWindowTransferWord_coord_eq_zero_of_card_ne window l.2 (fun _ => []) (fun _ => n)
            (words ⟨f',l⟩) u (fun h => hf' (Subtype.ext h.symm))
        simp only [hz, tsum_zero]
    refine ⟨hAbs.of_norm.hasSum, ?_⟩
    rw [hTsum]
    have hPin (β : Fin u.card → Bool × Bool) (r : ℕ) := hCut ⟨t*L,hSide⟩ u.card hu χ β r
    have hFin (β : Fin u.card → Bool × Bool) (r : ℕ) :
        IsFiniteMeasure (U₀ u.card hu β r).variation := by
      obtain ⟨M, hM⟩ := ((hPin β r).eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
      obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds t 0 ht le_rfl
      let cut := nativeUVC3TopCoefficient (t*L) t (mul_pos ht hL) ht top 0 M r χ β (.inr 0)
      have : IsFiniteMeasure cut.variation :=
        topCoefficient_finiteVariation (t*L) (mul_pos ht hL) t ht
          (hPot (t*L) (mul_pos ht hL) hSide).continuous top 0 M χ β (.inr 0)
      exact finiteVariation_of_etvDist_lt_top _ cut hM
    have hVacL : ∀ᶠ N : ℤ in atTop, ∀ a ∈ closedBall (0 : ℂ) (3/2 : ℝ),
        scalarPart (gmt20NativeUVWeight Q packet7C3UVProfile c packet7Gaussian (a*g) L N) ≠ 0 := by
      filter_upwards [eventually_ge_atTop N₀] with N hN a ha
      apply hV L hL₀ N hN
      rw [mem_ball_zero_iff, norm_mul]
      have hg' := (mem_ball_zero_iff.mp hg).trans_le
        ((min_le_left ..).trans (min_le_right dc (dv/2)))
      exact ((mul_le_mul_of_nonneg_right (mem_closedBall_zero_iff.mp ha) (norm_nonneg g)).trans_lt
        (mul_lt_mul_of_pos_left hg' (by norm_num))).trans_le (by linarith)
    obtain ⟨hSum, hLimit⟩ := hOrders D hw L hL ht hSide k hk top (hTop L hL)
      g (hz.trans_le (min_le_right ..)) hVacL w n u hu.1
      (fun β r => U₀ u.card hu β r) hFin hPin
    let test (β : Fin u.card → Bool × Bool) :=
      packet7C3WardRetainedTest c L (T L) a u β
        (fun _ : Fin 1 => packet7C3WardSpatialProfile (T L) {n} A)
    let F (r : ℕ) := cal * ((z^r *
      ((t : ℂ) * (L : ℂ)^2 / ((Q.sqrtDisc : ℂ) * (T L : ℂ)^2))) *
      ∑ β, ∫ᵛ y, test β y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_restoreCoefficient (T L) (U₀ u.card hu β r)])
    have hSummable : Summable F := hSum
    have hRemainder := (hasSum_nat_add_iff' 1).mpr hSummable.hasSum
    simp only [Finset.range_one, Finset.sum_singleton] at hRemainder
    have hZero : F 0 = cal * (basis _).coord u (nativeSourceUnitAtTransfer D 0 w L 0 n) := by
      have hOrder := nativeUVRawOrder_tendsto_of_pinnedLimits D g L hL k ht hk hSide top (hTop L hL)
        w {n} A (fun m hm => ite_eq_right (by simpa using hm)) 0 u
        (fun β => U₀ u.card hu β 0) (fun β => hFin β 0) (fun β => hPin β 0)
      have hN : ∀ᶠ M : ℕ in atTop, c ≤ (2 : ℝ)^((M : ℤ)+k+1) := by
        obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt c (by norm_num : (1 : ℝ) < 2)
        filter_upwards [eventually_ge_atTop (((m : ℤ)-k-1).toNat)] with M hM
        rw [← zpow_natCast] at hm
        exact hm.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
      have hConst := tendsto_const_nhds.congr' (hN.mono fun M hM =>
        (nativeUVRawOrder_zero_eq_transfer_unit D g w hL hM n u
          (Finset.card_pos.mp (by omega))).symm)
      exact tendsto_nhds_unique (hOrder.const_mul cal) (hConst.const_mul cal)
    have h := hLimit.sub (tendsto_const_nhds (x := F 0) (f := atTop (α := ℤ)))
    rw [← hRemainder.tsum_eq] at h
    have hRead (r : ℕ) : F (r+1) =
        ∑ β, ∫ᵛ y, test β y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_restoreCoefficient (T L) (cal • U L ⟨⟨u.card, hu⟩, r, β⟩)] := by
      unfold F
      rw [nativeUVInteraction_pinnedFactor_eq t L Q.sqrtDisc ht hL Q.sqrtDisc_pos,
        ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      let V₀ := U₀ u.card hu β (r+1)
      have : IsFiniteMeasure V₀.variation := hFin β (r+1)
      have : IsFiniteMeasure (referenceUV_restoreCoefficient (T L) V₀).variation :=
        isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le (T L) V₀)
      obtain ⟨hm, K₀, hK₀⟩ := packet7C3WardRetainedTest_measurable_bounded c L (T L) a u β
        (fun _ : Fin 1 => packet7C3WardSpatialProfile (T L) {n} A)
        (fun _ => packet7C3WardSpatialProfile_continuous (T L) {n} A)
      have hμ : cal • U L ⟨⟨u.card, hu⟩, r, β⟩ = (cal * (z^(r+1)*q)) • V₀ := by
        simp only [U, V₀, U₀, nativeUVMarkedMeasure, max_eq_right hSide, smul_smul]
      rw [hμ, referenceUV_restoreCoefficient_smul, pair_smul_coefficient _ _ hm K₀ hK₀]
    have hWord (r : ℕ) (β : Fin u.card → Bool × Bool) :
        (∫ᵛ y, test β y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_restoreCoefficient (T L) (words ⟨f,r,β⟩)]) = read ⟨f,r,β⟩ := by
      have hProfile : packet7C3WardSpatialProfile (T L) {n} A =
          packet7C3WardSpatialProfile (T L) {n} (fun _ => 1) := by
        funext x
        simp [packet7C3WardSpatialProfile, A]
      simpa only [test, hProfile, Finset.prod_const_one, one_mul, read] using
        finiteWindowTransferUV_singletonPair_eq_word window u β (fun _ : Fin 1 => n)
          (fun _ => 1) (words ⟨f,r,β⟩)
    have hOrder (r : ℕ) : F (r+1) = ∑ β, read ⟨f,r,β⟩ := by
      rw [hRead]
      exact Finset.sum_congr rfl fun β _ => hWord r β
    have hSumEq : (∑' r : ℕ, F (r+1)) = ∑' r : ℕ, ∑ β, read ⟨f,r,β⟩ :=
      tsum_congr hOrder
    rw [hSumEq] at h
    simpa only [hZero, map_sub, map_smul, smul_eq_mul] using h

end TiltedIsing.Impl.Reference.Packet7R1
