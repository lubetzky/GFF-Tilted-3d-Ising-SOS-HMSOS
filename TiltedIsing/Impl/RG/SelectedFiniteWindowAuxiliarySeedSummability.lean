-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowFieldMajorant
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialLiftMass
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # A common coupling disc for the lifted auxiliary seed series -/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters

private theorem ordinaryPlaneLift_eq_zero_of_not_even {f : ℕ} (hf : ¬ Even f)
    (w : Window) (r : ℕ) (β : Fin f → Bool × Bool) (o : Slots f 0) :
    (lift w r Fin.elim0 β o).plane = 0 := by
  classical
  have hSlots : Fintype.card (ReferenceUVBareSlot r 0) = 4*r := by
    change Fintype.card (Fin (Fintype.card (JetKernelOneStepInputSlots (referenceUV_bareDegree r 0)))) = _
    rw [Fintype.card_fin, Fintype.card_sigma]
    simp [referenceUV_bareDegree, mul_comm]
  have hEmpty : IsEmpty {u // u ∈ referenceUV_bareSelections r 0 f} := ⟨fun ⟨u,hu⟩ => by
    obtain ⟨_,hBalance,hDegree⟩ := Finset.mem_filter.mp hu
    have hCount := Fintype.card_congr (firstTreeBalancedRoleEnum (referenceUV_bareRole u) hBalance)
    simp only [Fintype.card_fin, hSlots, hDegree] at hCount
    apply hf
    refine ⟨2*r-firstTreeRoleCount (referenceUV_bareRole u) .fastBlack, ?_⟩
    omega⟩
  have hZero (η : Fin 0 → Bool) (b : Fin f → Bool × Bool) (a : Slots f 0) :
      ordered w r η b a = 0 := by
    simp [ordered]
  simp only [lift, referenceUV_symmetrizeCoefficient, hZero, map_zero, treeLift,
    VectorMeasure.withDensity_zero_vectorMeasure, VectorMeasure.map_zero, Finset.sum_const_zero, smul_zero]

/-- The compact lifted-word estimate gives a geometric variation price
at every positive even degree, on one common physical cutoff tail. -/
theorem selectedFiniteWindowAuxiliarySeed_variationPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∃ R > (0 : ℝ), |g| / R < 1 ∧ ∃ M : ℕ → ℝ≥0,
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∀ (k r : ℕ), 0 < k → 0 < r →
          ∀ (β : Fin (2*k) → Bool × Bool) (o : Slots (2*k) 0),
            (lift w r Fin.elim0 β o).plane.variation univ ≤ ENNReal.ofReal ((M k : ℝ) / R^r) := by
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => (div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg P.hb.le s.property.le)))).trans_le hx.1
  obtain ⟨κ,hκ,H⟩ := finiteWindow_ordinaryLiftSteinerMass_withSpatialReserve_on_compact K hK hpos
  obtain ⟨γ,hγ,C,hC,H⟩ := H 1 one_pos
  have hs₂ : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨γ*s.val^2,mul_pos hγ hs₂,?_⟩
  intro i g hg
  let D := packet7C3SelectedChart P i
  let a := packet7InitialRadius D/2
  let Δ := (packet7C3Parameters D).sqrtDisc
  let R := γ*Δ^2
  have ha := packet7InitialRadius_half_pos D
  have hΔ := (packet7C3Parameters D).sqrtDisc_pos
  have hR : 0 < R := mul_pos hγ (sq_pos_of_pos hΔ)
  have hWidth : a ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hScaled : |g| / R < 1 := by
    have hNorm : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤ ‖(g : ℂ)‖ / s.val^2 :=
      norm_selected_div_discriminant_le P i (g : ℂ)
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_of_nonneg (packet7C3Parameters D).discriminant_pos'.le,
      ← (packet7C3Parameters D).sqrtDisc_sq] at hNorm
    have hlt := hNorm.trans_lt ((div_lt_iff₀ hs₂).mpr hg)
    apply (div_lt_iff₀ hR).mpr
    simpa only [R, one_mul, mul_comm γ] using (div_lt_iff₀ (sq_pos_of_pos hΔ)).mp hlt
  let M (k : ℕ) : ℝ≥0 := ⟨C*a^2/(a/Δ)^k, by positivity⟩
  refine ⟨R,hR,hScaled,M,?_⟩
  filter_upwards [H D hWidth] with L hL
  intro hpos
  filter_upwards [hL hpos] with N hLift
  intro w k r hk hr β o
  let E := (Homeomorph.smulOfNeZero a ha.ne' : Homeomorph (Pos (2*k) 0) _).toMeasurableEquiv
  let μ := (lift w r Fin.elim0 β o).plane
  letI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  letI : Nonempty (Slots (2*k) 0) := ⟨o⟩
  have hBound := hLift r k hr hk β o 1
  simp only [one_pow,one_mul] at hBound
  have hWeight : ENNReal.ofReal ((a/Δ)^k * R^r) * μ.variation univ ≤
      ENNReal.ofReal (C*a^2) := by
    rw [ENNReal.ofReal_mul hC.le]
    refine (mul_le_mul' le_rfl ?_).trans hBound
    change μ.variation univ ≤ ∫⁻ x, referenceUV_torusSteinerWeight 1 κ x ∂(μ.map E).variation
    have hMap : (μ.map E).variation univ = μ.variation univ := by
      rw [E.measurableEmbedding.variation_map, Measure.map_apply E.measurable MeasurableSet.univ,
        Set.preimage_univ]
    calc
      _ = (μ.map E).variation univ := hMap.symm
      _ = ∫⁻ _, 1 ∂(μ.map E).variation := lintegral_one.symm
      _ ≤ _ := lintegral_mono (referenceUV_torusSteinerWeight_one_le 1 κ hκ.le)
  have hPrice : 0 < (a/Δ)^k * R^r :=
    mul_pos (pow_pos (div_pos ha hΔ) _) (pow_pos hR _)
  rw [show (M k : ℝ) / R^r = C*a^2/((a/Δ)^k * R^r) by
    change (C*a^2/(a/Δ)^k) / R^r = _
    rw [div_mul_eq_div_div], ENNReal.ofReal_div_of_pos hPrice]
  apply (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr hPrice).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mpr
  exact (mul_comm _ _).le.trans hWeight

/-- The compact lifted-word bound gives one seed-series radius for all
selected charts, evaluation periods and tested Grassmann monomials. -/
theorem selectedFiniteWindowAuxiliarySeed_summable
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∀ B : ℝ, ∀ S : Finset (Fin (4*irDim (packet7InitialRadius w.D) B)),
          Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r S) := by
  obtain ⟨d,hd,H⟩ := selectedFiniteWindowAuxiliarySeed_variationPrice P
  refine ⟨d,hd,?_⟩
  intro i g hg
  obtain ⟨R,hR,hScaled,M,H⟩ := H i g hg
  filter_upwards [H] with L hL
  intro hpos
  filter_upwards [hL hpos] with N hLift
  intro w B S
  by_cases hempty : S.card = 0
  · have hZero (r : ℕ) : seedCoeff w B r S = 0 := by simp [seedCoeff, hempty]
    simp only [hZero, mul_zero, summable_zero]
  by_cases hEven : Even S.card
  · obtain ⟨k,hk⟩ := hEven
    have hf : S.card = 2*k := by omega
    have hkpos : 0 < k := by omega
    obtain ⟨F,hF⟩ := nativeWindowSeedCoeff_norm_le_of_lift_variation w B S
    let A : ℝ := M k
    have hPoint (r : ℕ) (hr : 0 < r) :
        ‖seedCoeff w B r S‖ ≤ (F : ℝ) * (A / R^r) := by
      let m : ℝ≥0 := ⟨A / R^r, div_nonneg (M k).coe_nonneg (pow_nonneg hR.le _)⟩
      refine hF r m ?_
      intro β o
      generalize hn : S.card = f at β o hf
      clear hn
      subst f
      rw [show (m : ℝ≥0∞) = ENNReal.ofReal (A/R^r) by
        change (m : ℝ≥0∞) = ENNReal.ofReal (m : ℝ)
        exact ENNReal.ofReal_coe_nnreal.symm]
      exact hLift k r hkpos hr β o
    have hGeom := summable_geometric_of_lt_one (div_nonneg (abs_nonneg g) hR.le) hScaled
    refine Summable.of_norm_bounded_eventually_nat (hGeom.mul_left ((F : ℝ)*A)) ?_
    filter_upwards [eventually_gt_atTop 0] with r hr
    calc
      ‖(g : ℂ)^r * seedCoeff w B r S‖ ≤ |g|^r * ((F : ℝ) * (A / R^r)) := by
        rw [norm_mul, norm_pow, Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hPoint r hr) (pow_nonneg (abs_nonneg g) _)
      _ = ((F : ℝ)*A) * (|g|/R)^r := by rw [div_pow]; ring
  · have hZero (r : ℕ) : seedCoeff w B r S = 0 := by
      simp only [seedCoeff, dite_eq_left (Nat.pos_of_ne_zero hempty),
        ordinaryPlaneLift_eq_zero_of_not_even hEven, VectorMeasure.integral_zero_vectorMeasure,
        integral_zero, Finset.sum_const_zero]
    simp only [hZero, mul_zero, summable_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
