-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrence
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticGeometric
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryRatioCompact
import all TiltedIsing.Impl.Reference.SelectedUVStart
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum

/-! # Small absolute kinetic order price on the compensated seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The compensated seed has a kinetic order price below the recurrence cap
on a common disc. Both the bare words and the two kinetic compensation
words enter the geometric majorant. -/
theorem selectedFiniteWindow_seedKineticOrders_smallPrice
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨D,L,hL,M⟩
        ∃ E : ℕ → ℝ≥0∞,
          (∑' r, E r) ≤ ENNReal.ofReal ((packet7C3Parameters D).sqrtDisc / 201) ∧
          ∀ᶠ S : ℝ in atTop, ∀ r, ‖levelOrder w g 0 S r‖ₑ ≤ E r := by
  classical
  rcases isEmpty_or_nonempty (W.weights × DressedSourceParameter s.val b) with hI | hI
  · exact ⟨1, one_pos, fun i => (hI.false i).elim⟩
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hpos : K ⊆ Ioi 0 := fun _ hx => lt_of_lt_of_le
    (div_pos s.property (mul_pos (by norm_num)
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))) hx.1
  obtain ⟨A,B,hA,hB,hTuple⟩ := selectedAuxiliaryBareKineticTuple_enorm_le_atRatio P
  obtain ⟨δ,C,hδ,hC,hBare⟩ := finiteWindow_auxiliaryPositiveWord_smallEnvelope_on_compact K
    isCompact_Icc hpos A (zero_lt_one.trans_le hA)
  obtain ⟨γ,hγ,hRatio⟩ := finiteWindow_zAt_zero_iteratedRatio_on_compact K isCompact_Icc hpos
  obtain ⟨d₀,C₀,hd₀,hC₀,hNative⟩ := selectedNativeUV_kinetic_le P
  obtain ⟨Ck,hCk,hComp⟩ := nativeCenteredC3KineticCoefficient_auxiliaryPolynomialMass
    (packet7C3Parameters (packet7C3SelectedChart P hI.some))
  let budget : ℝ := min (1/(2*B)) (1/402)
  have hBudget : 0 < budget := lt_min (by positivity) (by norm_num)
  let η := min (1/8) (budget/(8*A^2*Ck))
  have hη : 0 < η := lt_min (by norm_num) (by positivity [zero_lt_one.trans_le hA])
  have hηsmall : 4*A^2*Ck*η ≤ budget/2 := by
    have h := (le_div_iff₀ (by positivity [zero_lt_one.trans_le hA] : 0 < 8*A^2*Ck)).mp
      (min_le_right (1/8 : ℝ) (budget/(8*A^2*Ck)))
    linarith only [h]
  let τ := min δ (min γ (budget/(2*C)))
  have hτ : 0 < τ := lt_min hδ (lt_min hγ (by positivity))
  have hs : 0 < s.val^2 := pow_pos s.property _
  let d := min (s.val^2*τ) (min d₀ (η/(2*C₀)))
  refine ⟨d, lt_min (mul_pos hs hτ) (lt_min hd₀ (by positivity)), ?_⟩
  intro i g hg D
  let c := packet7InitialRadius D
  have hW : c/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  let y := ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖
  have hy : y < τ := by
    refine (show y ≤ |g| / s.val^2 by
      simpa only [Complex.norm_real,Real.norm_eq_abs] using
        norm_selected_div_discriminant_le P i (g : ℂ)).trans_lt ?_
    exact (div_lt_iff₀ hs).mpr (by
      simpa only [mul_comm τ] using hg.trans_le (min_le_left _ _))
  have hBareSmall : C*y ≤ budget/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*C)).mp
      (hy.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith only [h]
  obtain ⟨E₀,hTotal,hBarePrice⟩ := hBare D hW g (hy.trans_le (min_le_left _ _))
  have hNativeSmall : ‖nativeStepRatio D (g : ℂ) 0‖ ≤ η/2 := by
    have hd' : ‖(g : ℂ)‖ < d₀ := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hg.trans_le
        ((min_le_right _ _).trans (min_le_left _ _))
    have h := (hNative i (g : ℂ) hd').1
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    refine h.trans ((mul_le_mul_of_nonneg_left (hg.le.trans
      ((min_le_right _ _).trans (min_le_right _ _))) hC₀.le).trans_eq ?_)
    field_simp
  let m : AuxiliaryCompensatedWord → ℝ≥0∞
    | .inl q => E₀ q.1 q.2.1
    | .inr _ => ENNReal.ofReal (2*A^2*Ck*η)
  have hm : (∑' q, m q) ≤ ENNReal.ofReal (C*y+4*A^2*Ck*η) := by
    rw [Summable.tsum_sum ENNReal.summable ENNReal.summable,
      ENNReal.ofReal_add (by unfold y; positivity) (by positivity)]
    apply add_le_add
    · refine le_trans ?_ hTotal
      rw [ENNReal.tsum_sigma']
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [ENNReal.tsum_prod']
      simp only [m,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
        Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      norm_num only [Nat.reduceMul,Nat.cast_ofNat]
      rw [pow_mul,show (4 : ℝ≥0∞)^2 = 16 by norm_num,ENNReal.tsum_mul_left]
    · simp only [m,tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_units_int,two_nsmul]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have hmBudget := hm.trans (ENNReal.ofReal_le_ofReal (show C*y+4*A^2*Ck*η ≤ budget by linarith))
  have hmFin := (hmBudget.trans_lt ENNReal.ofReal_lt_top).ne
  have hmSmall : ENNReal.ofReal B * (∑' q, m q) ≤ 2⁻¹ := by
    refine (mul_le_mul' le_rfl hmBudget).trans ?_
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ) < 2)]
    apply ENNReal.ofReal_le_ofReal
    have h := (le_div_iff₀ (by positivity : 0 < 2*B)).mp
      (min_le_left (1/(2*B)) (1/402 : ℝ))
    linarith only [h]
  let Δ := (packet7C3Parameters D).sqrtDisc
  have hΔ : 0 < Δ := (packet7C3Parameters D).sqrtDisc_pos
  let price (r : ℕ) (p : Fin (r+1) → AuxiliaryCompensatedWord) :=
    ENNReal.ofReal Δ * (ENNReal.ofReal B)^r * ∏ k, m (p k)
  let E (r : ℕ) := ∑' p, price r p
  have hGeom := (auxiliaryCompensatedTuples_geometricEnvelope m
    (ENNReal.ofReal Δ) (ENNReal.ofReal B) ENNReal.ofReal_ne_top hmFin hmSmall).1
  have hE : (∑' r, E r) ≤ ENNReal.ofReal (Δ/201) := by
    refine (ENNReal.tsum_le_tsum hGeom).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
    refine (mul_le_mul' (mul_le_mul' le_rfl hmBudget) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul hΔ.le, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (mul_nonneg hΔ.le hBudget.le)]
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left (min_le_right (1/(2*B)) (1/402 : ℝ)) hΔ.le
    linarith only [h]
  filter_upwards [hBarePrice, hRatio D hW g
    (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (η/2) (half_pos hη),
    eventually_ge_atTop (1 : ℝ)] with L hPriceL hRatioL hLarge
  intro hL
  filter_upwards [hPriceL hL,hRatioL hL] with M hPriceM hRatioM
  let w : Window := ⟨D,L,hL,M⟩
  let z := zAt w g 0
  have hz : ‖z‖ ≤ η := by
    have h := norm_add_le (z-nativeStepRatio D (g : ℂ) 0) (nativeStepRatio D (g : ℂ) 0)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add hRatioM.le hNativeSmall).trans_eq (by ring))
  have hzHalf : ‖z‖ ≤ 1/2 := hz.trans ((min_le_left _ _).trans (by norm_num))
  have hzInv : ‖(1+z)⁻¹‖ ≤ 2 := (norm_inv_one_add_le z hzHalf).trans (by linarith)
  refine ⟨E, hE, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*Real.pi/c)]
    with S hS hSize r
  let V : {V : ℝ // 0 < V} := ⟨S, zero_lt_one.trans_le hS⟩
  let T := c/2*S
  let U := auxiliaryCompensatedMeasure w g T z
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) V.property⟩
  have hWord (q : AuxiliaryCompensatedWord) :
      ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) *
        (∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂(U q).variation) ≤ m q := by
    cases q with
    | inl q => exact hPriceM T z hzInv q
    | inr v =>
      change ENNReal.ofReal (A^2) *
        (∫⁻ y : Pos 2 0, referenceUV_torusSteinerWeight T 0 y ∂(U (.inr v)).variation) ≤ _
      have h := hComp (packet7C3Parameters D) rfl (c/2) T
        (packet7InitialRadius_half_pos D) z v
      refine (mul_le_mul' le_rfl h).trans ?_
      rw [← ofReal_norm,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ A^2 * (2 * (Ck*η)) := mul_le_mul_of_nonneg_left
          (mul_le_mul hzInv (mul_le_mul_of_nonneg_left hz hCk.le)
            (by positivity) (by positivity)) (sq_nonneg _)
        _ = 2*A^2*Ck*η := by ring
  have hMass (q : AuxiliaryCompensatedWord) :
      (∫⁻ y, referenceUV_torusSteinerWeight T 0 y ∂(U q).variation) ≤ m q := by
    have h : 1 ≤ ENNReal.ofReal (A^(auxiliaryCompensatedDegree q)) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hA)
    exact (le_mul_of_one_le_left' h).trans (hWord q)
  have hUniv (q : AuxiliaryCompensatedWord) : (U q).variation univ ≤ m q := by
    let : Nonempty (Slots (auxiliaryCompensatedDegree q) 0) := by
      cases q <;> exact ⟨.inl ⟨0,by simp [auxiliaryCompensatedDegree]⟩⟩
    rw [← lintegral_one]
    exact (lintegral_mono fun y => referenceUV_torusSteinerWeight_one_le T 0 le_rfl y).trans (hMass q)
  have hTotalMass := (ENNReal.tsum_le_tsum hUniv).trans_lt hmFin.lt_top
  have hSum := finiteWindowFirstKineticOrder_hasSum_compensatedWords w hLarge g V r hTotalMass
  change ‖finiteWindowFirstKineticOrder w g S r‖ₑ ≤ E r
  rw [← hSum.tsum_eq]
  refine enorm_tsum_le_tsum_enorm.trans (ENNReal.tsum_le_tsum fun p => ?_)
  letI : ∀ k, IsFiniteMeasure (U (p k)).variation := fun k => ⟨(hUniv (p k)).trans_lt
    ((ENNReal.le_tsum (f := m) (p k)).trans_lt hmFin.lt_top)⟩
  have hFin k := (hMass (p k)).trans_lt ((ENNReal.le_tsum (f := m) (p k)).trans_lt hmFin.lt_top)
  unfold price
  rw [← ENNReal.ofReal_pow hB.le]
  exact (hTuple i z S V.property hzHalf hS hSize (fun k => auxiliaryCompensatedDegree_even (p k))
    (fun k => auxiliaryCompensatedColors (p k)) (fun k => U (p k)) hFin).trans
      (mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hWord (p k)))

/-- The seed step uses the small absolute order price together with the
already identified signed order and vacuum limits. -/
theorem selected_p267SeedStep_on_disc
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop, P267Step ⟨D,L,hL,M⟩ g 0 := by
  obtain ⟨d₁,hd₁,hPrice⟩ := selectedFiniteWindow_seedKineticOrders_smallPrice P
  obtain ⟨d₂,hd₂,hLimits⟩ := selectedFiniteWindowFirstKineticOrders_commonEnvelope P
  obtain ⟨d₃,hd₃,hVac⟩ := selectedFiniteWindowFirstAuxiliaryVacuumLog_summable P
  refine ⟨min d₁ (min d₂ d₃), lt_min hd₁ (lt_min hd₂ hd₃), ?_⟩
  intro i g hg D
  obtain ⟨_, _, hOrders⟩ := hLimits i g
    (hg.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  filter_upwards [hPrice i g (hg.trans_le (min_le_left _ _)), hOrders,
    hVac i g (hg.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
    with L hPrice hOrder hVac
  intro hL
  filter_upwards [hPrice hL, hOrder hL, hVac hL] with M hPrice hOrder hVac
  obtain ⟨E, hSmall, hBound⟩ := hPrice
  obtain ⟨_, _, hLimit⟩ := hOrder
  choose v hv using hLimit
  exact ⟨.of_forall (finiteWindowOrdinary_zero_scalarPart ⟨D,L,hL,M⟩ g),
    hVac, v, E, hSmall, hBound, hv⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
