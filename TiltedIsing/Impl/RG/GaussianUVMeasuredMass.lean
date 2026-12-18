-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVMomentSpatialTail
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

/-! # Weighted bounds for the measured coefficient limits -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open TiltedIsing.Impl.Reference GMT20Parameters

/-- A fixed coupling-order coefficient of the selected measured limit has a
uniform local weighted bound inherited from the finite-torus majorant. -/
theorem packet8UVYinf_order_local_weight_bound
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g)
    (a b : Bool) (j : ℕ) (R : ℝ) (hR : 0 < R) :
    (∫⁻ z in {z : Momentum | planeNorm z ≤ R},
      ‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z) ≤
      ENNReal.ofReal (1 / d.γ ^ j) + ENNReal.ofReal (1 / d.γ ^ j) +
        ENNReal.ofReal (d.C / d.γ ^ j) := by
  classical
  have hs : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hc : 0 < d.c' := d.limits.1
  have hcc : d.c' ≤ d.c := d.limits.2.1.le
  have hγ : 0 < d.γ := by
    have hg := d.small
    have hlt : |g| < d.γ := hg.trans_le (min_le_left _ _)
    exact lt_of_le_of_lt (abs_nonneg g) hlt
  let YL := d.limits.2.2.choose
  let Yinf := d.limits.2.2.choose_spec.choose
  have hCutoff := (cofinal D).2
  have hSide := (cofinal D).1
  have hWeightMono (z : Momentum) :
      packet8UVPairWeight D d.c' z ≤ packet8UVPairWeight D d.c z := by
    unfold packet8UVPairWeight
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hcc (Real.sqrt_nonneg _))
  have hcell : ∀ᶠ L : ℝ in atTop,
      {z : Momentum | planeNorm z ≤ R} ⊆
        Set.Ico (-(L / 2)) (L / 2) ×ˢ Set.Ico (-(L / 2)) (L / 2) := by
    filter_upwards [eventually_ge_atTop (2 * R + 1)] with L hL z hz
    have hxf : |z.1| ≤ R := (abs_fst_le_planeNorm z).trans hz
    have hyf : |z.2| ≤ R := (abs_snd_le_planeNorm z).trans hz
    have hx := abs_le.mp hxf
    have hy := abs_le.mp hyf
    have hRhalf : R < L / 2 := by linarith
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  let ε : ℝ≥0∞ := ENNReal.ofReal (1 / d.γ ^ j)
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  have hLimitL := d.limits.2.2.choose_spec.choose_spec.2.2.2
    (packet8ChiralitySign a) (packet8ChiralitySign b) j R hR
  have hSmallL : ∀ᶠ L : ℝ in atTop,
      (∫⁻ z in {z : Momentum | planeNorm z ≤ R},
        ‖YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
          Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
            packet8UVPairWeight D d.c' z) < ε :=
    (tendsto_order.mp hLimitL).2 ε hε
  obtain ⟨L, hL⟩ := (hSide.and (hcell.and hSmallL)).exists
  rcases hL with ⟨hLside, hLrest⟩
  rcases hLrest with ⟨hLcell, hYL⟩
  have hLimitN := d.limits.2.2.choose_spec.choose_spec.2.2.1
    L hLside (packet8ChiralitySign a) (packet8ChiralitySign b) j
  have hSmallN : ∀ᶠ N : ℤ in atTop,
      packet8UVPairNorm D d.c' L
        (fun z => packet8UVYkernel D j L N (packet8ChiralitySign a)
          (packet8ChiralitySign b) z -
          YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z) < ε :=
    (tendsto_order.mp hLimitN).2 ε hε
  obtain ⟨N, hNcut, hYN⟩ := (hCutoff.and hSmallN).exists
  let YN := packet8UVYkernel D j L N
    (packet8ChiralitySign a) (packet8ChiralitySign b)
  have hMajorant := d.majorant L hLside N hNcut
    (packet8ChiralitySign a) (packet8ChiralitySign b)
  have hTerm : ENNReal.ofReal d.γ ^ j * packet8UVPairNorm D d.c L YN ≤
      ENNReal.ofReal d.C := by
    have hle := ENNReal.le_tsum
      (f := fun r : ℕ => ENNReal.ofReal d.γ ^ r *
        packet8UVPairNorm D d.c L
          (packet8UVYkernel D r L N (packet8ChiralitySign a)
            (packet8ChiralitySign b))) j
    exact hle.trans (by simpa [packet8UVYMajorant, YN] using hMajorant)
  have hγENN : ENNReal.ofReal d.γ ^ j ≠ 0 :=
    pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne'
  have hγTop : ENNReal.ofReal d.γ ^ j ≠ ∞ := by
    rw [← ENNReal.ofReal_pow hγ.le]
    exact ENNReal.ofReal_ne_top
  have hYNBound : packet8UVPairNorm D d.c L YN ≤
      ENNReal.ofReal (d.C / d.γ ^ j) := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos hγ j), ENNReal.ofReal_pow hγ.le]
    rw [ENNReal.le_div_iff_mul_le (Or.inl hγENN) (Or.inl hγTop)]
    simpa [mul_comm] using hTerm
  have hYNBall :
      (∫⁻ z in {z : Momentum | planeNorm z ≤ R},
        ‖YN z‖ₑ * packet8UVPairWeight D d.c' z) ≤
        ENNReal.ofReal (d.C / d.γ ^ j) := by
    apply (lintegral_mono_set hLcell).trans
    apply (lintegral_mono fun z => ?_).trans hYNBound
    exact mul_le_mul_of_nonneg_left (hWeightMono z) zero_le
  have hNBall :
      (∫⁻ z in {z : Momentum | planeNorm z ≤ R},
        ‖YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
          packet8UVPairWeight D d.c' z) < ε := by
    apply (lintegral_mono_set hLcell).trans_lt hYN
  have hPoint (z : Momentum) :
      ‖Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ ≤
        (‖YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
          Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ +
         ‖YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ +
         ‖YN z‖ₑ) := by
    calc
      _ = ‖-(YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
            Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z) +
          (-(YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z) +
            YN z)‖ₑ := by congr 1; ring
      _ ≤ ‖-(YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
            Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z)‖ₑ +
          ‖-(YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z) + YN z‖ₑ :=
        enorm_add_le _ _
      _ ≤ _ := by
        calc
          _ ≤ ‖YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
                Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ +
              (‖YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ +
                ‖YN z‖ₑ) := by
            apply add_le_add
            · exact le_of_eq (enorm_neg _)
            · calc
                _ ≤ ‖-(YN z - YL L (packet8ChiralitySign a)
                      (packet8ChiralitySign b) j z)‖ₑ + ‖YN z‖ₑ := enorm_add_le _ _
                _ = _ := by rw [enorm_neg]
          _ = _ := by rw [add_assoc]
  have hWeight : Measurable (packet8UVPairWeight D d.c') := by
    fun_prop [packet8UVPairWeight, GMT20Parameters.planeNorm]
  have hYN : Measurable YN := by
    change Measurable (fun z =>
      packet8UVYkernel D j L N (packet8ChiralitySign a) (packet8ChiralitySign b) z)
    unfold packet8UVYkernel
    fun_prop
  have hYLmeas : AEStronglyMeasurable
      (YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j) volume :=
    d.limits.2.2.choose_spec.choose_spec.1 L _ _ _
  have hYinfmeas : AEStronglyMeasurable
      (Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j) volume :=
    d.limits.2.2.choose_spec.choose_spec.2.1 _ _ _
  have hA : AEMeasurable
      (fun z => ‖YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
        Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
          packet8UVPairWeight D d.c' z)
      (volume.restrict {z : Momentum | planeNorm z ≤ R}) := by
    exact (((hYLmeas.sub hYinfmeas).enorm.mul hWeight.aemeasurable).mono_measure
      Measure.restrict_le_self)
  have hB : AEMeasurable
      (fun z => ‖YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
        packet8UVPairWeight D d.c' z)
      (volume.restrict {z : Momentum | planeNorm z ≤ R}) := by
    exact (((hYN.aestronglyMeasurable.sub hYLmeas).enorm.mul
      hWeight.aemeasurable).mono_measure Measure.restrict_le_self)
  have hBallBound :
      (∫⁻ z in {z : Momentum | planeNorm z ≤ R},
        ‖Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
          packet8UVPairWeight D d.c' z) ≤ ε + ε +
            ENNReal.ofReal (d.C / d.γ ^ j) := by
    calc
      _ ≤ ∫⁻ z in {z : Momentum | planeNorm z ≤ R},
          (‖YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
            Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ +
           ‖YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ +
           ‖YN z‖ₑ) * packet8UVPairWeight D d.c' z := by
        apply lintegral_mono
        intro z
        exact mul_le_mul_of_nonneg_right (hPoint z) zero_le
      _ = (∫⁻ z in {z : Momentum | planeNorm z ≤ R},
            ‖YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z -
              Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
                packet8UVPairWeight D d.c' z) +
          ((∫⁻ z in {z : Momentum | planeNorm z ≤ R},
              ‖YN z - YL L (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
                packet8UVPairWeight D d.c' z) +
            ∫⁻ z in {z : Momentum | planeNorm z ≤ R},
              ‖YN z‖ₑ * packet8UVPairWeight D d.c' z) := by
        simp_rw [add_mul, add_assoc]
        rw [lintegral_add_left' hA]
        rw [lintegral_add_left' hB]
      _ ≤ _ := by
        simpa [add_assoc] using
          add_le_add (le_of_lt hYL) (add_le_add (le_of_lt hNBall) hYNBall)
  change (∫⁻ z in {z : Momentum | planeNorm z ≤ R},
      ‖Yinf (packet8ChiralitySign a) (packet8ChiralitySign b) j z‖ₑ *
        packet8UVPairWeight D d.c' z) ≤ _
  simpa [ε, add_assoc] using hBallBound

/-- The local coefficient bounds pass to the whole plane by monotone convergence. -/
theorem packet8UVYinf_order_global_weight_bound
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g)
    (a b : Bool) (j : ℕ) :
    (∫⁻ z : Momentum,
      ‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z) ≤
      ENNReal.ofReal (1 / d.γ ^ j) + ENNReal.ofReal (1 / d.γ ^ j) +
        ENNReal.ofReal (d.C / d.γ ^ j) := by
  classical
  let f : Momentum → ℝ≥0∞ := fun z =>
    ‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z
  let ball (n : ℕ) : Set Momentum := {z | planeNorm z ≤ (n : ℝ) + 1}
  let fn (n : ℕ) : Momentum → ℝ≥0∞ := (ball n).indicator f
  have hPlane : Measurable planeNorm := by
    fun_prop [GMT20Parameters.planeNorm]
  have hWeight : Measurable (packet8UVPairWeight D d.c') := by
    fun_prop [packet8UVPairWeight, GMT20Parameters.planeNorm]
  have hCoeff : AEStronglyMeasurable (coeff d a b j) volume := by
    change AEStronglyMeasurable
      (d.limits.2.2.choose_spec.choose (packet8ChiralitySign a)
        (packet8ChiralitySign b) j) volume
    exact d.limits.2.2.choose_spec.choose_spec.2.1 _ _ _
  have hf : AEMeasurable f volume := by
    dsimp [f]
    exact hCoeff.enorm.mul hWeight.aemeasurable
  have hball : ∀ n, MeasurableSet (ball n) := by
    intro n
    apply measurableSet_le hPlane
    exact measurable_const
  have hfn : ∀ n, AEMeasurable (fn n) volume := by
    intro n
    exact hf.indicator (hball n)
  have hmono : Monotone fn := by
    intro n m hnm z
    by_cases hn : z ∈ ball n
    · have hm : z ∈ ball m := by
        dsimp [ball] at hn ⊢
        have hnm' : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
          exact_mod_cast (Nat.add_le_add_right hnm 1)
        exact hn.trans hnm'
      simp [fn, hn, hm]
    · by_cases hm : z ∈ ball m
      · simp [fn, hn, hm]
      · simp [fn, hn, hm]
  have hsup (z : Momentum) : (⨆ n, fn n z) = f z := by
    apply le_antisymm
    · exact iSup_le fun n => by
        by_cases hn : z ∈ ball n <;> simp [fn, hn]
    · obtain ⟨n, hn⟩ := exists_nat_gt (planeNorm z)
      apply le_iSup_of_le n
      have hm : z ∈ ball n := by
        dsimp [ball]
        exact hn.le.trans (by exact_mod_cast (Nat.le_succ n))
      simp [fn, hm]
  calc
    _ = ∫⁻ z : Momentum, ⨆ n, fn n z := by
      congr 1
      funext z
      exact (hsup z).symm
    _ = ⨆ n, ∫⁻ z : Momentum, fn n z :=
      lintegral_iSup' hfn
        (ae_of_all _ fun z n m hnm => hmono hnm z)
    _ ≤ _ := iSup_le fun n => by
      rw [lintegral_indicator (hball n) f]
      simpa [f, ball] using
        packet8UVYinf_order_local_weight_bound d a b j ((n : ℝ) + 1) (by positivity)

/-- The coupling-weighted order masses are jointly integrable. -/
theorem packet8UVYinf_weightedOrderMass_ne_top
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g) (a b : Bool) :
    (∫⁻ z : Momentum, ∑' j : ℕ,
      ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ *
        packet8UVPairWeight D d.c' z) ≠ ∞ := by
  classical
  have hγ : 0 < d.γ := by
    have hg := d.small
    have hlt : |g| < d.γ := hg.trans_le (min_le_left _ _)
    exact lt_of_le_of_lt (abs_nonneg g) hlt
  have hAbs : |g| < d.γ := by
    have hg := d.small
    exact hg.trans_le (min_le_left _ _)
  let q : ℝ := |g|
  let ratio : ℝ := q / d.γ
  let ρ : ℝ≥0∞ := ENNReal.ofReal ratio
  let K : ℝ≥0∞ := ENNReal.ofReal (2 + d.C)
  let A (j : ℕ) : ℝ≥0∞ :=
    ENNReal.ofReal (1 / d.γ ^ j) + ENNReal.ofReal (1 / d.γ ^ j) +
      ENNReal.ofReal (d.C / d.γ ^ j)
  have hRatioNonneg : 0 ≤ ratio := div_nonneg (abs_nonneg g) hγ.le
  have hRatioLt : ratio < 1 := by
    dsimp [ratio, q]
    exact (div_lt_one hγ).2 hAbs
  have hρlt : ρ < 1 := by
    dsimp [ρ]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 hRatioLt
  have hDen : 0 < 1 - ρ := tsub_pos_iff_lt.mpr hρlt
  have hGeomNe : (∑' j : ℕ, ρ ^ j) ≠ ∞ := by
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_ne_top.mpr hDen.ne'
  have hGeomBound (j : ℕ) :
      ENNReal.ofReal q ^ j * A j ≤ K * ρ ^ j := by
    have hA : A j = ENNReal.ofReal ((2 + d.C) / d.γ ^ j) := by
      dsimp [A]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [← ENNReal.ofReal_add (by positivity)
        (div_nonneg d.C_pos.le (pow_nonneg hγ.le _))]
      congr 1
      ring
    rw [hA]
    dsimp [K, ρ, ratio]
    rw [← ENNReal.ofReal_pow (abs_nonneg g)]
    rw [← ENNReal.ofReal_mul (pow_nonneg (abs_nonneg g) j)]
    rw [← ENNReal.ofReal_pow (div_nonneg (abs_nonneg g) hγ.le)]
    rw [← ENNReal.ofReal_mul (add_nonneg (by norm_num) d.C_pos.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_pow]
    field_simp [ne_of_gt hγ]
    exact le_rfl
  have hGeomSum : (∑' j : ℕ, ENNReal.ofReal q ^ j * A j) ≠ ∞ := by
    apply ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hGeomBound)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    dsimp [K]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_ne_top.mpr hDen.ne')
  have hCoeff : ∀ j : ℕ, AEStronglyMeasurable (coeff d a b j) volume := by
    intro j
    change AEStronglyMeasurable
      (d.limits.2.2.choose_spec.choose (packet8ChiralitySign a)
        (packet8ChiralitySign b) j) volume
    exact d.limits.2.2.choose_spec.choose_spec.2.1 _ _ _
  have hWeight : Measurable (packet8UVPairWeight D d.c') := by
    fun_prop [packet8UVPairWeight, GMT20Parameters.planeNorm]
  have hBase (j : ℕ) : AEMeasurable
      (fun z : Momentum => ‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z) volume :=
    (hCoeff j).enorm.mul hWeight.aemeasurable
  have hMassTerm (j : ℕ) :
      (∫⁻ z : Momentum, ENNReal.ofReal q ^ j *
        (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z)) ≤
          ENNReal.ofReal q ^ j * A j := by
    rw [lintegral_const_mul'' _ (hBase j)]
    exact mul_le_mul_of_nonneg_left
      (packet8UVYinf_order_global_weight_bound d a b j) zero_le
  have hFn : ∀ j : ℕ, AEMeasurable
      (fun z : Momentum => ENNReal.ofReal q ^ j *
        (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z)) volume := by
    intro j
    exact aemeasurable_const.mul (hBase j)
  have hMass :
      (∫⁻ z : Momentum, ∑' j : ℕ,
        ENNReal.ofReal q ^ j * (‖coeff d a b j z‖ₑ *
          packet8UVPairWeight D d.c' z)) ≤ ∑' j : ℕ, ENNReal.ofReal q ^ j * A j := by
    rw [lintegral_tsum hFn]
    exact ENNReal.tsum_le_tsum hMassTerm
  have hMassNe :
      (∫⁻ z : Momentum, ∑' j : ℕ,
        ENNReal.ofReal q ^ j * (‖coeff d a b j z‖ₑ *
          packet8UVPairWeight D d.c' z)) ≠ ∞ :=
    ne_top_of_le_ne_top hGeomSum hMass
  simpa only [q, mul_assoc] using hMassNe

/-- Almost every measured coefficient series is absolutely summable at the stopped coupling. -/
theorem packet8UVYinf_orderSummable_ae
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g) (a b : Bool) :
    ∀ᵐ z ∂(volume : Measure Momentum),
      Summable (fun j : ℕ => (g : ℂ)^j * coeff d a b j z) := by
  classical
  have hMassNe := packet8UVYinf_weightedOrderMass_ne_top d a b
  have hγ : 0 < d.γ := by
    have hg := d.small
    have hlt : |g| < d.γ := hg.trans_le (min_le_left _ _)
    exact lt_of_le_of_lt (abs_nonneg g) hlt
  have hc : 0 < d.c' := d.limits.1
  have hs : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hCoeff : ∀ j : ℕ, AEStronglyMeasurable (coeff d a b j) volume := by
    intro j
    change AEStronglyMeasurable
      (d.limits.2.2.choose_spec.choose (packet8ChiralitySign a)
        (packet8ChiralitySign b) j) volume
    exact d.limits.2.2.choose_spec.choose_spec.2.1 _ _ _
  have hWeight : Measurable (packet8UVPairWeight D d.c') := by
    fun_prop [packet8UVPairWeight, GMT20Parameters.planeNorm]
  have hBase (j : ℕ) : AEMeasurable
      (fun z : Momentum => ENNReal.ofReal |g| ^ j *
        (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z)) volume :=
    aemeasurable_const.mul ((hCoeff j).enorm.mul hWeight.aemeasurable)
  have hTsumMeas : AEMeasurable
      (fun z : Momentum => ∑' j : ℕ, ENNReal.ofReal |g| ^ j *
        (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z)) volume :=
    AEMeasurable.tsum hBase
  have hMassNe' :
      (∫⁻ z : Momentum, ∑' j : ℕ, ENNReal.ofReal |g| ^ j *
        (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z)) ≠ ∞ := by
    simpa only [mul_assoc] using hMassNe
  have hTsumFinite := ae_lt_top' hTsumMeas hMassNe'
  have hWeightLower (z : Momentum) : 1 ≤ packet8UVPairWeight D d.c' z := by
    unfold packet8UVPairWeight
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hx : 0 ≤ packet8UVLengthUnit D * planeNorm z :=
      mul_nonneg hs.le (planeNorm_nonneg z)
    have hpoly : 1 ≤ (1 + packet8UVLengthUnit D * planeNorm z) ^ 2 := by
      nlinarith [sq_nonneg (packet8UVLengthUnit D * planeNorm z)]
    exact one_le_mul_of_one_le_of_one_le hpoly
      (Real.one_le_exp (mul_nonneg hc.le (Real.sqrt_nonneg _)))
  have hgNorm : ‖(g : ℂ)‖ₑ = ENNReal.ofReal |g| := by
    rw [enorm_eq_nnnorm, Complex.nnnorm_real,
      ENNReal.ofReal_eq_coe_nnreal (abs_nonneg g)]
    norm_cast
  filter_upwards [hTsumFinite] with z hz
  have hNorm (j : ℕ) :
      ‖(g : ℂ)^j * coeff d a b j z‖ₑ =
        ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ := by
    rw [enorm_mul, enorm_pow, hgNorm]
  have hsumFinite :
      (∑' j : ℕ, ‖(g : ℂ)^j * coeff d a b j z‖ₑ) ≠ ∞ := by
    apply ne_of_lt (lt_of_le_of_lt ?_ hz)
    apply ENNReal.tsum_le_tsum fun j => ?_
    rw [hNorm j]
    calc
      ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ =
          1 * (ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ) := by rw [one_mul]
      _ ≤ packet8UVPairWeight D d.c' z *
          (ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ) :=
        mul_le_mul_of_nonneg_right (hWeightLower z) zero_le
      _ = ENNReal.ofReal |g| ^ j *
          (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z) := by ring
  exact Summable.of_enorm hsumFinite

/-- The measured coefficient mass dominates the weighted norm of the kernel series. -/
theorem packet8UVYinf_weightedKernel_integrable
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g) (a b : Bool) :
    Integrable (fun z : Momentum =>
      ((1 + packet8UVLengthUnit D * planeNorm z) ^ 2 *
        Real.exp (d.c' * Real.sqrt (packet8UVLengthUnit D * planeNorm z))) *
          ‖kernel d a b z‖) := by
  classical
  let W : Momentum → ℝ := fun z =>
    (1 + packet8UVLengthUnit D * planeNorm z) ^ 2 *
      Real.exp (d.c' * Real.sqrt (packet8UVLengthUnit D * planeNorm z))
  let total : Momentum → ℝ≥0∞ := fun z => ∑' j : ℕ,
    ENNReal.ofReal |g| ^ j * (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z)
  have hMassNe := packet8UVYinf_weightedOrderMass_ne_top d a b
  have hγ : 0 < d.γ := by
    have hg := d.small
    have hlt : |g| < d.γ := hg.trans_le (min_le_left _ _)
    exact lt_of_le_of_lt (abs_nonneg g) hlt
  have hc : 0 < d.c' := d.limits.1
  have hs : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
    (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
  have hCoeff : ∀ j : ℕ, AEStronglyMeasurable (coeff d a b j) volume := by
    intro j
    change AEStronglyMeasurable
      (d.limits.2.2.choose_spec.choose (packet8ChiralitySign a)
        (packet8ChiralitySign b) j) volume
    exact d.limits.2.2.choose_spec.choose_spec.2.1 _ _ _
  have hWeight : Measurable (packet8UVPairWeight D d.c') := by
    fun_prop [packet8UVPairWeight, GMT20Parameters.planeNorm]
  have hBase (j : ℕ) : AEMeasurable
      (fun z : Momentum => ENNReal.ofReal |g| ^ j *
        (‖coeff d a b j z‖ₑ * packet8UVPairWeight D d.c' z)) volume :=
    aemeasurable_const.mul ((hCoeff j).enorm.mul hWeight.aemeasurable)
  have hTotalMeas : AEMeasurable total volume := by
    dsimp [total]
    exact AEMeasurable.tsum hBase
  have hMassNe' : (∫⁻ z : Momentum, total z) ≠ ∞ := by
    simpa [total, mul_assoc] using hMassNe
  have hTotalIntegrable : Integrable (fun z => (total z).toReal) volume :=
    integrable_toReal_of_lintegral_ne_top hTotalMeas hMassNe'
  have hWMeas : Measurable W := by
    dsimp [W]
    fun_prop [GMT20Parameters.planeNorm]
  have hWnonneg (z : Momentum) : 0 ≤ W z := by
    dsimp [W]
    positivity
  have hWeightEq (z : Momentum) :
      ENNReal.ofReal (W z) = packet8UVPairWeight D d.c' z := rfl
  have hOrder := packet8UVYinf_orderSummable_ae d a b
  have hKernelMeas : AEStronglyMeasurable (kernel d a b) volume := by
    unfold kernel
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n z => ∑ j ∈ Finset.range n, (g : ℂ)^j * coeff d a b j z)
      (fun n => Finset.aestronglyMeasurable_fun_sum _ (fun j _ =>
        aestronglyMeasurable_const.mul (hCoeff j))) ?_
    filter_upwards [hOrder] with z hz
    exact hz.hasSum.tendsto_sum_nat
  have hgNorm : ‖(g : ℂ)‖ₑ = ENNReal.ofReal |g| := by
    rw [enorm_eq_nnnorm, Complex.nnnorm_real,
      ENNReal.ofReal_eq_coe_nnreal (abs_nonneg g)]
    norm_cast
  have hNorm (j : ℕ) (z : Momentum) :
      ‖(g : ℂ)^j * coeff d a b j z‖ₑ =
        ENNReal.ofReal |g| ^ j * ‖coeff d a b j z‖ₑ := by
    rw [enorm_mul, enorm_pow, hgNorm]
  have hKernelNorm (z : Momentum) :
      ENNReal.ofReal ‖kernel d a b z‖ = ‖kernel d a b z‖ₑ := by
    rw [enorm_eq_nnnorm, ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)]
    norm_cast
  have hENN (z : Momentum) :
      ENNReal.ofReal (W z * ‖kernel d a b z‖) ≤ total z := by
    rw [ENNReal.ofReal_mul (hWnonneg z), hKernelNorm z]
    calc
      ENNReal.ofReal (W z) * ‖kernel d a b z‖ₑ ≤
          ENNReal.ofReal (W z) *
            ∑' j : ℕ, ‖(g : ℂ)^j * coeff d a b j z‖ₑ :=
        mul_le_mul_of_nonneg_left (by
          change ‖∑' j : ℕ, (g : ℂ)^j * coeff d a b j z‖ₑ ≤ _
          exact enorm_tsum_le_tsum_enorm) zero_le
      _ = ∑' j : ℕ, ENNReal.ofReal (W z) *
            ‖(g : ℂ)^j * coeff d a b j z‖ₑ := by
        rw [← ENNReal.tsum_mul_left]
      _ = total z := by
        dsimp [total]
        apply tsum_congr
        intro j
        rw [hWeightEq, hNorm]
        ring
  have hDom : ∀ᵐ z ∂volume,
      ‖W z * ‖kernel d a b z‖‖ ≤ (total z).toReal := by
    filter_upwards [ae_lt_top' hTotalMeas hMassNe'] with z hz
    have hle := (ENNReal.ofReal_le_iff_le_toReal hz.ne).mp (hENN z)
    have hq : 0 ≤ W z * ‖kernel d a b z‖ :=
      mul_nonneg (hWnonneg z) (norm_nonneg _)
    calc
      ‖W z * ‖kernel d a b z‖‖ = W z * ‖kernel d a b z‖ := by
        rw [Real.norm_eq_abs, abs_of_nonneg hq]
      _ ≤ (total z).toReal := hle
  have hResult := hTotalIntegrable.mono'
    (hWMeas.aestronglyMeasurable.mul hKernelMeas.norm) hDom
  change Integrable (W * fun x : Momentum => ‖kernel d a b x‖)
  exact hResult

theorem packet8UVYMoment_of_measuredDisc
    {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g) : Moment d := by
  apply packet8UVMoment_of_orderSummability_and_weightedKernel d
  · intro a b
    exact packet8UVYinf_orderSummable_ae d a b
  · intro a b
    exact packet8UVYinf_weightedKernel_integrable d a b

end TiltedIsing.Impl.RG.Weak51.UVPairDraft

end
