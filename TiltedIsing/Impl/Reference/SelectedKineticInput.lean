-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroMeasureLimit
import all TiltedIsing.Impl.Reference.SelectedCenteredZeroEnvelope
import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticWeightedInput
import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # Weighted variation envelope for the signed kinetic limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A single ordinary word admits a cutoff-independent geometric
envelope by testing the common underlying coefficient at a comparison
coupling of at least twice the modulus and a larger degree weight.
There is one incoming field division at both couplings. -/
private theorem nativeCenteredZeroWord_weightedMass_le_of_comparison
    {f r : ℕ} (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (W : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ≥0∞)
    {z z₀ γ γ₀ : ℂ} (hz : ‖z‖ ≤ 1/2) (hz₀ : ‖z₀‖ ≤ 1/2)
    (hγ₀ : γ₀ ≠ 0) (hγ : ‖γ‖ ≤ ‖γ₀‖/2)
    (ρ M : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (hbound : ENNReal.ofReal ((24*ρ)^f) *
      (∫⁻ x, W x ∂((((1+z₀)⁻¹ ^ (f/2) * γ₀^(r+1)) • U).variation)) ≤ ENNReal.ofReal M) :
    ENNReal.ofReal (ρ^f) * (∫⁻ x, W x ∂((((1+z)⁻¹ ^ (f/2) * γ^(r+1)) • U).variation)) ≤
      ENNReal.ofReal (M * (‖γ‖/‖γ₀‖) * (1/8)^f * (1/2)^r) := by
  let a₀ := (1+z₀)⁻¹ ^ (f/2) * γ₀^(r+1)
  let a := (1+z)⁻¹ ^ (f/2) * γ^(r+1)
  let b := (1+z₀) * (1+z)⁻¹
  let q := γ/γ₀
  let c := b^(f/2) * q^(r+1)
  have h₀ : 1+z₀ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1/2).trans_le
    (norm_one_add_bounds hz₀).1)
  have hInv : ‖(1+z)⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_iff_one_le_mul₀
      ((by norm_num : (0 : ℝ) < 1/2).trans_le (norm_one_add_bounds hz).1)]
    linarith [(norm_one_add_bounds hz).1]
  have hb : ‖b‖ ≤ 3 := by
    unfold b
    rw [norm_mul]
    exact (mul_le_mul (norm_one_add_bounds hz₀).2 hInv (norm_nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  have hq : ‖q‖ ≤ 1/2 := by
    rw [show ‖q‖ = ‖γ‖ / ‖γ₀‖ from norm_div _ _, div_le_iff₀ (norm_pos_iff.mpr hγ₀)]
    linarith
  have ha : a = c * a₀ := by
    have hb' : b * (1+z₀)⁻¹ = (1+z)⁻¹ := by dsimp only [b]; field_simp
    have hq' : q * γ₀ = γ := div_mul_cancel₀ _ hγ₀
    dsimp only [a,a₀,c]
    rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, hb', hq']
  have hf : ‖b‖ ^ (f/2) ≤ 3^f :=
    (pow_le_pow_left₀ (norm_nonneg _) hb _).trans
      (pow_le_pow_right₀ (by norm_num) (Nat.div_le_self _ _))
  have hr : ‖q‖ ^ (r+1) ≤ ‖q‖ * (1/2)^r := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq _) (norm_nonneg _)
  let R := ‖q‖ * (1/8 : ℝ)^f * (1/2 : ℝ)^r
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hc : ρ^f * ‖c‖ ≤ R * (24*ρ)^f := by
    unfold c
    rw [norm_mul, norm_pow, norm_pow]
    calc
      _ ≤ ρ^f * (3^f * (‖q‖ * (1/2)^r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf hr (pow_nonneg (norm_nonneg _) _) (by positivity)) (pow_nonneg hρ _)
      _ = R * (24*ρ)^f := by
        have hpow : (1/8 : ℝ)^f * (24*ρ)^f = 3^f * ρ^f := by
          rw [← mul_pow, show (1/8 : ℝ) * (24*ρ) = 3*ρ by ring, mul_pow]
        unfold R
        rw [show ‖q‖ * (1/8 : ℝ)^f * (1/2 : ℝ)^r * (24*ρ)^f =
          ((1/8 : ℝ)^f * (24*ρ)^f) * (‖q‖ * (1/2 : ℝ)^r) by ring, hpow]
        ring
  change ENNReal.ofReal (ρ^f) * (∫⁻ x, W x ∂(a • U).variation) ≤ _
  rw [ha, ← smul_smul, VectorMeasure.variation_smul, lintegral_smul_measure]
  change ENNReal.ofReal (ρ^f) * (‖c‖ₑ * _) ≤ _
  rw [← ofReal_norm, ← mul_assoc,
    ← ENNReal.ofReal_mul (pow_nonneg hρ _)]
  calc
    _ ≤ ENNReal.ofReal (R * (24*ρ)^f) * (∫⁻ x, W x ∂(a₀ • U).variation) :=
      mul_le_mul' (ENNReal.ofReal_le_ofReal hc) le_rfl
    _ = ENNReal.ofReal R * (ENNReal.ofReal ((24*ρ)^f) * (∫⁻ x, W x ∂(a₀ • U).variation)) := by
      rw [ENNReal.ofReal_mul hR, mul_assoc]
    _ ≤ ENNReal.ofReal R * ENNReal.ofReal M := mul_le_mul' le_rfl hbound
    _ = _ := by
      rw [← ENNReal.ofReal_mul hR]
      unfold R
      rw [show ‖q‖ = ‖γ‖/‖γ₀‖ from norm_div _ _]
      congr 1
      ring

/-- A comparison of two couplings on the same restored input family
dominates every weighted coefficient by one summable sequence. The
subtracted kinetic terms can vary with the coupling. -/
private theorem nativeCenteredZeroMeasure_weightedEnvelope_of_comparison
    {z z₀ γ γ₀ : ℂ} (hz : ‖z‖ ≤ 1/2) (hz₀ : ‖z₀‖ ≤ 1/2)
    (hγ₀ : γ₀ ≠ 0) (hγ : ‖γ‖ ≤ ‖γ₀‖/2)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (K K₀ : ℤˣ → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (T κ : ℝ) [Fact (0 < T)]
    (ρ M : ℝ) (hρ : 0 ≤ ρ) (hM : 0 ≤ M)
    (h₀ : ∀ l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(nativeCenteredZeroMeasure z₀ γ₀ U K₀ l).variation) ≤ ENNReal.ofReal M)
    (h : ∀ l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(nativeCenteredZeroMeasure z γ U K l).variation) ≤ ENNReal.ofReal (M*(‖γ‖/‖γ₀‖))) :
    ∀ l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂(nativeCenteredZeroMeasure z γ U K l).variation) ≤
      ENNReal.ofReal (M*(‖γ‖/‖γ₀‖)) * match l with
      | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
      | .inr _ => 1 := by
  intro l
  cases l with
  | inl p =>
    have hp := h₀ (.inl p)
    simp only [nativeCenteredZeroDegree, nativeCenteredZeroMeasure] at hp ⊢
    refine (nativeCenteredZeroWord_weightedMass_le_of_comparison (U p.1.val p.1.property.1 p.2.2 (p.2.1+1))
      (referenceUV_torusSteinerWeight T κ)
      hz hz₀ hγ₀ hγ ρ M hρ hM hp).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
    have h8 : ENNReal.ofReal (1/8 : ℝ) = (8 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h2 : ENNReal.ofReal (1/2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/8),
      ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2), h8, h2, mul_assoc]
  | inr w => simpa only [mul_one] using h (.inr w)

/-- The actual ordinary exponent used at the first absorbed shell
has signed, fixed-index incoming limits after including the kinetic
subtraction and the incoming field division. The finite family sums to the actual native exterior coordinates.
One geometric envelope bounds the Steiner-weighted variations before the period. -/
theorem selectedCenteredZeroInput_weightedMeasureLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ d C κ : ℝ, 0 < d ∧ 0 < C ∧ 0 < κ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let Q := packet7C3Parameters D
      let c := packet7InitialRadius D
      let t := c/2
      let z := nativeStepRatio D g 0
      let a : ℂ := (Real.sqrt (t^3 * Q.sqrtDisc) : ℂ)⁻¹
      ∃ (U : ℝ → ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
        (V : ∀ l : NativeCenteredZeroIndex,
          VectorMeasure ((Fin (nativeCenteredZeroDegree l) ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ L l, IsFiniteMeasure (U L l).variation) ∧
        (∀ l, IsFiniteMeasure (V l).variation) ∧
        (∀ l, Tendsto (fun L => VectorMeasure.etvDist (U L l) (V l)) atTop (𝓝 0)) ∧
        (∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ t*L),
          let T := t*L
          letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
          let J := rescaleEven (1+z)⁻¹
            (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L -
              nativeCenteredKinetic Q c L 0 z)
          let B l := nativeCenteredPairedWord c L T a (nativeCenteredZeroColors l) (U L l)
          (∑' l, ENNReal.ofReal (ρ^(nativeCenteredZeroDegree l)) * (U L l).variation univ) ≤
            ENNReal.ofReal (C * ‖g‖) ∧
          (∀ u, Summable (fun l => ‖(basis _).coord u (B l)‖)) ∧
          (∀ u, HasSum (fun l => (basis _).coord u (B l)) ((basis _).coord u J))) ∧
        (∀ (L : ℝ) (hSide : 1 ≤ t*L),
          letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
          ∀ l,
          ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) *
            (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L l).variation) ≤
            ENNReal.ofReal (C*‖g‖) * match l with
              | .inl p => (8 : ℝ≥0∞)⁻¹ ^ p.1.val * (2 : ℝ≥0∞)⁻¹ ^ p.2.1
              | .inr _ => 1) := by
  classical
  have hρle : ρ ≤ 24*ρ := by linarith
  have hρBig : 1 ≤ 24*ρ := hρ.trans hρle
  obtain ⟨d,C,κ,hd,hC,hκ,U,Uplane,hPlane,hU⟩ :=
    selectedCenteredZeroInput_signedBudget P (24*ρ) (zero_lt_one.trans_le hρBig)
  obtain ⟨dz,Cz,hdz,hCz,hGuard⟩ := selectedNativeUV_kinetic_le P
  let δ := min d dz/4
  have hδ : 0 < δ := div_pos (lt_min hd hdz) (by norm_num)
  refine ⟨δ,C,κ,hδ,hC,hκ,?_⟩
  intro i g hg D Q c t z a
  have hδU : 2*δ < d := by
    dsimp only [δ]
    linarith [min_le_left d dz]
  have hδZ : 2*δ < dz := by
    dsimp only [δ]
    linarith [min_le_right d dz]
  have hgU : ‖g‖ < d := hg.trans (by linarith)
  have hgZ : ‖g‖ < dz := hg.trans (by linarith)
  let K := Icc (s.val / (4 * (1+b*s.val))) (1/2)
  let Side := {T : ℝ // 1 ≤ T}
  let width : K := ⟨t, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let γ := g / (Q.discriminant : ℂ)
  let μ (L : ℝ) := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z a
  let μplane (ω : ℤˣ) :=
    (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z ω q))).map
      nativeCenteredKineticPositions
  let Ut (L : ℝ) (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :=
    if h : 1 ≤ t*L then U f hf β width ⟨t*L,h⟩ r else 0
  let Kt (L : ℝ) (w : ℤˣ) := if 1 ≤ t*L then μ L w else 0
  let A (L : ℝ) := nativeCenteredZeroMeasure z γ (Ut L) (Kt L)
  let V := nativeCenteredZeroMeasure z γ (fun f hf β r => Uplane f hf β width r) μplane
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have htL : Tendsto (fun L : ℝ => t*L) atTop atTop := tendsto_id.const_mul_atTop ht
  have hAu (L : ℝ) (h : 1 ≤ t*L) :
      A L = nativeCenteredZeroMeasure z γ (fun f hf β r => U f hf β width ⟨t*L,h⟩ r) (μ L) := by
    simp only [A, Ut, Kt, dite_eq_left h, ite_eq_left h]
  have hA (L : ℝ) (l : NativeCenteredZeroIndex) : IsFiniteMeasure (A L l).variation := by
    by_cases h : 1 ≤ t*L
    · have hL := pos_of_mul_pos_right (zero_lt_one.trans_le h) ht.le
      have hm := (((hU i g hgU).2 L hL h).2.2.2.2 hρBig).1
      change (∑' l, ENNReal.ofReal ((24*ρ)^(nativeCenteredZeroDegree l)) *
        (nativeCenteredZeroMeasure z γ (fun f hf β r => U f hf β width ⟨t*L,h⟩ r) (μ L) l).variation univ) ≤
        ENNReal.ofReal (C * ‖g‖) at hm
      rw [← hAu L h] at hm
      have hl := (ENNReal.le_tsum
        (f := fun l => ENNReal.ofReal ((24*ρ)^(nativeCenteredZeroDegree l)) * (A L l).variation univ) l)
        |>.trans hm
      have hweight : 1 ≤ ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hρBig)
      exact ⟨((le_mul_of_one_le_left' hweight).trans hl).trans_lt ENNReal.ofReal_lt_top⟩
    · have he : A L l = 0 := by
        cases l <;> simp only [A, Ut, Kt, nativeCenteredZeroMeasure, dite_eq_right h, ite_eq_right h,
          smul_zero] <;> rfl
      rw [he, VectorMeasure.variation_zero]
      infer_instance
  have hlim (l : NativeCenteredZeroIndex) :
      Tendsto (fun L => VectorMeasure.etvDist (A L l) (V l)) atTop (𝓝 0) := by
    refine tendsto_centeredZeroMeasure_of_orders z γ Ut _ Kt μplane (fun f hf β r => ?_) (fun w => ?_) l
    · exact tendsto_c3_side_variation t ht (fun T => U f hf β width T r) (Uplane f hf β width r)
        (fun ε hε => (hPlane f hf β r ε hε).mono fun T hT => hT width)
    · refine (((hU i g hgU).1 w).2.comp htL).congr' ?_
      filter_upwards [htL.eventually_ge_atTop 1] with L hL
      simp only [Kt, ite_eq_left hL, Function.comp_apply, μ]
      rfl
  have hV (l : NativeCenteredZeroIndex) : IsFiniteMeasure (V l).variation :=
    centeredMeasure_limit_finite (fun L => A L l) (V l) (fun L => hA L l) (hlim l)
  have hWeight (l : NativeCenteredZeroIndex) : ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) ≤
      ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (zero_le_one.trans hρ) hρle _)
  have hMass (L : ℝ) (h : 1 ≤ t*L) :
      (∑' l, ENNReal.ofReal (ρ^nativeCenteredZeroDegree l) * (A L l).variation univ) ≤
        ENNReal.ofReal (C*‖g‖) := by
    have hL := pos_of_mul_pos_right (zero_lt_one.trans_le h) ht.le
    have hv := (((hU i g hgU).2 L hL h).2.2.2.2 hρBig).1
    rw [hAu L h]
    exact (ENNReal.tsum_le_tsum fun l => mul_le_mul' (hWeight l) le_rfl).trans hv
  refine ⟨A,V,hA,hV,hlim,?_,?_⟩
  · intro L hL hSide
    have h := ((hU i g hgU).2 L hL hSide).2.2.2.2 hρBig
    refine ⟨hMass L hSide, ?_⟩
    simpa only [hAu L hSide] using h.2
  · intro L hSide l
    have hL := pos_of_mul_pos_right (zero_lt_one.trans_le hSide) ht.le
    let g₀ : ℂ := (2*δ : ℝ)
    let z₀ := nativeStepRatio D g₀ 0
    let γ₀ := g₀ / (Q.discriminant : ℂ)
    let U₀ := Ut L
    let K₀ := nativeCenteredC3KineticCoefficient Q t (t*L) 0 z₀ a
    have hn : ‖g₀‖ = 2*δ := Complex.norm_of_nonneg (by positivity)
    have hg₀U : ‖g₀‖ < d := hn ▸ hδU
    have hg₀Z : ‖g₀‖ < dz := hn ▸ hδZ
    have hDisc : (Q.discriminant : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr Q.discriminant_pos'.ne'
    have hg₀ : g₀ ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
    have hγ₀ : γ₀ ≠ 0 := div_ne_zero hg₀ hDisc
    have hγ : ‖γ‖ ≤ ‖γ₀‖/2 := by
      simp only [γ, γ₀, norm_div, hn]
      have he : 2*δ / ‖(Q.discriminant : ℂ)‖ / 2 = δ / ‖(Q.discriminant : ℂ)‖ := by ring
      rw [he]
      exact div_le_div_of_nonneg_right hg.le (norm_nonneg _)
    have hfactor : C * ‖g₀‖ * (‖γ‖/‖γ₀‖) = C*‖g‖ := by
      simp only [γ, γ₀, norm_div]
      rw [div_div_div_cancel_right₀ (norm_ne_zero_iff.mpr hDisc)]
      field_simp [norm_ne_zero_iff.mpr hg₀]
    letI positive : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hSide⟩
    have h₀sum : (∑' l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
        ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ l).variation)) ≤ ENNReal.ofReal (C*‖g₀‖) := by
      simpa only [U₀, Ut, dite_eq_left hSide, z₀, γ₀, K₀] using
        (nativeCenteredZeroMeasure_steinerMass_le (t*L) κ z₀ γ₀
          (fun f hf β r => U f hf β width ⟨t*L,hSide⟩ r) K₀ (24*ρ)).trans
            (((hU i g₀ hg₀U).2 L hL hSide).2.2.1)
    have h₀ (k : NativeCenteredZeroIndex) :
        ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree k) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
            ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ k).variation) ≤ ENNReal.ofReal (C*‖g₀‖) :=
      (ENNReal.le_tsum (f := fun l => ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x
        ∂(nativeCenteredZeroMeasure z₀ γ₀ U₀ K₀ l).variation)) k).trans h₀sum
    have hAsum : (∑' l, ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
      (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A L l).variation)) ≤ ENNReal.ofReal (C*‖g‖) := by
      rw [hAu L hSide]
      exact (nativeCenteredZeroMeasure_steinerMass_le (t*L) κ z γ
        (fun f hf β r => U f hf β width ⟨t*L,hSide⟩ r) (μ L) (24*ρ)).trans
          (((hU i g hgU).2 L hL hSide).2.2.1)
    have h (k : NativeCenteredZeroIndex) :
        ENNReal.ofReal (ρ^nativeCenteredZeroDegree k) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A L k).variation) ≤
            ENNReal.ofReal (C*‖g₀‖*(‖γ‖/‖γ₀‖)) := by
      rw [hfactor]
      exact (mul_le_mul' (hWeight k) le_rfl).trans ((ENNReal.le_tsum
        (f := fun l => ENNReal.ofReal ((24*ρ)^nativeCenteredZeroDegree l) *
          (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(A L l).variation)) k).trans hAsum)
    have he := nativeCenteredZeroMeasure_weightedEnvelope_of_comparison
      (hGuard i g hgZ).2.1 (hGuard i g₀ hg₀Z).2.1 hγ₀ hγ U₀ (Kt L) K₀
      (t*L) κ ρ (C*‖g₀‖) (zero_le_one.trans hρ) (by positivity) h₀ h l
    rw [hfactor] at he
    exact he

end TiltedIsing.Impl.Reference.Packet7R1
