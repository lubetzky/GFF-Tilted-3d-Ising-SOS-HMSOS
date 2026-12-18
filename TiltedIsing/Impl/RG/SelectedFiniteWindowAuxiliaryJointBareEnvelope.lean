-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryBareIteratedPeriod
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryTupleKineticBound
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedWordEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowLiftPlanarFinite
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import TiltedIsing.Impl.RG.CoefficientRgSourceFlowGrowth

/-! # Common normalized positive bare word-tuple envelopes -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The scalar of one ordered positive bare seed word in the
prepared incoming units. It includes the signed probe calibration
and the one incoming field divisor. -/
@[expose] noncomputable def auxiliaryPositiveBareWordFactor
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ) (k p : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool) : ℂ :=
  let s := packet7InitialRadius D/2
  let b := (packet7C3Parameters D).sqrtDisc
  let a : ℂ := (Real.sqrt (s^3*b) : ℂ)⁻¹
  ((s : ℂ)^2)⁻¹ *
    (∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹))⁻¹ *
    ((1+z)⁻¹)^(k+1) * (g : ℂ)^(p+1)

private theorem auxiliaryPositiveBareWordFactor_norm
    (D : AdaptedInfraredCutoffData) (g : ℝ) (z : ℂ) (k p : ℕ)
    (β : Fin (2*(k+1)) → Bool × Bool) :
    let s := packet7InitialRadius D/2
    let b := (packet7C3Parameters D).sqrtDisc
    ‖auxiliaryPositiveBareWordFactor D g z k p β‖ =
      (s/b)^(k+1) * s⁻¹^2 * ‖(1+z)⁻¹‖^(k+1) * ‖(g : ℂ)‖^(p+1) := by
  intro s b
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hb : 0 < b := (packet7C3Parameters D).sqrtDisc_pos
  let a : ℂ := (Real.sqrt (s^3*b) : ℂ)⁻¹
  have hβ (i) : ‖if (β i).2 then -a⁻¹ else a⁻¹‖ = Real.sqrt (s^3*b) := by
    by_cases hi : (β i).2
    all_goals
      simp only [hi, Bool.false_eq_true, if_true, if_false, norm_neg, a, inv_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change ‖((s : ℂ)^2)⁻¹ *
    (∏ i, ((s : ℂ)^2)⁻¹ * (if (β i).2 then -a⁻¹ else a⁻¹))⁻¹ *
    ((1+z)⁻¹)^(k+1) * (g : ℂ)^(p+1)‖ = _
  simp only [norm_mul, norm_inv (∏ _, _), norm_prod, norm_inv (((s : ℂ)^2)), norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hs.le, hβ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [pow_mul _ 2 (k+1), mul_pow, Real.sq_sqrt (by positivity)]
  have h : ((s^2)⁻¹^2 * (s^3*b))⁻¹ = s/b := by field_simp
  rw [show (((s^2)⁻¹^2 * (s^3*b))^(k+1))⁻¹ = (s/b)^(k+1) from by rw [← inv_pow, h]]
  rw [show (s^2)⁻¹ = s⁻¹^2 from by rw [inv_pow]]
  ring

/-- The actual calibrated positive bare word tuples at any fixed
connected order have a common summable envelope. It covers the physical
period and cutoff tail, every large auxiliary period, and all incoming
ratios on the guarded disc. -/
theorem selectedAuxiliaryPositiveBareTuples_commonEnvelope
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let J := Σ k : ℕ, ℕ × (Fin (2*(k+1)) → Bool × Bool)
      c/2 ∈ K → ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < δ →
      ∃ E : ∀ r : ℕ, (Fin (r+1) → J) → ℝ≥0∞,
        (∀ r, (∑' p, E r p) < ⊤) ∧
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ (B : {B : ℝ // 0 < B}) (z : ℂ), ‖z‖ ≤ 1/2 → 1 ≤ B.val →
            2*Real.pi/c ≤ B.val → ∀ (r : ℕ) (p : Fin (r+1) → J),
            let w : Window := ⟨D,L,hL,N⟩
            let f k := 2*((p k).1+1)
            let β k := (p k).2.2
            let o k : Slots (f k) 0 := .inl ⟨0,by dsimp [f]; omega⟩
            let U k := auxiliaryPositiveBareWordFactor D g z (p k).1 (p k).2.1 (β k) •
              ((lift w ((p k).2.1+1) Fin.elim0 (β k) (o k)).plane.map (fun x => (c/2) • x))
            ‖selectedAuxiliaryBareWordKineticRead D B z β U‖ₑ ≤ E r p := by
  classical
  obtain ⟨A,B,hA,hB,H⟩ := TwoRun.selectedAuxiliaryBareKineticTuple_enorm_le_atRatio P
  obtain ⟨δ,hδ,hSeed⟩ := finiteWindow_auxiliaryPositiveSeedWordEnvelope_on_compact K hK hpos A
    (zero_lt_one.trans_le hA)
  refine ⟨δ,hδ,?_⟩
  intro i g D c J hK' hg
  obtain ⟨M,hSum,hMajor⟩ := hSeed D hK' g hg
  let m (p : J) := M p.1 p.2.1
  let E (r : ℕ) (p : Fin (r+1) → J) :=
    ENNReal.ofReal (packet7C3Parameters D).sqrtDisc * ENNReal.ofReal (B^r) * ∏ k, m (p k)
  have hMj : (∑' p, m p) < ⊤ := by
    refine lt_of_le_of_lt ?_ hSum
    rw [ENNReal.tsum_sigma']
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [ENNReal.tsum_prod']
    simp only [m, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    norm_num only [Nat.reduceMul, Nat.cast_ofNat]
    rw [pow_mul, show (4 : ℝ≥0∞)^2 = 16 by norm_num, ENNReal.tsum_mul_left]
  refine ⟨E, fun r => ?_, ?_⟩
  · rw [show (fun p => E r p) = fun p => ENNReal.ofReal (packet7C3Parameters D).sqrtDisc *
          ENNReal.ofReal (B^r) * ∏ k, m (p k) from rfl,
      ENNReal.tsum_mul_left, tsum_pi_product]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      (ENNReal.prod_lt_top fun _ _ => hMj)
  · filter_upwards [hMajor,eventually_ge_atTop (1 : ℝ)] with L hL' hLarge
    intro hL
    filter_upwards [hL' hL] with N hN V z hz hV hSize r p w f β o U
    let T := c/2*V.val
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) V.property⟩
    let W (k : Fin (r+1)) := (lift w ((p k).2.1+1) Fin.elim0 (β k) (o k)).plane
    let Q (k : Fin (r+1)) := W k |>.map (fun x => (c/2) • x)
    let d (k : Fin (r+1)) := auxiliaryPositiveBareWordFactor D g z (p k).1 (p k).2.1 (β k)
    letI : ∀ k, IsFiniteMeasure (W k).variation := fun k => ⟨by
      let : Nonempty (Slots (f k) 0) := ⟨o k⟩
      have hw := finiteWindowLift_planarSteinerMass_lt_top w ((p k).2.1+1) hLarge
        (even_two_mul _) 0 0 Fin.elim0 (β k) (o k)
      have h (x : Pos (f k) 0) : referencePlanar_steinerWeight 0 ((0 : ℝ) • x) = 1 := by
        simp [referencePlanar_steinerWeight, referenceUV_steinerTupleWeight, referenceUV_steinerWeight]
      simpa only [h, lintegral_one] using hw⟩
    letI : ∀ k, IsFiniteMeasure (Q k).variation := fun k =>
      isFiniteMeasure_of_le _ (VectorMeasure.variation_map_le (μ := W k))
    letI : ∀ k, IsFiniteMeasure (U k).variation := fun k => by
      change IsFiniteMeasure (d k • Q k).variation
      rw [VectorMeasure.variation_smul]
      infer_instance
    have hRow (k : Fin (r+1)) :
        ENNReal.ofReal (A^(f k)) *
          (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(U k).variation) ≤ m (p k) := by
      change ENNReal.ofReal (A^(f k)) *
        (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(d k • Q k).variation) ≤ _
      rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
        ← enorm_eq_nnnorm, ← ofReal_norm, show ‖d k‖ = _ from auxiliaryPositiveBareWordFactor_norm D g z
          (p k).1 (p k).2.1 (β k), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      simpa only [mul_assoc, f] using hN (p k).1 (p k).2.1 (β k) (o k) T z (((norm_inv_one_add_le z hz).trans (by linarith)))
    have hFin (k : Fin (r+1)) :
        (∫⁻ x, referenceUV_torusSteinerWeight T 0 x ∂(U k).variation) < ⊤ := by
      have hBound := (hRow k).trans_lt (lt_top_iff_ne_top.mpr
        (ENNReal.ne_top_of_tsum_ne_top hMj.ne (p k)))
      have hNonzero : ENNReal.ofReal (A^(f k)) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (zero_lt_one.trans_le hA) _)
      exact lt_top_iff_ne_top.mpr (fun he => by
        rw [he, ENNReal.mul_top hNonzero] at hBound
        exact (lt_irrefl _ hBound))
    exact (H i z V.val V.property hz hV hSize (fun k => even_two_mul _) β U hFin).trans
      (mul_le_mul' le_rfl (Finset.prod_le_prod' fun k _ => hRow k))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
