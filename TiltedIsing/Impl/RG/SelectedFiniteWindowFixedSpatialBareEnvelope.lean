-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryCompensatedEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowFixedSpatialLiftMass
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryJointBareEnvelope
import all TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliarySeedWordEnvelope
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Positive spatial price for the calibrated bare words -/

public section

open MeasureTheory Filter Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A positive spatial word price whose total tends linearly to zero with
the normalized coupling, with the constant fixed over the compact widths.
The spatial exponent precedes the degree weight, and the price covers
the whole cutoff-first tail and all auxiliary periods. -/
theorem finiteWindow_auxiliaryPositiveWord_steinerEnvelope_withSpatialReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∀ A : ℝ, 0 < A → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D/2 ∈ K →
        ∀ g : ℝ, ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < δ →
        ∃ E : ℕ → ℕ → ℝ≥0∞,
          (∑' k : ℕ, (16 : ℝ≥0∞)^(k+1) * ∑' n, E k n) ≤
            ENNReal.ofReal (C * ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖) ∧
          ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            ∀ (T : ℝ) [Fact (0 < T)] (z : ℂ), ‖(1+z)⁻¹‖ ≤ 2 →
              ∀ (q : Σ k : ℕ, ℕ × (Fin (2*(k+1)) → Bool × Bool)),
              let w : Window := ⟨D,L,hL,N⟩
              ENNReal.ofReal (A^(2*(q.1+1))) *
                (∫⁻ y, referenceUV_torusSteinerWeight T κ y
                  ∂(auxiliaryCompensatedMeasure w g T z (.inl q)).variation) ≤ E q.1 q.2.1 := by
  obtain ⟨κ,hκ,Hlift⟩ := finiteWindow_ordinaryLiftSteinerMass_withSpatialReserve_on_compact K hK hpos
  refine ⟨κ,hκ,?_⟩
  intro A hA
  let a := 8*A
  obtain ⟨γ,hγ,B,hB,H⟩ := Hlift a (by dsimp [a]; positivity)
  let G (k : ℕ) := B * (1/2 : ℝ)^(k+1)
  have hG (k : ℕ) : 0 ≤ G k := by unfold G; positivity
  have hGS : Summable G := by
    have hg : Summable (fun k : ℕ => (1/2 : ℝ)^k) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    simpa only [G, pow_succ, mul_assoc, mul_comm, mul_left_comm] using
      hg.mul_left (B*(1/2 : ℝ))
  let C := 2*(∑' k, G k)/γ + 1
  have hGsum : 0 ≤ ∑' k, G k := tsum_nonneg hG
  have hC : 0 < C := by
    unfold C
    linarith only [div_nonneg (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hGsum) hγ.le]
  refine ⟨γ/2,C,by positivity,hC,?_⟩
  intro D hWidth g hg
  let s := packet7InitialRadius D/2
  let b := (packet7C3Parameters D).sqrtDisc
  have hs : 0 < s := hpos hWidth
  have hb : 0 < b := (packet7C3Parameters D).sqrtDisc_pos
  let x := ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ / γ
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1/2 := (div_le_iff₀ hγ).2 (by linarith only [hg])
  let q : ℝ := 1/32
  let E (k n : ℕ) := ENNReal.ofReal (B * q^(k+1) * x^(n+1))
  have hE (k n : ℕ) : (16 : ℝ≥0∞)^(k+1)*E k n =
      ENNReal.ofReal (G k) * ENNReal.ofReal (x^(n+1)) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 16)]
    unfold E G
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (hG k)]
    congr 1
    unfold G
    rw [show (1/2 : ℝ) = 16*q from by norm_num [q],mul_pow]
    ring
  refine ⟨E,?_,?_⟩
  · have hOuter (k : ℕ) : (16 : ℝ≥0∞)^(k+1) * (∑' n, E k n) =
        ENNReal.ofReal (G k) * ∑' n : ℕ, ENNReal.ofReal (x^(n+1)) := by
      simp only [← ENNReal.tsum_mul_left, hE]
    have hxsum : (∑' n : ℕ, ENNReal.ofReal (x^(n+1))) ≤ ENNReal.ofReal (2*x) := by
      calc
        _ ≤ ∑' n : ℕ, ENNReal.ofReal x * (2⁻¹ : ℝ≥0∞)^n := by
          refine ENNReal.tsum_le_tsum fun n => ?_
          rw [pow_succ', ENNReal.ofReal_mul hx, ENNReal.ofReal_pow hx]
          apply mul_le_mul' le_rfl
          apply pow_le_pow_left'
          simpa using ENNReal.ofReal_le_ofReal hx'
        _ = _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm,
            ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    simp only [hOuter, ENNReal.tsum_mul_right]
    refine (mul_le_mul' le_rfl hxsum).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hG hGS, ← ENNReal.ofReal_mul (tsum_nonneg hG)]
    apply ENNReal.ofReal_le_ofReal
    unfold C x
    rw [add_mul,one_mul]
    have he : (∑' k, G k) * (2 * (‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ / γ)) =
        (2*(∑' k, G k)/γ)*‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ := by ring
    exact he.le.trans (le_add_of_nonneg_right (norm_nonneg _))
  · filter_upwards [H D hWidth] with L hL
    intro hLp
    filter_upwards [hL hLp] with N hN T hT z hz w
    obtain ⟨k,n,β⟩ := w
    let o : Slots (2*(k+1)) 0 := .inl ⟨0,by omega⟩
    let U := (lift ⟨D,L,hLp,N⟩ (n+1) Fin.elim0 β o).plane.map (fun y => s • y)
    let p := a^(2*(k+1)) * (s/b)^(k+1) * (γ*b^2)^(n+1)
    let t := s⁻¹^2 * q^(k+1) * x^(n+1)
    have hRatio : x * (γ*b^2) = ‖(g : ℂ)‖ := by
      unfold x
      rw [norm_div,show ‖((packet7C3Parameters D).discriminant : ℂ)‖ = b^2 from
        (Complex.norm_of_nonneg (packet7C3Parameters D).discriminant_pos.le).trans
          (packet7C3Parameters D).sqrtDisc_sq.symm]
      change ‖(g : ℂ)‖ / b^2 / γ * (γ*b^2) = _
      field_simp
    have hScale :
        A^(2*(k+1)) * ((s/b)^(k+1)*s⁻¹^2*‖(1+z)⁻¹‖^(k+1)*‖(g : ℂ)‖^(n+1)) ≤ t*p := by
      calc
        _ ≤ A^(2*(k+1)) * ((s/b)^(k+1)*s⁻¹^2*2^(k+1)*‖(g : ℂ)‖^(n+1)) := by
          gcongr
        _ = t*p := by
          unfold t p
          rw [← hRatio,pow_mul A,pow_mul a,mul_pow x]
          have hPrice := congrArg (fun y : ℝ => y^(k+1)) (show q*a^2 = 2*A^2 by
            unfold q a
            ring)
          simp only [mul_pow] at hPrice
          rw [show (A^2)^(k+1) * ((s/b)^(k+1)*s⁻¹^2*2^(k+1)*
            (x^(n+1)*(γ*b^2)^(n+1))) =
            ((s/b)^(k+1)*s⁻¹^2*(x^(n+1)*(γ*b^2)^(n+1))) *
              (2^(k+1)*(A^2)^(k+1)) by ring, ← hPrice]
          ring
    change ENNReal.ofReal (A^(2*(k+1))) *
      (∫⁻ y, referenceUV_torusSteinerWeight T κ y
        ∂(auxiliaryPositiveBareWordFactor D g z k n β • U).variation) ≤ E k n
    rw [VectorMeasure.variation_smul,lintegral_smul_measure,ENNReal.smul_def,smul_eq_mul,
      ← enorm_eq_nnnorm,← ofReal_norm,auxiliaryPositiveBareWordFactor_norm,
      ← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
    refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hScale) le_rfl).trans ?_
    have hSeed := hN (n+1) (k+1) (Nat.succ_pos _) (Nat.succ_pos _) β o T
    change ENNReal.ofReal p * (∫⁻ y, referenceUV_torusSteinerWeight T κ y ∂U.variation) ≤
      ENNReal.ofReal B * ENNReal.ofReal (s^2) at hSeed
    rw [ENNReal.ofReal_mul (by unfold t; positivity),mul_assoc]
    refine (mul_le_mul' le_rfl hSeed).trans_eq ?_
    rw [← ENNReal.ofReal_mul hB.le, ← ENNReal.ofReal_mul (by unfold t; positivity)]
    congr 1
    unfold t
    field_simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
