-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardSpatialDecay
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference GMT20Parameters

/-- The order-zero endpoint normalization is independent of the
period. The area prefactor cancels against the rescaled test area. -/
theorem wardWordFactor_zero_eq_canonical
    (D : AdaptedInfraredCutoffData) (g L : ℝ) (hL : L ≠ 0) {m : ℕ} (ω : Fin m → ℤˣ) :
    let s := packet7InitialRadius D / 2
    wordFactor D g L ω 0 =
      (∏ i, (s : ℂ) / ((s : ℂ)^2 * ((packet7C3Parameters D).sqrtDisc : ℂ) *
        packet7C3WardInitialDensity D g (ω i))) * (m.factorial : ℂ) := by
  intro s
  unfold wordFactor
  simp only [pow_zero, one_mul, Complex.ofReal_mul, mul_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hn : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL)
  let a : ℂ := s
  let b : ℂ := (packet7C3Parameters D).sqrtDisc
  let d : ℂ := packet7C3WardInitialDensity D g (ω i)
  change a*(L : ℂ)^2 / (b*(a^2*(L : ℂ)^2)*d) = a/(a^2*b*d)
  rw [show b*(a^2*(L : ℂ)^2)*d = (a^2*b*d)*(L : ℂ)^2 by ring]
  rw [mul_div_mul_right _ _ hn]

/-- Uniform unweighted test norms supply the endpoint budgets with the
native density normalization. Both test constants precede the period. -/
theorem wardTerminal_profileMass_of_uniformSpatialNorms
    (D : AdaptedInfraredCutoffData) (g : ℝ) (ω : Fin 2 → ℤˣ)
    (f : Fin 2 → Ici (1 : ℝ) → (ℤ × ℤ) → ℂ) (B : Fin 2 → ℝ) (P : ℝ) :
    let s := packet7InitialRadius D/2
    (∀ᶠ L : Ici (1 : ℝ) in atTop, ∃ S : Fin 2 → Finset (ℤ × ℤ),
      letI : Fact (0 < s*L.val) := ⟨mul_pos (packet7C3_selectedTopCarrier D).1 (zero_lt_one.trans_le L.property)⟩
      let J i := packet7C3WardSpatialProfile (s*L.val) (S i) (f i L)
      (∀ i p, p ∉ S i → f i L p = 0) ∧
      (∀ i, (∫⁻ z, ‖J i z‖ₑ) ≤ ENNReal.ofReal (B i)) ∧
      (∀ z, ‖J 1 z‖ₑ ≤ ENNReal.ofReal P)) →
    ∃ (A : ℝ) (C : Fin 2 → ℝ), 0 ≤ A ∧ (∀ i, 0 ≤ C i) ∧
      ∀ᶠ L : Ici (1 : ℝ) in atTop, ∃ S : Fin 2 → Finset (ℤ × ℤ),
        letI : Fact (0 < s*L.val) := ⟨mul_pos (packet7C3_selectedTopCarrier D).1 (zero_lt_one.trans_le L.property)⟩
        let J i := packet7C3WardSpatialProfile (s*L.val) (S i) (f i L)
        (∀ i p, p ∉ S i → f i L p = 0) ∧
        (∀ i, ‖wordFactor D g L.val (fun _ : Fin 1 => ω i) 0‖ₑ *
          (∫⁻ z, ‖J i z‖ₑ) ≤ ENNReal.ofReal (C i)) ∧
        (∃ Q : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ Q) ∧
          ‖wordFactor D g L.val ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ)*Q) ≤ ENNReal.ofReal A) := by
  intro s hNorm
  let a := ‖wordFactor D g 1 ω 0‖ₑ * (ENNReal.ofReal (B 0)*ENNReal.ofReal P)
  let b (i : Fin 2) := ‖wordFactor D g 1 (fun _ : Fin 1 => ω i) 0‖ₑ * ENNReal.ofReal (B i)
  have ha : a ≠ ⊤ := ENNReal.mul_ne_top enorm_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hb (i : Fin 2) : b i ≠ ⊤ := ENNReal.mul_ne_top enorm_ne_top ENNReal.ofReal_ne_top
  refine ⟨a.toReal, fun i => (b i).toReal, ENNReal.toReal_nonneg, fun _ => ENNReal.toReal_nonneg, ?_⟩
  filter_upwards [hNorm] with L hL
  obtain ⟨S, hS, hB, hP⟩ := hL
  have he {m : ℕ} (w : Fin m → ℤˣ) : wordFactor D g L.val w 0 = wordFactor D g 1 w 0 :=
    (wardWordFactor_zero_eq_canonical D g L.val (zero_lt_one.trans_le L.property).ne' w).trans
      (wardWordFactor_zero_eq_canonical D g 1 one_ne_zero w).symm
  refine ⟨S, hS, fun i => ?_, ⟨ENNReal.ofReal P, hP, ?_⟩⟩
  · rw [he, ENNReal.ofReal_toReal (hb i)]
    exact mul_le_mul' le_rfl (hB i)
  · rw [he, ENNReal.ofReal_toReal ha]
    exact mul_le_mul' le_rfl (mul_le_mul' (hB 0) le_rfl)

end TiltedIsing.Impl.RG.Weak51.WardMerger
