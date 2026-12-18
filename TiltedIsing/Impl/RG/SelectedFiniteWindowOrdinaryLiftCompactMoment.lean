-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryProjectedMoment

/-! # One physical-period tail for all ordinary seed moments -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

/-- On the cutoff-first period tail, every even positive-field ordinary
lift obeys a second-moment bound at a prescribed degree weight. The
doubled native degree weight pays for the minimizing-tree diameter
factor. The remaining width and field conversion factors are explicit. -/
theorem finiteWindow_ordinaryLiftMoment_tail_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ γ > 0, ∃ C > 0,
      ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ K →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ (r f : ℕ), 0 < r → 2 ≤ f → Even f →
          ∀ (β : Fin f → Bool × Bool) (o i j : Slots f 0),
          let s := packet7InitialRadius D / 2
          let b := (packet7C3Parameters D).sqrtDisc
          let d := (-(s / b)) ^ ((4*r-f)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))
          let μ := (lift ⟨D,L,hL,N⟩ r Fin.elim0 β o).plane
          ENNReal.ofReal (a^f * γ^r) * (∫⁻ x, ENNReal.ofReal (‖x i - x j‖^2) ∂μ.variation) ≤
            ENNReal.ofReal (C * (max 1 s⁻¹)^2) * ‖d‖ₑ := by
  obtain ⟨κ,hκ,γ,hγ,C,hC,H⟩ :=
    finiteWindow_ordinarySeedMass_tail_on_compact K hK hpos (2*a) (by positivity)
  let c := 384 / (Real.log 2)^4
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨γ,hγ,c*C,mul_pos hc hC,?_⟩
  intro D hWidth
  filter_upwards [H D hWidth, eventually_ge_atTop (1 : ℝ)] with L hL hLarge
  intro hLp
  filter_upwards [hL hLp] with N hSeed r f hr hf he β o i j
  intro s b d μ
  have hs : 0 < s := hpos hWidth
  letI : Fact (0 < L) := ⟨hLp⟩
  letI : Fact (0 < s*L) := ⟨mul_pos hs hLp⟩
  let w : Window := ⟨D,L,hLp,N⟩
  let e := ENNReal.ofReal ((2*a)^f * γ^r)
  let M := ENNReal.ofReal ((max 1 s⁻¹)^2) * (‖d‖ₑ * ENNReal.ofReal C)
  have he₀ : e ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (2*a)^f * γ^r)).ne'
  have heT : e ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBudget (l : Slots f 0) :
      (∫⁻ x, referenceUV_torusSteinerWeight L 0 x
        ∂(lift w r Fin.elim0 β l).torus.variation) ≤ M / e := by
    let ν := (lift w r Fin.elim0 β l).torus
    have hPull := finiteWindow_torusDiameterMass_le_of_dilation L s κ hLp hs hκ.le l ν
    apply (ENNReal.le_div_iff_mul_le (Or.inl he₀) (Or.inl heT)).mpr
    rw [mul_comm]
    refine (mul_le_mul' le_rfl hPull).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul' le_rfl (hSeed r f hr hf he β l)
  have hMoment := finiteWindowLift_displacementSq_le_of_projectedTorusMass
    w r hLarge he Fin.elim0 β o i j (M/e) hBudget
  simp only [Nat.cast_zero,add_zero] at hMoment
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hExp := Real.pow_div_factorial_le_exp (x := (f : ℝ) * Real.log 2) (by positivity) 4
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ)), mul_pow] at hExp
  norm_num at hExp
  have hPoly : (4 * (f : ℝ)^2)^2 ≤ c * 2^f := by
    have hPow := (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp hExp
    dsimp only [c]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (pow_pos hLog 4)).mpr
    calc
      (4 * (f : ℝ)^2)^2 * Real.log 2^4 =
          16 * ((f : ℝ)^4 * Real.log 2^4) := by ring
      _ ≤ _ := by linarith
  have hCoeff : ENNReal.ofReal (a^f * γ^r) * ENNReal.ofReal ((4 * (f : ℝ)^2)^2) ≤
      ENNReal.ofReal c * e := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc.le]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (a^f * γ^r) * (c * 2^f) := mul_le_mul_of_nonneg_left hPoly (by positivity)
      _ = _ := by rw [mul_pow]; ring
  calc
    _ ≤ (ENNReal.ofReal (a^f * γ^r) * ENNReal.ofReal ((4 * (f : ℝ)^2)^2)) * (M/e) :=
      (mul_le_mul' le_rfl hMoment).trans_eq (mul_assoc _ _ _).symm
    _ ≤ (ENNReal.ofReal c * e) * (M/e) := mul_le_mul' hCoeff le_rfl
    _ = _ := by
      rw [mul_assoc, mul_comm e, ENNReal.div_mul_cancel he₀ heT]
      unfold M
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ c*C), ENNReal.ofReal_mul hc.le]
      ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
