-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic

/-! # Choosing the numerical reserves of the transported C.3 induction -/

public section

open scoped ENNReal NNReal Topology

namespace TiltedIsing.Impl.Reference

/-- The total dimensionless cap is chosen before either fugacity.
One quarter of it is reserved for the incoming irrelevant mass. -/
theorem nativeUVC3Top_chooseScaleCap (C : ℝ) (hC : 0 ≤ C) :
    ∃ N > (0 : ℝ),
      let lam := ENNReal.ofReal (C/1000)
      lam*ENNReal.ofReal N ≤ 1/64 ∧
      (5/8 : ℝ≥0∞)*ENNReal.ofReal (N/4) + 2*lam*(ENNReal.ofReal N)^2 ≤ ENNReal.ofReal (N/4) := by
  let l := C/1000
  have hl : 0 ≤ l := by positivity
  let N := (64*(1+l))⁻¹
  have hN : 0 < N := by unfold N; positivity
  have hsmall : l*N ≤ 1/64 := by
    unfold N
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity : 0 < 64*(1+l))]
    linarith
  refine ⟨N,hN,?_⟩
  change ENNReal.ofReal l*ENNReal.ofReal N ≤ 1/64 ∧ _
  have hq : 0 ≤ N/4 := by positivity
  constructor
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simpa [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_ofReal, hl, hN.le] using hsmall
  · apply (ENNReal.toReal_le_toReal (by finiteness) ENNReal.ofReal_ne_top).mp
    have hstep : (5/8)*(N/4)+2*l*N^2 ≤ N/4 := by
      nlinarith [mul_le_mul_of_nonneg_right hsmall hN.le]
    change ((5/8 : ℝ≥0∞)*ENNReal.ofReal (N/4) + 2*ENNReal.ofReal l*(ENNReal.ofReal N)^2).toReal ≤ _
    simpa (disch := first | assumption | finiteness) [ENNReal.toReal_mul, ENNReal.toReal_div,
      ENNReal.toReal_add, ENNReal.toReal_pow, ENNReal.toReal_ofReal, hl, hN.le, hq] using hstep

/-- With the source radius already fixed, the smoothed scalar reserve
and marginal costs meet the absolute induction budgets for all couplings
in a sufficiently small interval. -/
theorem nativeUVC3Top_chooseScaleCouplingRadius
    (C C₀ V B P N ε ρ : ℝ) (bare : ℝ≥0)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hV : 0 ≤ V) (hB : 0 ≤ B) (hP : 0 ≤ P)
    (hN : 0 < N) (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ η > (0 : ℝ), ∀ γ : ℝ, 0 ≤ γ → γ ≤ η →
      let G := ENNReal.ofReal γ
      let cap := ENNReal.ofReal N
      let gap := ENNReal.ofReal (N/4)
      let lam := ENNReal.ofReal (C/1000)
      let T := ENNReal.ofReal P+ENNReal.ofReal (ρ⁻¹^4)*((1/32 : ℝ≥0∞)*cap+lam*cap^2/2)
      let Y := 2*(ENNReal.ofReal B+G*((576*ENNReal.ofReal C₀*ENNReal.ofReal V)*T))
      let R := 2*G*((1024*ENNReal.ofReal C₀)*(ENNReal.ofReal (ρ^3/ε^2))⁻¹*gap+128*bare*Y)
      let Q := G*((4*ENNReal.ofReal C₀*(ENNReal.ofReal ρ ^ 2)⁻¹)*gap +
        ENNReal.ofReal (ε⁻¹^4)*(256*ENNReal.ofReal V*(R*(bare+R)+bare*R)))
      G*128*Y ≤ 1/2 ∧ gap+gap+Q+ENNReal.ofReal (ρ*ε⁻¹^2)*R ≤ cap := by
  let t := P+ρ⁻¹^4*((1/32)*N+(C/1000)*N^2/2)
  let y (γ : ℝ) := 2*(B+γ*((576*C₀*V)*t))
  let r (γ : ℝ) := 2*γ*((1024*C₀)*(ρ^3/ε^2)⁻¹*(N/4)+128*(bare : ℝ)*y γ)
  let q (γ : ℝ) := γ*((4*C₀*(ρ^2)⁻¹)*(N/4)+
    ε⁻¹^4*(256*V*(r γ*((bare : ℝ)+r γ)+(bare : ℝ)*r γ)))
  let f (γ : ℝ) := γ*128*y γ
  let g (γ : ℝ) := N/4+N/4+q γ+(ρ*ε⁻¹^2)*r γ
  have hf : Continuous f := by unfold f y; fun_prop
  have hg : Continuous g := by unfold g q r y; fun_prop
  have hf₀ : f 0 < 1/2 := by norm_num [f]
  have hg₀ : g 0 < N := by unfold g q r; simp; linarith
  obtain ⟨η,hη,H⟩ := Metric.eventually_nhds_iff.mp
    ((hf.continuousAt.eventually_lt continuousAt_const hf₀).and
      (hg.continuousAt.eventually_lt continuousAt_const hg₀))
  refine ⟨η/2,half_pos hη,?_⟩
  intro γ hγ hγη G cap gap lam T Y R Q
  have hdist : dist γ 0 < η := by rw [Real.dist_0_eq_abs, abs_of_nonneg hγ]; linarith
  obtain ⟨hfγ,hgγ⟩ := H hdist
  have hquot : 0 < ρ^3/ε^2 := by positivity
  have hφquot : ENNReal.ofReal (ρ^3/ε^2) ≠ 0 := fun he => (ENNReal.ofReal_eq_zero.mp he).not_gt hquot
  have hφρ : ENNReal.ofReal ρ ≠ 0 := fun he => (ENNReal.ofReal_eq_zero.mp he).not_gt hρ
  have hquad : 0 ≤ N/4 := by positivity
  have hY : Y.toReal = y γ := by
    unfold Y G T lam cap y t
    simp (disch := first | assumption | positivity | finiteness) [
      ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofReal]
  have hR : R.toReal = r γ := by
    unfold R G gap r
    simp (disch := first | assumption | positivity | finiteness) [
      ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal, hY]
  have hYfin : Y ≠ ⊤ := by unfold Y G T lam cap; finiteness
  have hRfin : R ≠ ⊤ := by
    unfold R G gap
    have hi := ENNReal.inv_ne_top.mpr hφquot
    finiteness
  have hρInv : (ENNReal.ofReal ρ ^ 2)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr (pow_ne_zero _ hφρ)
  have hεInv : (ENNReal.ofReal ε ^ 4)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr
    (pow_ne_zero _ (fun he => (ENNReal.ofReal_eq_zero.mp he).not_gt hε))
  have hQ : Q.toReal = q γ := by
    unfold Q G gap q
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp (disch := first | assumption | positivity | finiteness) [
      ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal, hR]
  have hQfin : Q ≠ ⊤ := by unfold Q G gap; finiteness
  constructor
  · apply (ENNReal.toReal_le_toReal (by unfold G; finiteness) (by finiteness)).mp
    simpa [f, G, ENNReal.toReal_mul, ENNReal.toReal_ofReal hγ, ENNReal.toReal_div, hY] using hfγ.le
  · apply (ENNReal.toReal_le_toReal (by unfold gap; finiteness) (by unfold cap; finiteness)).mp
    simpa (disch := first | assumption | positivity | finiteness) [
      g, cap, gap, ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_ofReal, hR, hQ] using hgγ.le

end TiltedIsing.Impl.Reference
