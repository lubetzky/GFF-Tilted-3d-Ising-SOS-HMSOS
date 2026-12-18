-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SharpTwoEdgeWardCarrier
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardTorusFourier
import Mathlib.Tactic

/-! # The base model's interaction (4.11) as a sum over modes

The base model writes GMT20 (4.11) in position space,
`V(ψ) = (λ/2) Σ_ω ∫_Λ dx ∫_Λ dy v_L(x - y) ψ⁺_{x,ω}ψ⁻_{x,ω}ψ⁺_{y,-ω}ψ⁻_{y,-ω}`, with the
Grassmann-valued integral taken coefficientwise (`algTorusIntegral₂`). This file evaluates it:
`interaction_eq_sum` writes `V(ψ)` as the finite sum over quadruples of active modes
`(n₁, n₂, n₃, n₄)` of `(λ/2) L⁻⁸ I(n) ψ̂⁺_{n₁,ω}ψ̂⁻_{n₂,ω}ψ̂⁺_{n₃,-ω}ψ̂⁻_{n₄,-ω}`, where
`I(n) = L² e^{-|ξ_{n₁-n₂}|²/4}` if `n₁ - n₂ + n₃ - n₄ = 0` and `0` otherwise
(`torusIntegral_periodizedPotential_modePhase`). The coefficientwise integral is linear on such
finite sums once the coefficient functions are integrable (`algTorusIntegral₂_sum_smul`); the
integrability is proved here (continuity on the compact box), which also settles the
well-posedness item W1 of the base model for the interaction integrand.
-/

@[expose] public section

open MeasureTheory Set Complex TiltedIsing.Impl.Grassmann
open scoped Real

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters)

/-! ### Linearity of the coefficientwise integral -/

theorem torusIntegral_const_mul (L : ℝ) (c : ℂ) (f : ℝ × ℝ → ℂ) :
    P.torusIntegral L (fun x => c * f x) = c * P.torusIntegral L f := by
  unfold torusIntegral; exact integral_const_mul c _

/-- The coefficientwise double integral of a finite sum `Σ_i f_i(x, y) • B_i` is
`Σ_i (∫∫ f_i) • B_i`, when the coefficient functions are integrable on the box. -/
theorem algTorusIntegral₂_sum_smul (L : ℝ) (N : ℤ) {ι : Type*} (S : Finset ι)
    (f : ι → ℝ × ℝ → ℝ × ℝ → ℂ) (B : ι → Algebra (P.dim L N))
    (hin : ∀ i ∈ S, ∀ u, IntegrableOn
      (fun u' => f i (P.chartInvTranspose u) (P.chartInvTranspose u')) (Icc 0 L ×ˢ Icc 0 L))
    (hout : ∀ i ∈ S, IntegrableOn
      (fun u => P.torusIntegral L (fun y => f i (P.chartInvTranspose u) y)) (Icc 0 L ×ˢ Icc 0 L)) :
    P.algTorusIntegral₂ L N (fun x y => ∑ i ∈ S, f i x y • B i) =
      ∑ i ∈ S, P.torusIntegral L (fun x => P.torusIntegral L (fun y => f i x y)) • B i := by
  apply (monomialBasis (P.dim L N)).repr.injective
  ext s
  rw [repr_algTorusIntegral₂]
  simp only [map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply,
    smul_eq_mul]
  set r : ι → ℂ := fun i => (monomialBasis (P.dim L N)).repr (B i) s
  have hinner : ∀ u, P.torusIntegral L (fun y => ∑ i ∈ S, f i (P.chartInvTranspose u) y * r i) =
      ∑ i ∈ S, P.torusIntegral L (fun y => f i (P.chartInvTranspose u) y) * r i := by
    intro u
    unfold torusIntegral
    rw [integral_finset_sum S (fun i hi => (hin i hi u).mul_const _)]
    exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _
  rw [torusIntegral, integral_congr_ae (Filter.Eventually.of_forall hinner),
    integral_finset_sum S (fun i hi => (hout i hi).mul_const _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_mul_const]
  rfl

/-! ### Expansion of the quartic integrand -/

/-- Four finite sums multiply to one sum over quadruples. -/
theorem sum_smul_mul_four {ι A : Type*} [Ring A] [Algebra ℂ A] (s : Finset ι)
    (c₁ c₂ c₃ c₄ : ι → ℂ) (X₁ X₂ X₃ X₄ : ι → A) :
    (∑ i ∈ s, c₁ i • X₁ i) * (∑ i ∈ s, c₂ i • X₂ i) * (∑ i ∈ s, c₃ i • X₃ i) *
        (∑ i ∈ s, c₄ i • X₄ i) =
      ∑ q ∈ s ×ˢ (s ×ˢ (s ×ˢ s)), (c₁ q.1 * c₂ q.2.1 * c₃ q.2.2.1 * c₄ q.2.2.2) •
        (X₁ q.1 * X₂ q.2.1 * X₃ q.2.2.1 * X₄ q.2.2.2) := by
  set S₂ := ∑ i ∈ s, c₂ i • X₂ i with hS₂
  set S₃ := ∑ i ∈ s, c₃ i • X₃ i with hS₃
  set S₄ := ∑ i ∈ s, c₄ i • X₄ i with hS₄
  simp only [Finset.sum_mul]
  simp only [hS₂, Finset.mul_sum, Finset.sum_mul]
  simp only [hS₃, Finset.mul_sum, Finset.sum_mul]
  simp only [hS₄, Finset.mul_sum]
  simp only [Finset.sum_product, smul_mul_smul_comm]

/-- GMT20 (4.7) as a sum of scaled generators. -/
theorem field_eq_sum (L : ℝ) (N : ℤ) (plus : Bool) (w : ℤˣ) (x : ℝ × ℝ) :
    P.field L N plus w x =
      ∑ n ∈ P.activeModes L N,
        (((L : ℂ) ^ 2)⁻¹ * P.modePhase L plus n x) • P.psiHat L N plus n w := by
  rw [field, Finset.smul_sum]
  exact Finset.sum_congr rfl fun n _ => smul_smul _ _ _

/-- The Gaussian weight `e^{-|ξ_a|²/4}`, `ξ_a = (2π/L)a`. -/
noncomputable def gaussianWeight (L : ℝ) (a : ℤ × ℤ) : ℂ :=
  cexp (-((2 * π / L * (a.1 : ℝ) : ℝ) : ℂ) ^ 2 / 4) *
    cexp (-((2 * π / L * (a.2 : ℝ) : ℝ) : ℂ) ^ 2 / 4)

/-- The value of the double integral for the quadruple `q = (n₁, n₂, n₃, n₄)`. -/
noncomputable def quarticModeIntegral (L : ℝ) (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : ℂ :=
  if q.1 - q.2.1 + (q.2.2.1 - q.2.2.2) = 0 then (L : ℂ) ^ 2 * gaussianWeight L (q.1 - q.2.1)
  else 0

/-- The Grassmann monomial `ψ̂⁺_{n₁,ω}ψ̂⁻_{n₂,ω}ψ̂⁺_{n₃,-ω}ψ̂⁻_{n₄,-ω}`. -/
noncomputable def quarticModeMonomial (L : ℝ) (N : ℤ) (w : ℤˣ)
    (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) : Algebra (P.dim L N) :=
  P.psiHat L N true q.1 w * P.psiHat L N false q.2.1 w * P.psiHat L N true q.2.2.1 (-w) *
    P.psiHat L N false q.2.2.2 (-w)

/-- The coefficient function of the quadruple `q` in the quartic integrand. -/
noncomputable def quarticModeCoefficient (L : ℝ)
    (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) (x y : ℝ × ℝ) : ℂ :=
  (P.periodizedPotential L (x - y) : ℂ) *
    ((((L : ℂ) ^ 2)⁻¹ * P.modePhase L true q.1 x) *
      (((L : ℂ) ^ 2)⁻¹ * P.modePhase L false q.2.1 x) *
      (((L : ℂ) ^ 2)⁻¹ * P.modePhase L true q.2.2.1 y) *
      (((L : ℂ) ^ 2)⁻¹ * P.modePhase L false q.2.2.2 y))

theorem quarticModeCoefficient_eq (L : ℝ) (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ))
    (x y : ℝ × ℝ) :
    P.quarticModeCoefficient L q x y = (((L : ℂ) ^ 2)⁻¹) ^ 4 *
      ((P.periodizedPotential L (x - y) : ℂ) *
        (P.modePhase L true q.1 x * P.modePhase L false q.2.1 x *
          (P.modePhase L true q.2.2.1 y * P.modePhase L false q.2.2.2 y))) := by
  unfold quarticModeCoefficient; ring

/-- The inner integral of a coefficient function, in closed form. -/
theorem torusIntegral_quarticModeCoefficient_inner {L : ℝ} (hL : 0 < L)
    (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) (u : ℝ × ℝ) :
    P.torusIntegral L (fun y => P.quarticModeCoefficient L q (P.chartInvTranspose u) y) =
      (((L : ℂ) ^ 2)⁻¹) ^ 4 * ((gaussianWeight L (q.2.2.1 - q.2.2.2)) *
        (circleCharacter L (q.1.1 - q.2.1.1 + (q.2.2.1.1 - q.2.2.2.1)) u.1 *
          circleCharacter L (q.1.2 - q.2.1.2 + (q.2.2.1.2 - q.2.2.2.2)) u.2)) := by
  simp_rw [quarticModeCoefficient_eq]
  rw [torusIntegral_const_mul, torusIntegral_periodizedPotential_modePhase_inner P hL]
  rfl

theorem torusIntegral_quarticModeCoefficient {L : ℝ} (hL : 0 < L)
    (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    P.torusIntegral L (fun x => P.torusIntegral L (fun y => P.quarticModeCoefficient L q x y)) =
      (((L : ℂ) ^ 2)⁻¹) ^ 4 * quarticModeIntegral L q := by
  simp_rw [quarticModeCoefficient_eq, torusIntegral_const_mul]
  rw [torusIntegral_periodizedPotential_modePhase P hL]
  rfl

theorem integrableOn_box_quarticModeCoefficient {L : ℝ} (hL : 0 < L)
    (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) (u : ℝ × ℝ) :
    IntegrableOn (fun u' => P.quarticModeCoefficient L q (P.chartInvTranspose u)
      (P.chartInvTranspose u')) (Icc 0 L ×ˢ Icc 0 L) := by
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (Continuous.continuousOn ?_)
  have hv : Continuous fun u' : ℝ × ℝ =>
      P.periodizedPotential L (P.chartInvTranspose u - P.chartInvTranspose u') := by
    have h := (P.continuous_periodizedPotential_chartInvTranspose hL.ne').comp
      (continuous_const.sub continuous_id : Continuous fun u' : ℝ × ℝ => u - u')
    refine h.congr fun u' => ?_
    simp only [Function.comp_apply, Pi.sub_apply]
    rw [chartInvTranspose_sub]
  have hm1 := P.continuous_modePhase L true q.2.2.1
  have hm2 := P.continuous_modePhase L false q.2.2.2
  have hc := P.continuous_chartInvTranspose
  unfold quarticModeCoefficient
  fun_prop

theorem integrableOn_box_torusIntegral_quarticModeCoefficient {L : ℝ} (hL : 0 < L)
    (q : (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)) :
    IntegrableOn (fun u => P.torusIntegral L
      (fun y => P.quarticModeCoefficient L q (P.chartInvTranspose u) y)) (Icc 0 L ×ˢ Icc 0 L) := by
  refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    (Continuous.continuousOn ?_)
  simp_rw [P.torusIntegral_quarticModeCoefficient_inner hL q]
  have h1 := circleCharacter_continuous L (q.1.1 - q.2.1.1 + (q.2.2.1.1 - q.2.2.2.1))
  have h2 := circleCharacter_continuous L (q.1.2 - q.2.1.2 + (q.2.2.1.2 - q.2.2.2.2))
  fun_prop

/-! ### The interaction as a mode sum -/

/-- **The interaction (4.11) as a finite mode sum.** -/
theorem interaction_eq_sum {L : ℝ} (hL : 0 < L) (N : ℤ) (lam : ℝ) :
    P.interaction L N lam = ((lam : ℂ) / 2) • ∑ w : ℤˣ,
      ∑ q ∈ P.activeModes L N ×ˢ (P.activeModes L N ×ˢ (P.activeModes L N ×ˢ P.activeModes L N)),
        ((((L : ℂ) ^ 2)⁻¹) ^ 4 * quarticModeIntegral L q) • P.quarticModeMonomial L N w q := by
  rw [interaction, interactionOf]
  refine congrArg (fun z => ((lam : ℂ) / 2) • z) (Finset.sum_congr rfl fun w _ => ?_)
  have hfun : (fun x y => ((P.periodizedPotential L (x - y) : ℝ) : ℂ) •
      P.quarticIntegrand L N (P.field L N) w x y) = fun x y =>
        ∑ q ∈ P.activeModes L N ×ˢ (P.activeModes L N ×ˢ (P.activeModes L N ×ˢ P.activeModes L N)),
          P.quarticModeCoefficient L q x y • P.quarticModeMonomial L N w q := by
    funext x y
    rw [quarticIntegrand, field_eq_sum, field_eq_sum, field_eq_sum, field_eq_sum,
      sum_smul_mul_four, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul]
    rfl
  rw [hfun, P.algTorusIntegral₂_sum_smul L N _ _ _
    (fun q _ u => P.integrableOn_box_quarticModeCoefficient hL q u)
    (fun q _ => P.integrableOn_box_torusIntegral_quarticModeCoefficient hL q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [P.torusIntegral_quarticModeCoefficient hL q]

end TiltedIsing.Impl.Reference.GMT20Parameters
