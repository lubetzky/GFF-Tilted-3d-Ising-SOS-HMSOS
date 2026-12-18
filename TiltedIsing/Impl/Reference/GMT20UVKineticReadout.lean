-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase
import Mathlib.Tactic

/-! # The finite-order kinetic readout in pinned Fourier coordinates -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann MeasureTheory

private theorem adaptedMode_reflect (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L (-n.1-1, -n.2-1) = -adaptedMode L n := by
  ext <;> simp only [adaptedMode, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring

private theorem retainedPairing_atLength
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (hFourier : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L V)
    (N r : ℕ) (S : Finset (Fin (4 * irDim 2 L))) {k : ℕ} (hk : S.card = k)
    (j : Fin k ⊕ Fin 0) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    let X := substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)
    (basis _).coord S (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
      (stepLogCoefficient C X (r+1))) =
      (g / (P.discriminant : ℂ))^(r+1) *
        (∑ β : Fin k → Bool × Bool, ∫ᵛ y, (basis _).coord S
          (ExteriorAlgebra.ιMulti ℂ k (fun i =>
            gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient
            (r := r+1) L hL V (Fin.elim0 : Fin 0 → Bool) β N 0 N j]) := by
  subst k
  exact gmt20NativeUVStepLog_coord_eq_retainedPairing α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL
    V hV hEven hFourier N r S j

private theorem quadratic_pinned_pairing
    (P : GMT20Parameters) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (n : ℤ × ℤ) (hn : n ∈ irModes 2 L) (β : Fin 2 → Bool × Bool)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation] :
    let j := irEquiv 2 L (⟨n, hn⟩, (1 : ℤˣ))
    let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
    (-((L : ℂ)^2)) *
      (∫ᵛ y, (basis _).coord {phiIdx j false, phiIdx j true}
        (ExteriorAlgebra.ιMulti ℂ 2
          (fun i => gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L μ]) =
      (P.sqrtDisc : ℂ) *
        (if β 0 = (true, true) ∧ β 1 = (true, false) then
          twoPointFourier (μ.map D) (adaptedMode L n)
        else if β 0 = (true, false) ∧ β 1 = (true, true) then
          -(twoPointFourier (μ.map D) (-adaptedMode L n))
        else 0) := by
  intro j D
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    (basis _).coord {phiIdx j false, phiIdx j true} (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
  let G (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    if β 0 = (true, true) ∧ β 1 = (true, false) then
      twoPointFourierPhase (adaptedMode L n) (D y)
    else if β 0 = (true, false) ∧ β 1 = (true, true) then
      -(twoPointFourierPhase (adaptedMode L (-n.1-1, -n.2-1)) (D y))
    else 0
  have hFD (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      (-(L^4) : ℝ) • F y = P.sqrtDisc • G y := by
    dsimp only [F]
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    have hneg : D y = y (.inl 1) - y (.inl 0) := rfl
    simp only [G, adaptedMode_reflect, hneg, Complex.real_smul, Complex.ofReal_neg,
      Complex.ofReal_pow]
    have he : twoPointFourierPhase (-adaptedMode L n) (y (.inl 1) - y (.inl 0)) =
        twoPointFourierPhase (adaptedMode L n) (y (.inl 0) - y (.inl 1)) := by
      unfold twoPointFourierPhase
      congr 1
      simp only [dot, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
      push_cast
      ring
    rw [he]
    exact gmt20NativeUVRetainedPositionProbe_quadratic P hL n hn (β 0) (β 1) (y (.inl 0)) (y (.inl 1))
  have hScale :
      (-((L : ℂ)^4)) * (∫ᵛ y, F y ∂[B; referenceUV_restoreCoefficient L μ]) =
      (P.sqrtDisc : ℂ) * (∫ᵛ y, G y ∂[B; referenceUV_restoreCoefficient L μ]) := by
    simp only [← Complex.real_smul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← VectorMeasure.integral_fun_smul]
    exact congrArg (fun f => ∫ᵛ y, f y ∂[B; referenceUV_restoreCoefficient L μ]) (funext hFD)
  have hFourier :
      (∫ᵛ y, G y ∂[B; referenceUV_restoreCoefficient L μ]) =
        (L : ℂ)^2 *
          (if β 0 = (true, true) ∧ β 1 = (true, false) then
            twoPointFourier (μ.map D) (adaptedMode L n)
          else if β 0 = (true, false) ∧ β 1 = (true, true) then
            -(twoPointFourier (μ.map D) (-adaptedMode L n))
          else 0) := by
    simp only [G]
    split_ifs with h₁ h₂
    · exact restoredTwoPointFourier_eq_area_mul_pinned L hL n μ
    · let m := (-n.1-1, -n.2-1)
      have hr := restoredTwoPointFourier_eq_area_mul_pinned L hL m μ
      change (∫ᵛ y, twoPointFourierPhase (adaptedMode L m) (D y)
        ∂[B; referenceUV_restoreCoefficient L μ]) = _ at hr
      change (∫ᵛ y, (-(fun y => twoPointFourierPhase (adaptedMode L m) (D y))) y
        ∂[B; referenceUV_restoreCoefficient L μ]) = _
      rw [VectorMeasure.integral_neg, hr]
      change -((L : ℂ)^2 * twoPointFourier (μ.map D) (adaptedMode L m)) = _
      rw [show adaptedMode L m = -adaptedMode L n from adaptedMode_reflect L n, mul_neg]
    · simp
  have hL₂ := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')
  have hassoc (z : ℂ) : (L : ℂ)^2 * (-((L : ℂ)^2) * z) = -((L : ℂ)^4) * z := by
    ring
  change (-((L : ℂ)^2)) * (∫ᵛ y, F y ∂[B; referenceUV_restoreCoefficient L μ]) = _
  apply mul_left_cancel₀ (a := (L : ℂ)^2) hL₂
  rw [hassoc, hScale, hFourier]
  ring

/-- The finite connected-log coefficient in the diagonal two-point readout
is the signed sum of its two labelled opposite-colour torus kernels. The
displacement in both terms is slot one minus slot zero; the second term
has the reflected momentum. -/
theorem gmt20NativeUVStepLog_twoPointKernel_eq_pinnedFourier
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (v : GMT20NativePotential) (g : ℂ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V) (hEven : ∀ z, V (-z) = V z)
    (hFourier : gmt20NativeUVTransfer v L = referenceUV_potentialFourier L V)
    (N r : ℕ) (n : ℤ × ℤ) (hn : n ∈ irModes 2 L) :
    let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
    let C := gmt20NativeUVCovariance P gmt20ProjectNativeUVProfile 2 L N
    let X := substitute (gmt20NativeUVVertex P gmt20ProjectNativeUVProfile v g L N)
    let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
    let β₁ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 0))
    let β₂ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 1))
    let W (β : Fin 2 → Bool × Bool) :=
      (referenceUV_torusCoefficient (r := r+1) L hL V Fin.elim0 β N 0 N (.inl 0)).map D
    twoPointKernel 2 L (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L
      (stepLogCoefficient C X (r+1))) n 1 =
      (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
        (twoPointFourier (W β₁) (adaptedMode L n) -
          twoPointFourier (W β₂) (-adaptedMode L n)) := by
  classical
  intro P C X D B₁ B₂ W
  let j := irEquiv 2 L (⟨n, hn⟩, (1 : ℤˣ))
  let S := ({phiIdx j false, phiIdx j true} : Finset (Fin (4 * irDim 2 L)))
  have hk : S.card = 2 := Finset.card_pair (phiIdx_false_lt_true j).ne
  have periodOrder : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
  let U (β : Fin 2 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := r+1) L hL V Fin.elim0 β N 0 N (.inl 0)
  let F (β : Fin 2 → Bool × Bool) (y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :=
    (basis _).coord S (ExteriorAlgebra.ιMulti ℂ 2
      (fun i => gmt20NativeUVRetainedPositionProbe P L (β i) (y (.inl i))))
  have hfin (β : Fin 2 → Bool × Bool) : IsFiniteMeasure (U β).variation :=
    referenceUV_torusCoefficient_finiteVariation (r := r+1) L hL V _ _ N 0 N (.inl 0)
  have hPair (β : Fin 2 → Bool × Bool) :
      (-((L : ℂ)^2)) * (∫ᵛ y, F β y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L (U β)]) =
      (P.sqrtDisc : ℂ) *
        (if β 0 = (true, true) ∧ β 1 = (true, false) then
          twoPointFourier (W β) (adaptedMode L n)
        else if β 0 = (true, false) ∧ β 1 = (true, true) then
          -(twoPointFourier (W β) (-adaptedMode L n))
        else 0) :=
    quadratic_pinned_pairing P L hL n hn β (U β)
  have hcases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hcolour (β : Fin 2 → Bool × Bool) :
      (β 0 = (true, true) ∧ β 1 = (true, false) ↔ β = B₁) ∧
      (β 0 = (true, false) ∧ β 1 = (true, true) ↔ β = B₂) := by
    have h₁a : B₁ 0 = (true, true) := by simp [B₁]
    have h₁b : B₁ 1 = (true, false) := by simp [B₁]
    have h₂a : B₂ 0 = (true, false) := by simp [B₂]
    have h₂b : B₂ 1 = (true, true) := by simp [B₂]
    constructor
    · refine ⟨fun h => funext fun i => ?_, fun h => h ▸ ⟨h₁a,h₁b⟩⟩
      obtain rfl | rfl := hcases i
      · exact h.1.trans h₁a.symm
      · exact h.2.trans h₁b.symm
    · refine ⟨fun h => funext fun i => ?_, fun h => h ▸ ⟨h₂a,h₂b⟩⟩
      obtain rfl | rfl := hcases i
      · exact h.1.trans h₂a.symm
      · exact h.2.trans h₂b.symm
  have hneq : B₁ ≠ B₂ := by
    intro h
    have H := congrFun h (0 : Fin 2)
    simp [B₁, B₂] at H
  rw [twoPointKernel, dite_eq_left hn, pairCoeff]
  change (L : ℂ)^2 * (-((basis _).coord S
    (gmt20NativeRestrictModes (gmt20NativeUVRadius N) 2 L (stepLogCoefficient C X (r+1))))) = _
  rw [retainedPairing_atLength α₁ α₂ β₁ β₂ Z hΔ hZ v g L hL
    V hV hEven hFourier N r S hk (.inl 0)]
  simp_rw [referenceUV_torusRestoredCoefficient_eq_restoreCoefficient L hL V hV]
  change (L : ℂ)^2 * (-((g / (P.discriminant : ℂ))^(r+1) *
    ∑ β, ∫ᵛ y, F β y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L (U β)])) = _
  have hassoc (t z : ℂ) : (L : ℂ)^2 * (-(t * z)) = t * (-((L : ℂ)^2) * z) := by
    ring
  let e := (g / (P.discriminant : ℂ))^(r+1)
  let J (β : Fin 2 → Bool × Bool) :=
    ∫ᵛ y, F β y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L (U β)]
  let Q₁ (β : Fin 2 → Bool × Bool) := twoPointFourier (W β) (adaptedMode L n)
  let Q₂ (β : Fin 2 → Bool × Bool) := twoPointFourier (W β) (-adaptedMode L n)
  change (L : ℂ)^2 * (-(e * ∑ β, J β)) =
    e * (P.sqrtDisc : ℂ) * (Q₁ B₁ - Q₂ B₂)
  have hRow (β : Fin 2 → Bool × Bool) :
      (-((L : ℂ)^2)) * J β =
      (P.sqrtDisc : ℂ) * ((if β = B₁ then Q₁ β else 0) -
        (if β = B₂ then Q₂ β else 0)) := by
    by_cases h₁ : β = B₁
    · have h₂ : β ≠ B₂ := fun h => hneq (h₁.symm.trans h)
      simpa only [J, Q₁, if_pos h₁, if_neg h₂, sub_zero,
        if_pos ((hcolour β).1.mpr h₁)] using hPair β
    · have hn₁ : ¬ (β 0 = (true, true) ∧ β 1 = (true, false)) :=
        fun h => h₁ ((hcolour β).1.mp h)
      by_cases h₂ : β = B₂
      · simpa only [J, Q₂, if_neg h₁, if_pos h₂, zero_sub, if_neg hn₁,
          if_pos ((hcolour β).2.mpr h₂)] using hPair β
      · have hn₂ : ¬ (β 0 = (true, false) ∧ β 1 = (true, true)) :=
          fun h => h₂ ((hcolour β).2.mp h)
        simpa only [J, if_neg h₁, if_neg h₂, sub_zero, if_neg hn₁, if_neg hn₂] using hPair β
  rw [hassoc, Finset.mul_sum, Finset.sum_congr rfl (fun β _ => hRow β),
    ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_assoc]

end TiltedIsing.Impl.Reference

