-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioPhysical
public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryMemory
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioNative
import all TiltedIsing.Impl.Reference.GMT17PrintedTaylorRatioFamily
import Mathlib.Tactic

/-! # Top prefix and the common memory budget of the fixed-ratio error -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- The upper-shell, projection and line costs and the separate carry
cost together have three-quarter memory, hence the half-power rate
required in the causal guard. -/
theorem printedFixedRatio_memoryBudget_le (j : ℕ) :
    let b := (2 : ℝ)^(-(3 / 4 : ℝ))
    let C := 1 + (1 - (1 / 4 : ℝ) / b)⁻¹ + (1 - (1 / 2 : ℝ) / b)⁻¹
    preparedParentDefectMemory j +
      (∑ k ∈ Finset.range (j + 1), if k = 0 then 0 else memory (3 / 4) j k * radius k) ≤
      C * memory (1 / 2) j 0 := by
  intro b C
  have hb : (1 / 2 : ℝ) < b := by
    have h : (1 / 2 : ℝ) = (2 : ℝ)^(-(1 : ℝ)) := by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
    rw [h]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hC : 0 ≤ C := by
    have hd (a : ℝ) (ha : a ≤ 1 / 2) : 0 ≤ (1 - a / b)⁻¹ := by
      have hb₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans hb
      exact inv_nonneg.mpr (sub_nonneg.mpr ((div_le_one₀ hb₀).mpr (ha.trans hb.le)))
    unfold C
    exact add_nonneg (add_nonneg zero_le_one (hd (1 / 4) (by norm_num))) (hd (1 / 2) le_rfl)
  have hmem : memory (3 / 4) j 0 ≤ memory (1 / 2) j 0 := by
    unfold memory
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith only [Nat.cast_nonneg (α := ℝ) (j - 0)])
  calc
    _ ≤ C * memory (3 / 4) j 0 :=
      (add_le_add (preparedParentDefectMemory_le j) (preparedParentCarryMemory_le j)).trans_eq (by dsimp [C]; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hmem hC

/-- The uniform top comparison is already a fixed-ratio prefix estimate
in the row-5 variables. It covers the log-inverted bare input on the
same small activity interval as the prescribed quartics. -/
theorem printedFixedRatioTopPrefix_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S r A Q : ℝ, 0 < S ∧ 0 < r ∧ 0 < A ∧ 0 < Q ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 ≤ e → e ≤ r → ∀ (u z : ℕ → ℝ), |u 0| ≤ e → z 0 = 0 →
            let a := plaquetteParameter (4 * u 0)
            let D := physicalNativeShellChart (movingNativeChart (P.O i y))
            ∀ (V : Action 1) (ell out : ℝ),
              Functional.Step a 0 (fun k => (4 * u k.val, z k.val)) V → Jets 1 V ell out →
              ‖criticalComplexPrefixScalar D 0 ((fun k => (u k.val : ℂ)), (fun k => (z k.val : ℂ))) -
                (out : ℂ)‖ ≤ A * e ∧
              ‖canonicalReferenceRawQuartic D u z 0 - (ell : ℂ) / 4‖ ≤ Q * e^2 := by
  obtain ⟨S, Ra, Rq, A, Q, hS, hRa, hRq, hA, hQ, H⟩ := printedFixedRatioTop_on_member support hsupport
  refine ⟨S, min 4 (min Ra Rq), A, Q, hS, lt_min (by norm_num) (lt_min hRa hRq), hA, hQ, ?_⟩
  intro W s b P hs i y e he her u z hu hz a D V ell out hStep hJets
  have hu4 : |u 0| ≤ 4 := hu.trans (her.trans (min_le_left _ _))
  have ha : |a| < Ra := by
    have h := abs_plaquetteParameter_four_mul_le hu4
    have h₁ : e ≤ Ra := her.trans ((min_le_right _ _).trans (min_le_left _ _))
    dsimp only [a]
    linarith
  have hRq' : e ≤ Rq := her.trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha₀ : bareCoordinate a = 4 * u 0 := bareCoordinate_plaquetteParameter (by linarith [le_abs_self (u 0)])
  have hkZero (k : Fin 1) : k.val = 0 := by have := k.isLt; omega
  have hP : (fun k : Fin 1 => (4 * u k.val, z k.val)) = fun _ => (bareCoordinate a, 0) := by
    funext k
    rw [hkZero k, ha₀, hz]
  rw [hP] at hStep
  let q : Fin 1 → ℝ := fun k => u k.val
  let u' := criticalExtendPrefix (j := 0) q
  have hu₀ : u' 0 = u 0 := rfl
  obtain ⟨hR, hL⟩ := H W s b P hs i y a ha u' e he hRq'
    (ha₀.trans (congrArg (4 * ·) hu₀.symm)) (hu₀.symm ▸ hu) V ell out hStep hJets
  have hz' : criticalExtendComplexPrefix (fun k : Fin 1 => (z k.val : ℂ)) = fun _ => 0 := by
    funext k
    by_cases hk : k < 1
    · simp only [criticalExtendComplexPrefix, dite_eq_left hk]
      change (z k : ℂ) = 0
      rw [show k = 0 by omega, hz, Complex.ofReal_zero]
    · rw [criticalExtendComplexPrefix, dite_eq_right hk]
  refine ⟨?_, ?_⟩
  · rw [criticalComplexPrefixScalar, hz', ← realPrefix_to_complex q]
    exact hR
  · unfold canonicalReferenceRawQuartic at hL ⊢
    rw [criticalCanonicalReferenceUnrescaled_congr_prefix D 0 (l' := u') (z' := fun _ => 0)
      (fun k hk => Nat.eq_zero_of_le_zero hk ▸ hu₀.symm) (fun k hk => Nat.eq_zero_of_le_zero hk ▸ hz)]
    exact hL

end TiltedIsing.Impl.Reference.GMT17Printed
