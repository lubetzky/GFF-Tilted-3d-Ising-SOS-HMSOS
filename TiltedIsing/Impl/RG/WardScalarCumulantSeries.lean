-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardScalarTupleBound
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann
open GMT20Parameters Packet7R1 TwoBlock

/-- The absolute scalar cumulant series at positive ordinary orders
uses one rooted input mass and gains one ordinary activity. Each word
is read with its native shell covariance and incoming field divisor. -/
theorem selectedWardScalarCumulantSeries_mass_of_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (j : ℕ),
        let D := packet7C3SelectedChart P i
        let R := ((2 : ℝ)^j)⁻¹
        let ζ := (nativeDivisor D g j)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/2 →
        ∀ (L : ℝ), 0 < L →
        let T := (packet7InitialRadius D / 2)*L
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {J H I : Type} (head : H → J) (child : I → J)
          (f src : J → ℕ) (_hRoot : ∀ h, 0 < src (head h)) (hf : ∀ l, Even (f l))
          (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)) (_hDirs : ∀ l k, (dirs l k).length ≤ 2)
          (U : ∀ l, VectorMeasure (Slots (f l) (src l)) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation] (A : ℝ), 4*Real.sqrt Γ ≤ A →
        let w (l : J) := ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k)
          ∂(U l).variation
        let e (l : I) := ENNReal.ofReal (A^(f (child l)) * (Real.sqrt R)^(f (child l)) *
          R^(ordinaryJetOrder (dirs (child l))) / R^2) * w (child l)
        let B (h : H) := ENNReal.ofReal (A^(f (head h)) * (Real.sqrt R)^(f (head h)) *
          R^(ordinaryJetOrder (dirs (head h)))) * (‖ζ^(f (head h)/2)‖ₑ * w (head h))
        ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : H, ∑' p : Fin (n+1) → I,
          let v : Fin (n+2) → J := Fin.cases (head h) (child ∘ p)
          let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
          let V l := if l = 0 then U (v l) else referenceUV_restoreCoefficient T (U (v l))
          let X l := rootedJetWord D L (β (v l)) (dirs (v l)) (V l)
          ‖(((n+1).factorial : ℂ)⁻¹ * ζ^(f (head h)/2)) *
            scalarPart (phiEmbed (gaussianCovarianceJointCumulant C
              (fun l => splitAlg (substitute (X l)))))‖ₑ) ≤
          8 * ENNReal.ofReal θ * (∑' h, B h) * (∑' l, e l) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ := selectedWardScalarCumulantTuple_geometricMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R ζ hz L hL T _ _ κ hκ hcap J H I head child f src hRoot hf β dirs hDirs U _ A hA
    w e B hsmall
  let mass (n : ℕ) (h : H) (p : Fin (n+1) → I) :=
    let v : Fin (n+2) → J := Fin.cases (head h) (child ∘ p)
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let V l := if l = 0 then U (v l) else referenceUV_restoreCoefficient T (U (v l))
    let X l := rootedJetWord D L (β (v l)) (dirs (v l)) (V l)
    ‖(((n+1).factorial : ℂ)⁻¹ * ζ^(f (head h)/2)) *
      scalarPart (phiEmbed (gaussianCovarianceJointCumulant C (fun l => splitAlg (substitute (X l)))))‖ₑ
  have hm (n : ℕ) (h : H) (p : Fin (n+1) → I) :
      mass n h p ≤ ENNReal.ofReal θ^(n+1) * (B h * ∏ l, e (p l)) := by
    let v : Fin (n+2) → J := Fin.cases (head h) (child ∘ p)
    let scale : Fin (n+2) → ℂ := Fin.cases ζ (fun _ => 1)
    have hrow := hTuple i g j hz L hL κ hκ hcap (Nat.succ_pos n)
      (show 0 < src (v 0) from hRoot h) (fun l => hf (v l)) (fun l => β (v l))
      (fun l => dirs (v l)) (fun l k => hDirs (v l) k) (fun l => U (v l)) scale A hA
    dsimp only at hrow
    rw [Fin.prod_univ_succ] at hrow
    simp only [scale, v, Fin.cases_zero, Fin.cases_succ, Function.comp_apply, one_pow, enorm_one,
      Finset.prod_const_one, mul_one, one_mul] at hrow
    convert hrow using 2
    simp only [B, e, w]
    rfl
  have ht := (nativeSquareRootedConnected_mass_le_of_tupleRows e (fun _ => 0) B (fun _ => 0)
    (ENNReal.ofReal θ) 1 hsmall mass (fun _ _ _ => 0)
    (fun n h p => (hm n h p).trans (by
      simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using
        (le_mul_of_one_le_left' (show (1 : ℝ≥0∞) ≤ 4 by norm_num) :
          ENNReal.ofReal θ^(n+1) * (B h * ∏ l, e (p l)) ≤
            4 * (ENNReal.ofReal θ^(n+1) * (B h * ∏ l, e (p l))))))
    (fun _ _ _ => zero_le)).1
  simpa only [one_mul] using ht

end TiltedIsing.Impl.RG.Weak51.WardMerger
