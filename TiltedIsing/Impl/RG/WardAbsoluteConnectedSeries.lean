-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardAbsoluteConnectedBudget
import TiltedIsing.Impl.Reference.SquareChartConnectedSeries
import Mathlib.Tactic

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3 GMT20Parameters Packet7R1

/-- Sum the positive ordinary orders of the absolute rooted interaction
rows. The distinguished input retains its source positions and pays no
inverse area. Every ordinary input pays its area-normalized activity. -/
theorem selectedWardAbsoluteConnectedSeries_mass_of_activity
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
        ∀ [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
          (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
        ∀ {J H I : Type} (head : H → J) (child : I → J)
          (f src : J → ℕ) (β : ∀ l, Fin (f l) → Bool × Bool)
          (dirs : ∀ l, Fin (f l) → List (Fin 2)) (_hDirs : ∀ l k, (dirs l k).length ≤ 2)
          (U : ∀ l, VectorMeasure (Slots (f l) (src l)) ℂ)
          [∀ l, IsFiniteMeasure (U l).variation] (ρ A : ℝ), 0 ≤ ρ →
        ρ * Real.sqrt (1/2) + 4*Real.sqrt Γ ≤ A →
        let w (l : J) := (∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun k => R • y k)
          ∂(U l).variation)
        let e (l : I) := ENNReal.ofReal (A^(f (child l)) * (Real.sqrt R)^(f (child l)) *
          R^(ordinaryJetOrder (dirs (child l))) / R^2) * w (child l)
        let B (h : H) := (ENNReal.ofReal (A^(f (head h)) * (Real.sqrt R)^(f (head h)) *
          R^(ordinaryJetOrder (dirs (head h)))) * (‖ζ^(f (head h)/2)‖ₑ * w (head h)))
        ENNReal.ofReal θ * (∑' l, e l) ≤ 1/2 →
        (∑' n : ℕ, ∑' h : H, ∑' p : Fin (n+1) → I,
          let v : Fin (n+2) → J := Fin.cases (head h) (child ∘ p)
          let scale : Fin (n+2) → ℂ := Fin.cases ζ (fun _ => 1)
          ∑' K : NativePositionRetainedSubset (f ∘ v) (fun l => β (v l)),
            rootedJetMass T κ ρ (R/2) (K.directions (fun l => dirs (v l)))
              (K.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun l => dirs (v l))
                (fun k : Fin (src (head h)) => ⟨0,k⟩) (fun l => U (v l)) scale 1)) ≤
          8 * ENNReal.ofReal θ * (∑' h, B h) * (∑' l, e l) := by
  obtain ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, hTuple⟩ := selectedWardAbsoluteConnectedTuple_geometricMass P
  refine ⟨θ, Γ, κ₀, hθ, hΓ, hκ₀, ?_⟩
  intro i g j D R ζ hz L hL T _ _ _ κ hκ hcap J H I head child f src β dirs hDirs U _ ρ A hρ
    hReserve w e B hsmall
  let mass (n : ℕ) (h : H) (p : Fin (n+1) → I) :=
    let v : Fin (n+2) → J := Fin.cases (head h) (child ∘ p)
    let scale : Fin (n+2) → ℂ := Fin.cases ζ (fun _ => 1)
    ∑' K : NativePositionRetainedSubset (f ∘ v) (fun l => β (v l)),
      rootedJetMass T κ ρ (R/2) (K.directions (fun l => dirs (v l)))
        (K.coefficient (wardAbsoluteShellGeometry D g j L) 0 (fun l => dirs (v l))
          (fun k : Fin (src (head h)) => ⟨0,k⟩) (fun l => U (v l)) scale 1)
  have hm (n : ℕ) (h : H) (p : Fin (n+1) → I) :
      mass n h p ≤ ENNReal.ofReal θ^(n+1) * (B h * ∏ k, e (p k)) := by
    let v : Fin (n+2) → J := Fin.cases (head h) (child ∘ p)
    let scale : Fin (n+2) → ℂ := Fin.cases ζ (fun _ => 1)
    have hrow := (hTuple i g j hz L hL κ hκ hcap (Nat.succ_pos n) (fun l => β (v l))
      (fun l => dirs (v l)) (fun l k => hDirs (v l) k)
      (fun k : Fin (src (v 0)) => ⟨0,k⟩) scale 1 ρ A hρ hReserve (fun l => U (v l))).2
    change mass n h p ≤ _ at hrow
    simp only [v, scale, Function.comp_apply, Fin.cases_zero, Fin.cases_succ,
      enorm_one, one_pow, one_mul] at hrow
    convert hrow using 2
    simp only [B, e, w]
    rfl
  have ht := (nativeSquareRootedConnected_mass_le_of_tupleRows e (fun _ => 0) B (fun _ => 0)
    (ENNReal.ofReal θ) 1 hsmall mass (fun _ _ _ => 0)
    (fun n h p => (hm n h p).trans (by
      simpa only [one_mul, mul_assoc, mul_left_comm, mul_comm] using
        (le_mul_of_one_le_left' (show (1 : ℝ≥0∞) ≤ 4 by norm_num) :
          ENNReal.ofReal θ^(n+1) * (B h * ∏ k, e (p k)) ≤
            4 * (ENNReal.ofReal θ^(n+1) * (B h * ∏ k, e (p k))))))
    (fun _ _ _ => zero_le)).1
  simpa only [one_mul] using ht

end TiltedIsing.Impl.RG.Weak51.WardMerger
