-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalTrialCoordinates
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReferencePaired
import Mathlib.Tactic

/-! # Triangular reference derivatives on the independent trial history -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric ContinuousLinearMap Weak51

noncomputable section

/-- Recompute the reference ratio from the entire independent quartic
prefix derived from the trial increments. -/
def item4TrialRatios (A : AdaptedInfraredCutoffData) {J : ℕ}
    (t : ℂ) (x : Item4Trial J) : ℕ → ℂ :=
  item4PhysicalCausalRatios A (physicalT2ExtendPrefix (item4TrialQuartic t x))

theorem item4TrialRatios_zero (A : AdaptedInfraredCutoffData) {J : ℕ} (t : ℂ) (x : Item4Trial J) :
    item4TrialRatios A t x 0 = 0 := by
  rw [item4TrialRatios, item4PhysicalCausalRatios, criticalComplexScalarHistory]

/-- Causal ratio variation on the trial ball. Every derivative in the
incoming ratio prefix is strictly earlier than the output being
differentiated. The prescribed ratio-coordinate estimate retains two
quartic activities, with the original 7/8 decay before substitution. -/
theorem physicalItem4_trialReference_before_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ η K Cq Cz : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < η ∧ 0 < K ∧ 0 < Cq ∧ 0 < Cz ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ),
          0 < e → e ≤ e₀ →
          let A := movingNativeChart (P.O i y)
          let m := (2 : ℝ) ^ (-(3 / 4 : ℝ))
          (Cz * e ^ 2) * (1 - jetFlowDecay / m)⁻¹ / m < 1 / 2 ∧
          ∀ (t : ℂ) (b₀ : ℝ), 0 < b₀ →
            ‖t‖ + b₀ / (1 - criticalTailRatio) < 4 * e →
            ∀ (J : ℕ) (x : Item4Trial J), x ∈ ball 0 b₀ →
              let z := item4TrialRatios A t
              (∀ n, ‖z x n‖ ≤ K * e^2 ∧ ‖z x n‖ < η) ∧
              ∀ n : ℕ,
                let f (u : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ)) :=
                  physicalT2ReferenceScalar A n u.1 u.2
                let u : (Fin (n + 1) → ℂ) × (Fin (n + 1) → ℂ) :=
                  (fun k => physicalT2ExtendPrefix (item4TrialQuartic t x) k, fun k => z x k)
                HasFDerivAt (fun x' => z x' (n + 1)) (fderiv ℂ (fun x' => z x' (n + 1)) x) x ∧
                (∀ v : Item4Trial J,
                  fderiv ℂ (fun x' => z x' (n + 1)) x v =
                    fderiv ℂ f u (fun k => physicalT2ExtendPrefix (item4TrialQuarticCLM J v) k,
                      fun k => fderiv ℂ (fun x' => z x' k.val) x v)) ∧
                (∀ k : Fin (n + 1),
                  ‖fderiv ℂ f u (Pi.single k 1, 0)‖ ≤ Cq * e * jetFlowDecay ^ (n - k.val) ∧
                  ‖fderiv ℂ f u (0, Pi.single k 1)‖ ≤ Cz * e^2 * jetFlowDecay ^ (n - k.val)) := by
  obtain ⟨S, e₀, η, K, Cq, Cz, hS, he₀, hη, hK, hCq, hCz, hAt⟩ :=
    physicalItem4_causalReferenceRatios_on_member support hsupport
  refine ⟨S, e₀, η, K, Cq, Cz, hS, he₀, hη, hK, hCq, hCz, ?_⟩
  intro W s b P hs i y e he he' A m
  obtain ⟨hFeedback, hRatios⟩ := hAt W s b P hs i y e he he'
  refine ⟨hFeedback, ?_⟩
  intro t b₀ hb₀ hM J x hx z
  have hQ : item4TrialQuartic t x ∈ ball 0 (4 * e) := by
    apply mem_ball_zero_iff.mpr
    refine (item4TrialQuartic_norm_le t x).trans_lt ?_
    exact (add_le_add_right (div_le_div_of_nonneg_right
      (mem_ball_zero_iff.mp hx).le (sub_nonneg.mpr criticalTailRatio_lt_one.le)) _).trans_lt hM
  obtain ⟨hBounds, hDer⟩ := hRatios J (item4TrialQuartic t x) hQ
  refine ⟨hBounds, ?_⟩
  intro n f u
  have hD (k : ℕ) :
      HasFDerivAt (fun y => z y k) (fderiv ℂ (fun y => z y k) x) x := by
    cases k with
    | zero =>
      have hEq : (fun y => z y 0) = fun _ => (0 : ℂ) :=
        funext fun y => item4TrialRatios_zero A t y
      rw [hEq]
      exact (hasFDerivAt_const (0 : ℂ) x).differentiableAt.hasFDerivAt
    | succ k => exact ((hDer k).1.comp x (item4TrialQuartic_hasFDerivAt t x)).differentiableAt.hasFDerivAt
  have hCompose (k : ℕ) (v : Item4Trial J) :
      fderiv ℂ (fun y => z y k) x v =
        fderiv ℂ (fun l : Fin (J + 1) → ℂ =>
          item4PhysicalCausalRatios A (physicalT2ExtendPrefix l) k)
          (item4TrialQuartic t x) (item4TrialQuarticCLM J v) := by
    cases k with
    | zero =>
      have hEq : (fun l : Fin (J + 1) → ℂ =>
          item4PhysicalCausalRatios A (physicalT2ExtendPrefix l) 0) = fun _ => 0 := by
        funext l
        rw [item4PhysicalCausalRatios, criticalComplexScalarHistory]
      have hEq' : (fun y => z y 0) = fun _ => (0 : ℂ) :=
        funext fun y => item4TrialRatios_zero A t y
      rw [hEq, hEq', (hasFDerivAt_const (0 : ℂ) x).fderiv,
        (hasFDerivAt_const (0 : ℂ) (item4TrialQuartic t x)).fderiv]
      rfl
    | succ k =>
      have hc := (hDer k).1.comp x (item4TrialQuartic_hasFDerivAt t x)
      exact congrArg (fun L : Item4Trial J →L[ℂ] ℂ => L v) hc.fderiv
  refine ⟨hD (n + 1), ?_, (hDer n).2.2⟩
  intro v
  rw [hCompose]
  refine ((hDer n).2.1 (item4TrialQuarticCLM J v)).trans ?_
  congr 1
  exact Prod.ext rfl (funext fun k => (hCompose k.val v).symm)

end
end TiltedIsing.Impl.RG.Packet3
