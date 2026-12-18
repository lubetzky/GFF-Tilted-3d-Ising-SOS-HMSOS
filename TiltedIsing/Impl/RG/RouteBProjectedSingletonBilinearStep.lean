-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedPreparedConserving
public import TiltedIsing.Impl.RG.RouteBProjectedBandMixedMomentum

/-! # The preparation of the profile-weighted singleton symbol -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3
open scoped ENNReal

/-- The profile-weighted bilinear symbol survives the trim when the
weighted incoming symbols and the conserving origin readouts agree.
No division by a vanishing Fourier coefficient of the profile is used. -/
theorem packet8RouteBProjected_weightedSingletonSymbol_succ_of_weightedInput
    (A : AdaptedInfraredCutoffData) :
    let B := movingNativeChart A
    let D := physicalNativeShellChart B
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ →
      ∀ (X : Item5PrescribedExpansion (physicalKernelChart B false))
        (j : ℕ) (e : CoefficientRgEdge) (i t : Fin 2) (q : Fin 2 → ℝ × ℝ)
        (r : ℝ) (a₀ : Pt → ℂ), RouteBBandProfile r a₀ →
      let Y := X.withoutLocalMass
      let a := ![jetBlackLabel i, jetWhiteLabel t]
      let W (U : Item5PrescribedExpansion (physicalKernelChart B false)) :=
        orderedField (U.toPrimitive.paired j) (U.toPrimitive.sourcePrepared j) [e]
      let S (U : Raw) := sourceBilinearSymbol a (bilinear e U a)
      let θ := (A.shell.p i - A.shell.p t) + (q 0 - q 1)
      let F := ∑' z, a₀ z * renormalizedLatticeCharacter θ (selectedPatchFourierCoord z)
      r ≤ momentumTorusDistance (A.shell.p 0) (A.shell.p 1) / 8 →
      (∀ l, momentumNorm (B.A (q l)) ≤ 2 * infraredScale B.shell (j + 1)) →
      (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j + 1)) →
      (∀ U ∈ ({X,Y} : Set _), (∀ n α x (π : Equiv.Perm (Fin n)),
        W U n (α ∘ π) (x ∘ π) = (π.sign : ℂ) * W U n α x) ∧
        sourceBilinearMass κ (infraredScale D.shell j) (bilinear e (W U)) < ⊤) →
      F * S (W X) q = F * S (W Y) q →
      (i = t → S (W X) 0 = S (W Y) 0) →
      F * S (X.toPrimitive.sourcePrepared (j + 1) [e]) q =
        F * S (Y.toPrimitive.sourcePrepared (j + 1) [e]) q := by
  intro B D
  obtain ⟨cap, hcap, hStep⟩ := routeB_projected_prepared_of_conserving_symbols A
  refine ⟨cap, hcap, ?_⟩
  intro κ hκ hκcap X j e i t q r a₀ hProfile Y a W S θ F hGap hLow hBall hMass hInput hZero
  by_cases hF : F = 0
  · simp only [hF, zero_mul]
  have hExists : ∃ G : ℝ × ℝ, InfraredReciprocalMomentum G ∧ ‖θ - G‖ ≤ r := by
    by_contra h
    apply hF
    exact hProfile.2 θ (fun G hG => lt_of_not_ge (fun hle => h ⟨G,hG,hle⟩))
  obtain ⟨G, hG, hDist⟩ := hExists
  let p := G - θ
  have hp : ‖p‖ ≤ momentumTorusDistance (A.shell.p 0) (A.shell.p 1) / 8 :=
    (by simpa only [p, norm_sub_rev] using hDist : ‖p‖ ≤ r).trans hGap
  have hCons : InfraredReciprocalMomentum (θ + p) := by
    rw [show θ + p = G by dsimp [p]; abel]
    exact hG
  exact congrArg (F * ·) (hStep κ hκ hκcap X j e i t q p hp hLow hCons hBall hMass
    (fun he => ⟨mul_left_cancel₀ hF hInput, hZero he⟩))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
