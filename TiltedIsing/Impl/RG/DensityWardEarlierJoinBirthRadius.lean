-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardEarlierJoinBirthPlaneFamily
import Mathlib.Tactic.Ring

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Reference Packet7R1
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The outgoing half radius of a birth is the next depth's radius. -/
theorem wardEarlierJoinBirth_successorRadius (t : ℕ) :
    ((2 : ℝ) ^ (t + 1))⁻¹ = ((2 : ℝ) ^ t)⁻¹ / 2 := by
  rw [pow_succ, mul_inv_rev, div_eq_mul_inv, mul_comm]

/-- Feed weighted birth limits and grouped prices into a consumer at an
equal receiving radius. The moving and plane coefficients keep their labels. -/
theorem wardEarlierJoinBirth_feed_of_radius_eq
    {H J : Type} {K : J → Type} (e : (Σ a, K a) ≃ H)
    (D : AdaptedInfraredCutoffData) (κ ρ : ℝ) {q q' : ℝ}
    (hq : 0 < q) (hq' : 0 < q') (hRadius : q' = q)
    (birth : H → NativeEarlierJoinWord 2)
    (A : Ioi (0 : ℝ) → ∀ a, VM (birth a).degree 2)
    (B : J → ℝ≥0∞) {P : Prop}
    (hCmp : ∀ a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ q hq L
      (A L a - (birth a).measure)) (comap Subtype.val atTop) (𝓝 0))
    (hMom : ∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (q • x)
      ∂(birth a).measure.variation) < ⊤)
    (hPrice : ∀ᶠ L in comap Subtype.val atTop, ∀ a,
      (∑' k : K a, earlierJoinBirthOutgoingJetMass D κ ρ q hq L
        (birth (e ⟨a,k⟩)).dirs (A L (e ⟨a,k⟩))) ≤ B a)
    (consume :
      (∀ a, Tendsto (fun L => earlierJoinBirthTorusMoment D κ q' hq' L
        (A L a - (birth a).measure)) (comap Subtype.val atTop) (𝓝 0)) →
      (∀ a, (∫⁻ x, referencePlanar_steinerWeight κ (q' • x)
        ∂(birth a).measure.variation) < ⊤) →
      (∀ᶠ L in comap Subtype.val atTop, ∀ a,
        (∑' k : K a, earlierJoinBirthOutgoingJetMass D κ ρ q' hq' L
          (birth (e ⟨a,k⟩)).dirs (A L (e ⟨a,k⟩))) ≤ B a) → P) : P := by
  subst q'
  exact consume hCmp hMom hPrice

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
