-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedMassMomentum
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingBilinear
public import TiltedIsing.Impl.RG.RouteBLocalMassProjection

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Filter Metric Packet3
open TiltedIsing.Impl.Height
open scoped ENNReal

/-- Conserving singleton symbols survive preparation when the incoming symbols
agree both at the test momentum and at zero momentum. -/
theorem routeB_projected_prepared_of_conserving_symbols (A : AdaptedInfraredCutoffData) :
    let B := movingNativeChart A
    let D := physicalNativeShellChart B
    ∃ κ₀ > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κ₀ →
    ∀ (X : Item5PrescribedExpansion (physicalKernelChart B false))
      (j : ℕ) (e : CoefficientRgEdge) (i t : Fin 2)
      (q : Fin 2 → ℝ × ℝ) (p : ℝ × ℝ),
    let Y := X.withoutLocalMass
    let a := ![jetBlackLabel i, jetWhiteLabel t]
    let W (U : Item5PrescribedExpansion (physicalKernelChart B false)) :=
      orderedField (U.toPrimitive.paired j) (U.toPrimitive.sourcePrepared j) [e]
    let S (K : Raw) := sourceBilinearSymbol a (bilinear e K a)
    ‖p‖ ≤ momentumTorusDistance (A.shell.p 0) (A.shell.p 1) / 8 →
    (∀ l, momentumNorm (B.A (q l)) ≤ 2 * infraredScale B.shell (j+1)) →
    InfraredReciprocalMomentum ((A.shell.p i - A.shell.p t) + (q 0 - q 1) + p) →
    (∀ l, momentumNorm (q l) ≤ jetEnlargedSamplingRadius D (j+1)) →
    (∀ U ∈ ({X,Y} : Set _), (∀ n β x (π : Equiv.Perm (Fin n)),
      W U n (β ∘ π) (x ∘ π) = (π.sign : ℂ) * W U n β x) ∧
      sourceBilinearMass κ (infraredScale D.shell j) (bilinear e (W U)) < ⊤) →
    (i = t → S (W X) q = S (W Y) q ∧ S (W X) 0 = S (W Y) 0) →
    S (X.toPrimitive.sourcePrepared (j+1) [e]) q =
      S (Y.toPrimitive.sourcePrepared (j+1) [e]) q := by
  intro B D
  obtain ⟨c, hc, step⟩ := Item5PrimitivePrefix.sourcePrepared_succ_symbol_of_bilinearMass B
  refine ⟨c, hc, ?_⟩
  intro κ hκ hcap X j e i t q p Y a W S hp hLow hRec hq hM h
  have he : i = t := by
    by_contra hn
    exact routeB_mixedLocalMomentum_ne_reciprocal_on_halfChart A (j+1) hn
      (q 0) (q 1) p (hLow 0) (hLow 1) hp hRec
  obtain ⟨h1,h0⟩ := h he
  have hx := hM X (by simp)
  have hy := hM Y (by simp)
  refine (step κ hκ hcap X.toPrimitive j e i t q hx.1 hx.2 hq).trans (Eq.trans ?_
    (step κ hκ hcap Y.toPrimitive j e i t q hy.1 hy.2 hq).symm)
  change (1 + (X.history (j+1)).2)⁻¹ * (S (W X) q - S (W X) 0) + X.source (j+1) e i t =
    (1 + (X.history (j+1)).2)⁻¹ * (S (W Y) q - S (W Y) 0) + Y.source (j+1) e i t
  rw [h1, h0, he, X.withoutLocalMass_source_diag]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
