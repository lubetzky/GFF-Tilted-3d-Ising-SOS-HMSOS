-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopClipping
import TiltedIsing.Impl.Reference.GMT17NativeSecondConnected
import all TiltedIsing.Impl.Reference.GMT17NativeTopConnected
import Mathlib.Tactic

/-! # Native top-shell readouts on a fixed spatial window

The same diameter truncation approximates both generated readouts
uniformly in the period at each connected order.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock TiltedIsing.Impl.Grassmann SiteCluster
open scoped ENNReal

/-- The pair of signed readouts of the full-degree diameter-truncated
top-shell coefficient. -/
noncomputable def topClippedPair (n : ℕ) (v : ℝ) (k : ℕ) (D : ℝ) : ℂ × ℂ :=
  let Y := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
    (topClippedLogCoefficient n v k D)
  (ell n Y, ratio n Y)

private theorem chargedReadout_sub (n : ℕ) (U V : Algebra (2 * pairCount n)) :
    let F := ExteriorAlgebra.map (nativeChargedExternalReturn (pairCount n))
    (ell n (F U), ratio n (F U)) - (ell n (F V), ratio n (F V)) =
      (ell n (F (U - V)), ratio n (F (U - V))) := by
  simp only [map_sub, ← ellLinear_apply, ← ratioLinear_apply, Prod.mk_sub_mk]

/-- Both signed native top-shell readouts have a uniform spatial
truncation error with a first-moment reserve and a summable order bound. -/
theorem topClippedPair_error :
    ∃ B r : ℝ, 0 ≤ B ∧ 0 < r ∧ ∀ (n : ℕ) (v : ℝ), |v| < r → ∀ k (D : ℝ), 0 ≤ D →
      let Y := nativeLogCoefficient n 0 (barePotential n v) (k + 1)
      ‖(ell n Y, ratio n Y) - topClippedPair n v k D‖ ≤
        B * |v| * (1 / 2 : ℝ) ^ k / (1 + D) := by
  obtain ⟨B, r, hB, hr, herr⟩ := topClippedLogCoefficient_error
  refine ⟨147456 * B, r, by positivity, hr, ?_⟩
  intro n v hv k D hD
  dsimp only
  rw [nativeLogCoefficient_eq_charged, ratio_bare, preparedPotential_bare_eq, topClippedPair,
    chargedReadout_sub]
  have hbound : 0 ≤ B * |v| * (1 / 2 : ℝ) ^ k / (1 + D) := by positivity
  have h (g : Fin (2 * (2 * pairCount n))) :
      rootedSpatialMass (nativeGeneratorPosition n) g 1
        (siteLogCoefficient (nativeChargedCovariance n (finiteCovariance n 0 0))
          (nativeChargedInput n (barePotential n v)) (k + 1) -
            topClippedLogCoefficient n v k D) ≤ B * |v| * (1 / 2 : ℝ) ^ k / (1 + D) := by
    apply (ENNReal.ofReal_le_ofReal_iff hbound).mp
    rw [div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    exact herr n v hv k g D hD
  refine (chargedPair_bound_of_rooted n _ hbound h).trans_eq ?_
  ring

end TiltedIsing.Impl.Reference.GMT17Native
