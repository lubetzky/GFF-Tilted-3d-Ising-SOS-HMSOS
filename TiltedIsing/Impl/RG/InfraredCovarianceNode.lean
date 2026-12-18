-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialOrders
public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeReconstruction
public import TiltedIsing.Impl.RG.InfraredCovarianceGramRemainder
import Mathlib.Tactic

/-! # Scale bounds and linear comparison

The complete Lemma 5.18 [`lem:infrared-covariance`], in the unphased
convention fixed. The Hilbert spaces in the Gram clauses
are the actual complex L² spaces of the momentum annuli.
-/

public section
namespace TiltedIsing.Impl.RG

/-- Enlarging the common vector bound preserves a Gram representation. -/
theorem HasInfraredGramRepresentation.mono {D : InfraredShellData} {j : ℕ}
    {f : ℤ × ℤ → ℂ} {a b : ℝ}
    (h : HasInfraredGramRepresentation D j f a) (hab : a ≤ b) :
    HasInfraredGramRepresentation D j f b := by
  obtain ⟨A, B, heq, hA, hB⟩ := h
  exact ⟨A, B, heq, fun x => (hA x).trans hab, fun y => (hB y).trans hab⟩

/-- `lem:infrared-covariance` (Lemma 5.18 [`lem:infrared-covariance`]): all spatial derivative
orders, both weighted lattice bounds, both annular-L² Gram bounds,
linear oddness, and the absolutely convergent zero-sum identity. -/
theorem infraredCovarianceNode (D : InfraredShellData) :
    (∀ m : ℕ, ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ InfraredSpatialEstimates D m C c) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ j flavor,
      HasInfraredGramRepresentation D j (shellCovariance D j flavor)
        (C * Real.sqrt (infraredScale D j)) ∧
      HasInfraredGramRepresentation D j
        (fun x => shellCovariance D j flavor x - linearShellCovariance D j flavor x)
        (C * infraredScale D j)) ∧
    (∀ j flavor x, linearShellCovariance D j flavor (-x) =
      -linearShellCovariance D j flavor x) ∧
    (∀ j flavor, Summable (shellCovariance D j flavor) ∧
      ∑' x : ℤ × ℤ, shellCovariance D j flavor x = 0) := by
  refine ⟨shellCovariance_uniform_spatial_estimates D, ?_,
    linearShellCovariance_neg D, fun j flavor =>
      ⟨shellCovariance_summable D j flavor, shellCovariance_tsum_eq_zero D j flavor⟩⟩
  obtain ⟨Cg, hCg, hg⟩ := shellCovariance_uniform_gram D
  obtain ⟨Cr, hCr, hr⟩ := shellCovarianceRemainder_uniform_gram D
  refine ⟨Cg + Cr, by positivity, ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  exact ⟨(hg j flavor).mono (by gcongr; linarith),
    (hr j flavor).mono (by gcongr; linarith)⟩

end TiltedIsing.Impl.RG
