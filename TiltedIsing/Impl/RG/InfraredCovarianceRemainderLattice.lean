-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import Mathlib.Tactic

/-! # Weighted lattice bound for the actual comparison covariance -/

public section
namespace TiltedIsing.Impl.RG

/-- The comparison interpolation restricts to the actual lattice
covariance difference. -/
theorem shellCovarianceRemainderInterpolation_at_lattice (D : InfraredShellData)
    (j : ℕ) (flavor : Fin 2) (x : ℤ × ℤ) :
    shellCovarianceRemainderInterpolation D j flavor (x.1, x.2) =
      shellCovariance D j flavor x - linearShellCovariance D j flavor x := by
  simp only [shellCovarianceRemainderInterpolation, shellCovarianceInterpolation_at_lattice,
    linearShellCovarianceInterpolation_at_lattice]

/-- At derivative order zero the source weighted comparison norm is
uniformly bounded, including absolute summability of its defining series. -/
theorem shellCovarianceRemainder_uniform_weightedL1_zero (D : InfraredShellData) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ j flavor,
      Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (infraredScale D j * momentumNorm (x.1, x.2))) *
        ‖shellCovariance D j flavor x - linearShellCovariance D j flavor x‖) ∧
      infraredWeightedL1 (infraredScale D j) c
        (fun x => shellCovariance D j flavor x - linearShellCovariance D j flavor x) ≤ C := by
  obtain ⟨A, c, hA, hc, hb⟩ := shellCovarianceRemainderInterpolation_uniform_bound_zero D
  obtain ⟨K, hK, hw⟩ := infraredWeightedL1_le_of_decay c D.dStar.1 hc D.dStar.property
  refine ⟨K * A, c, mul_pos hK hA, hc, ?_⟩
  intro j flavor
  have hs : 0 < infraredScale D j := by simp [infraredScale, D.dStar.property]
  have h := hw (infraredScale D j) (A * infraredScale D j ^ 2) hs
    (infraredScale_le_dStar D j) (mul_nonneg hA.le (sq_nonneg _))
    (fun x => shellCovariance D j flavor x - linearShellCovariance D j flavor x)
    (fun x => by simpa only [shellCovarianceRemainderInterpolation_at_lattice] using hb j flavor (x.1, x.2))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  field_simp

end TiltedIsing.Impl.RG
