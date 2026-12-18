-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeForestTaylor
import Mathlib.Tactic

/-! # Circle evaluation of the physical principal section jet -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Evaluating the actual finite `Cₚ` jet at one scalar is the finite
sum of its physical section covariance coefficients. The coefficient
carrier and the matched white/black site gauges are unchanged. -/
theorem uvPrincipalSectionJet_entry_eval_eq_sum
    {T : RGTorusShape} {n m : ℕ}
    (y : Fin 3 → ℂ) (o : X[T] → HexCoord) (loc : HexVertex → Fin n)
    (fast : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (C M : Matrix (Fin m) (Fin m) ℂ)
    (W : Matrix (Fin m) (Fin n) ℂ) (N : ℕ) (z : ℂ) :
    let coeff (q : ℕ) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b =>
      (if q = 0 then fast a b else 0) +
        ∑ d, ∑ f, B a d * (C * (-(M.transpose * C))^q) d f * W f b
    let CP (i j : Fin (Fintype.card X[T])) :=
      uvCompensatorJet N (fun q =>
        physicalT3MatchedSiteCovariance y o loc (coeff q) i j)
    ∀ i j, (CP i j).eval z =
      ∑ q : Fin (N+1), z^(q.val) *
        physicalT3MatchedSiteCovariance y o loc (coeff q.val) i j := by
  intro coeff CP i j
  simp only [CP, uvCompensatorJet, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro q hq
  ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
