-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.PatternCount
public import TiltedIsing.Impl.Lozenge.TorusPatternCount

/-!
# Rooted connected-pattern count in the planar interface

This supplies the rooted count used by the connecting-union estimate (Lemma 6.11 [`lem:connecting-union-budget`]; the proof of Proposition 6.18 [`prop:sos-conditional-locality`]) from the planar and quotient pattern counts at
§3.2.3 [`sec:sos-positive-expansion`], including quotient patterns that wind around the torus.
-/

@[expose] public section

namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge

/-- The number of rooted connected lozenge patterns is at most `C₀^s`, on the planar honeycomb
and on every honeycomb quotient. The count is of edge-set patterns themselves, rooted at a
triangle in their support. -/
theorem connectedPatternCount :
    ∃ C₀ : ℕ, 0 < C₀ ∧
      (∀ (s : ℕ) (root : HexVertex),
        (rootedLozengePatterns root s).ncard ≤ C₀ ^ s) ∧
      (∀ (L : AddSubgroup HexCoord) (s : ℕ)
        (root : QuotientHexVertex L),
        (TiltedIsing.Impl.Lozenge.TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s) := by
  obtain ⟨C, hC, hplanar⟩ := rootedPatternCount
  obtain ⟨Cq, hCq, hquotient⟩ :=
    TiltedIsing.Impl.Lozenge.TorusPatterns.rootedPatternCount_torus
  refine ⟨max C Cq, Nat.lt_of_lt_of_le hC (Nat.le_max_left C Cq), ?_, ?_⟩
  · intro s root
    exact le_trans (hplanar s root)
      (pow_le_pow_left₀ (Nat.zero_le C) (Nat.le_max_left C Cq) s)
  · intro L s root
    exact le_trans
      (hquotient L s root)
      (pow_le_pow_left₀ (Nat.zero_le Cq) (Nat.le_max_right C Cq) s)

end TiltedIsing.Impl.Interface

end
