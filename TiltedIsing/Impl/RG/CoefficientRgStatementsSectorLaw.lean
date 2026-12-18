-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Exact coefficient-RG sector laws

The source conditions the positive completion weight on fixed orientation
counts, Theorem 5.1 [`thm:coefficient-rg`]. The carrier below keeps orientation-labelled edge
orbits (including parallel orbits on short quotients), and normalizes the
completion weight on the requested nonempty count sector.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical

noncomputable section

local instance coefficientRgTorusVerticesFintype (T : RGTorusShape) :
    Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  exact Fintype.ofFinite _

local instance coefficientRgEdgeOrbitFintype (T : RGTorusShape) :
    Fintype (RGTorusEdgeOrbit T) := inferInstance

local instance coefficientRgPerfectMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- Orientation counts of an edge-orbit perfect matching. The three coordinates
count edges with the corresponding direction label, Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def rgTorusPerfectMatchingOrientationCounts {T : RGTorusShape}
    (M : RGTorusPerfectEdgeMatching T) : Fin 3 → ℕ :=
  fun i => (M.1.filter fun e => e.2 = i).card

/-- The unnormalized positive completion weight restricted to one exact
orientation-count sector. The sector predicate is retained on the full
matching carrier, so its support is precisely that sector, Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def coefficientRgSectorWeight {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (M : RGTorusPerfectEdgeMatching T) : ENNReal :=
  if rgTorusPerfectMatchingOrientationCounts M = k then
    ENNReal.ofReal (rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1)
  else 0

/-- The normalized exact-sector law with weight
`rgTorusPatternCompletion (F.torusCoefficient β ξ T hT) M.1`.
The nonemptiness argument is explicit because normalization is a probability
law only for an attainable sector, Theorem 5.1 [`thm:coefficient-rg`]. -/
@[expose] def coefficientRgSectorLaw {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = k) :
    PMF (RGTorusPerfectEdgeMatching T) := by
  classical
  let w : RGTorusPerfectEdgeMatching T → ENNReal :=
    coefficientRgSectorWeight F hβ hξ T hT k
  have hsum_pos : (0 : ENNReal) < ∑ M : RGTorusPerfectEdgeMatching T, w M := by
    obtain ⟨M₀, hM₀⟩ := hk
    have hM₀pos : 0 < w M₀ := by
      dsimp [w, coefficientRgSectorWeight]
      rw [if_pos hM₀]
      exact ENNReal.ofReal_pos.mpr
        (F.torusWeight_positive β hβ ξ hξ T hT M₀)
    have hM₀le : w M₀ ≤ ∑ M : RGTorusPerfectEdgeMatching T, w M :=
      Finset.single_le_sum (fun M _ => bot_le)
        (Finset.mem_univ M₀)
    exact hM₀pos.trans_le hM₀le
  have hsum_top : (∑' M : RGTorusPerfectEdgeMatching T, w M) ≠ ⊤ := by
    rw [tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro M hM
    by_cases hs : rgTorusPerfectMatchingOrientationCounts M = k
    · simp [w, coefficientRgSectorWeight, hs]
    · simp [w, coefficientRgSectorWeight, hs]
  exact PMF.normalize w (by rw [tsum_fintype]; exact ne_of_gt hsum_pos) hsum_top

theorem coefficientRgSectorLaw_apply {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (T : RGTorusShape)
    (hT : T ∈ F.tori) (k : Fin 3 → ℕ)
    (hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M = k)
    (M : RGTorusPerfectEdgeMatching T) :
    coefficientRgSectorLaw F hβ hξ T hT k hk M =
      coefficientRgSectorWeight F hβ hξ T hT k M *
        (∑ M' : RGTorusPerfectEdgeMatching T,
          coefficientRgSectorWeight F hβ hξ T hT k M')⁻¹ := by
  classical
  rw [coefficientRgSectorLaw, PMF.normalize_apply]
  rw [tsum_fintype]

end

end TiltedIsing.Impl.RG

end
