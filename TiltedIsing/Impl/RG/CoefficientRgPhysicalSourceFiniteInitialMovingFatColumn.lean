-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingTransformedRows
public import TiltedIsing.Impl.RG.TorusFirstTreesFatStencil
import TiltedIsing.Impl.RG.TorusFirstStepSpatialCoordinates

/-! # The original patch column on moving ultraviolet rows

A complete patch column acts on the sampled row by the original
Kasteleyn symbol, including at zeros of the symbol (the proof of Lemma 5.27 [`lem:moving-first-integration`]).
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge

/-- Applying an interior patch column to a moving row multiplies its
symbol by the original Kasteleyn symbol. Each incoming orientation is
retained, even if different orientations have the same quotient vertex. -/
theorem torusFirstTrees_movingFatPatchColumn_eq
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (j : Fin n) (hj : S.patch j ≠ none)
    (hinterior : ∀ d, ∃ i, S.patch i = S.patch j ∧
      S.black i = torusFirstTreesIncomingBlack (S.white j) d)
    (m : ℝ × ℝ → ℂ) (q : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let Γ := torusFirstStepModePeriodLattice T
    let M := torusFirstStepModeQuotientEquiv T
    let base := QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset 2))
    let K := torusEntropyPatches_actualBerezinPatchKernel T w y
    (∑ i, rgTorusPatchMatrix S K i j *
      (torusFirstStepModeGauge y *
        torusFirstStepMovingPeriodicRow T y m (q - M (S.black i).val.1))) =
    torusFirstStepMovingPeriodicRow T y (fun k => kasteleynSymbol w k * m k)
      (q - M (S.white j).val.1 + base) := by
  classical
  intro Γ M base K
  let f (i : Fin n) := torusFirstStepModeGauge y *
    torusFirstStepMovingPeriodicRow T y m (q - M (S.black i).val.1)
  change (∑ i, rgTorusPatchMatrix S K i j • f i) = _
  rw [torusFirstTrees_fatPatchColumn_retainedDirections S w y f j hj]
  refine Eq.trans (Finset.sum_congr rfl (fun d _ => ?_))
    (torusFirstStep_movingPeriodicRow_kasteleynStencil T w y hy₀ hy₁ hy₂ m
      (q - M (S.white j).val.1 + base))
  obtain ⟨i, hi⟩ := hinterior d
  rw [Finset.sum_eq_single i]
  · rw [ite_eq_left hi, smul_eq_mul]
    have hpos : (S.black i).val.1 =
        (S.white j).val.1 - QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset d) := by
      rw [hi.2]
      change (quotientNeighbor (rgPeriodLattice T.basis) (S.white j).val d).1 = _
      simp [quotientNeighbor, (S.white j).property, sub_eq_add_neg]
    have hrow : q - M (S.black i).val.1 =
        (q - M (S.white j).val.1 + base) +
          (QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset d)) - base) := by
      have hm : M (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (honeycombOffset d)) =
          QuotientAddGroup.mk' Γ (torusFirstStepModeCoordinates (honeycombOffset d)) :=
        torusFirstStepModeQuotientEquiv_mk T _
      rw [hpos, map_sub, hm]
      abel
    dsimp only [f]
    rw [hrow]
    ring
  · intro i' _ hne
    exact ite_eq_right fun hi' => hne (S.black_injective (hi'.2.trans hi.2.symm))
  · simp

end TiltedIsing.Impl.RG
