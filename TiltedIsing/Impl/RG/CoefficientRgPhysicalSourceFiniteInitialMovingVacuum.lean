-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
public import TiltedIsing.Impl.RG.TorusFirstTreesConstantRooting

/-! # Absolute summation of the moving ultraviolet vacuum coefficient -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge
open scoped ENNReal

private theorem movingInputSupport_nonempty
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J) :
    (torusFirstTreesInputSupport p).Nonempty := by
  rw [← torusFirstTrees_inputPattern_support]
  obtain ⟨e, he⟩ := (torusFirstTreesInputPattern p).property.1
  exact ⟨e.1.val, Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩⟩

/-- The constant coefficient has no retained leg to pin. Summing its
input root over the finite torus pays the vacuum series, with its
original connected factorial (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingVacuumSeries_le_of_rootedTupleBound
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (fast slow : ℝ × ℝ → ℂ)
    (rB rW : ℝ) (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (base : TorusFirstTreesInput T J → ℂ) (A : RGTorusEdgeOrbit T → ℂ)
    (activity : TorusFirstTreesInput T J → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (B : ℝ≥0∞) (hB : B ≠ ⊤)
    (hroot : ∀ x, firstTreePatternSeries torusFirstTreesInputSupport activity k x ≤ B)
    (htuple : ∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T J),
      ENNReal.ofReal ‖torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out p base A ∅‖ ≤
        firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p) :
    let f (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T J)) :=
      torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base A ∅ /
        ((i.1+1).factorial : ℂ)
    (∑' i, ENNReal.ofReal ‖f i‖) ≤
      (Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞) * B ∧
      Summable (fun i => ‖f i‖) := by
  intro f
  let support := torusFirstTreesInputSupport (T := T) (F := J)
  let V := QuotientHexVertex (rgPeriodLattice T.basis)
  have h := torusFirstTrees_absoluteConstantSeries_le_of_tupleBound support activity k
    (fun i => torusFirstTreesMovingSiteTupleCoefficient w y fast slow rB rW out i.2 base A ∅) htuple
  have hsum : (∑' i, ENNReal.ofReal ‖f i‖) ≤ (Fintype.card V : ℝ≥0∞) * B := by
    refine h.trans ((firstTreeWindowPatternSeries_le_roots support activity k Finset.univ
      (fun p => ⟨movingInputSupport_nonempty p, Finset.subset_univ _⟩)).trans ?_)
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ => hroot x)
  refine ⟨hsum, ?_⟩
  have hfin := ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hB) hsum
  simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfin

end TiltedIsing.Impl.RG
