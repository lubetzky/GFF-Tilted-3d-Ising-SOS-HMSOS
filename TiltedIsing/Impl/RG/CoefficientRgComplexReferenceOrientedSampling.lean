-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceGraphSampling
public import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Reference Wick factors in the positive-orientation sampling chart -/

public section

namespace TiltedIsing.Impl.RG

/-- The complex running shell is unchanged by orienting the chart
and relabelling its flavor. In particular the scalar history and the
normalized covariance still refer to the original chart
(§5.4.1 [`sec:infrared-scales`]). -/
theorem criticalComplexShells_referenceLatticeOriented
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (reference : Bool) (k : ℕ)
    (w : Fin 2) (p : ℝ × ℝ) :
    criticalComplexShells (referenceLatticeOriented D) z reference k w p =
      criticalComplexShells D z reference k (referenceLatticeOrientedFlavor D w) p := by
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier,
    adaptedInfraredShellCutoff_referenceLatticeOriented,
    adaptedInfraredCutoff_referenceLatticeOriented, linearDispersion_referenceLatticeOriented,
    localDispersion_referenceLatticeOriented]

/-- The column determinant of the positively oriented sampling chart. -/
theorem coefficientRgReferenceOrientedDet_pos (D : AdaptedInfraredCutoffData) :
    let D' := referenceLatticeOriented D
    0 < (D'.A (1, 0)).1 * (D'.A (0, 1)).2 -
      (D'.A (0, 1)).1 * (D'.A (1, 0)).2 := by
  simpa [referenceLatticeOrientedMatrix, referenceLatticeAdaptedMatrix, Matrix.det_fin_two]
    using referenceLatticeOriented_det_pos D

/-- At physical lattice endpoints the continuum Wick line on the
positively oriented sampling chart is the actual complex Wick line of
the original chart. Endpoint jets keep their black and white signs
under the flavor relabelling (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgComplexReferenceWickGraphLine_oriented_amplitude_lattice
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) {n : ℕ}
    (tail head : Option (Fin n)) (k : ℕ) (w : Fin 2) (black white : JetMultiIndex)
    (hz : ‖z k‖ < 1) (x : Fin n → Fin 2 → ℤ) :
    let D' := referenceLatticeOriented D
    let v := referenceLatticeOrientedFlavor D w
    let atSite : Option (Fin n) → ℤ × ℤ := fun i => i.elim 0 (fun j => (x j 0, x j 1))
    (coefficientRgComplexReferenceWickGraphLine D' (coefficientRgReferenceOrientedDet_pos D)
      z tail head k v black white hz).amplitude (fun i => referenceLatticePoint (x i)) =
      jetShellMultiplierJets
        (fun u => jetShellInverseDensity 1 (criticalComplexShells D z true k u))
        black white w (atSite tail - atSite head) := by
  intro D' v atSite
  rw [coefficientRgComplexReferenceWickGraphLine_amplitude_lattice]
  have hg (q : ℝ × ℝ) :
      criticalComplexShells D' z true k v q = criticalComplexShells D z true k w q := by
    rw [show D' = referenceLatticeOriented D from rfl, criticalComplexShells_referenceLatticeOriented,
      show v = referenceLatticeOrientedFlavor D w from rfl, referenceLatticeOrientedFlavor_involutive]
  have hb (q : ℝ × ℝ) :
      jetLegMultiplier (jetBlackLabel v) black q = jetLegMultiplier (jetBlackLabel w) black q := by
    have h (f : Fin 2) : jetLabelSign (jetBlackLabel f) = 1 := by
      fin_cases f <;> rfl
    simp only [jetLegMultiplier, h]
  have hw (q : ℝ × ℝ) :
      jetLegMultiplier (jetWhiteLabel v) white q = jetLegMultiplier (jetWhiteLabel w) white q := by
    have h (f : Fin 2) : jetLabelSign (jetWhiteLabel f) = -1 := by
      fin_cases f <;> rfl
    simp only [jetLegMultiplier, h]
  rw [jetShellMultiplierJets_eq_reference_fourierInv, jetShellMultiplierJets_eq_reference_fourierInv]
  simp only [hb, hw, hg, atSite]

end TiltedIsing.Impl.RG
