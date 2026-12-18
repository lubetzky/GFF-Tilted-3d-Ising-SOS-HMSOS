-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryRowsAt
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrence
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedKineticEnvelope
import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedKineticOrders
import all TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneMass

/-! # Signed retained-cut kinetic orders from the common ordinary rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The priced cuts of a prepared table sum to the actual auxiliary
kinetic order of the fixed window at the evaluation period. -/
theorem rowsAt_levelOrder_hasSum_of_cutPrice
    (w : Window) (g κ ρ S : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hS : 0 < S)
    (j : ℕ) (hSize : (2 * Real.pi / packet7InitialRadius w.D) * 2^j ≤ S)
    (B A : ℝ≥0∞) (hBA : B+A < ⊤)
    (v : ∀ y : SectorWord 0, VM y.1 0) (hv : RowsAt w g κ ρ j S hS B A v)
    (E : (Σ r, FiniteWindowGroupedCutIndex r) → ℝ≥0∞) (hE : (∑' p, E p) < ⊤) :
    let aux : Window := ⟨w.D,S,hS,w.M⟩
    let U := finiteWindowOrdinaryAsPlaneWords v
    let read := finiteWindowGroupedKineticTerm aux (zAt w g j) j U
    (∀ p, ‖read p‖ₑ ≤ E p) →
    ∀ r, HasSum (fun k : FiniteWindowGroupedCutIndex r => read ⟨r,k⟩) (levelOrder w g j S r) := by
  intro aux U read hPrice r
  let R := ((2 : ℝ)^j)⁻¹
  let T := packet7InitialRadius w.D/2*S
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hRT : 0 < ((2 : ℝ)^j)⁻¹*(packet7InitialRadius w.D/2*S) :=
    mul_pos hR (mul_pos (packet7InitialRadius_half_pos w.D) hS)
  letI : Fact (0 < R*T) := ⟨hRT⟩
  have hMass : nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ R R
      (fun y => selectedPlaneDirections ∘ y.2.1) v < ⊤ := by
    have h := hv.1.trans_lt hBA
    simpa only [nativeJetFamilyMassAt, dite_eq_left hRT] using h
  have hFin (p : SelectedScalarInputWord) :
      IsFiniteMeasure (U p.1.val 0 p.2 Fin.elim0).variation :=
    isFiniteMeasure_variation_of_nativeJetMass_lt_top T κ ρ R R hκ hρ hR p.1.property.2
      (selectedPlaneDirections ∘ p.2) (v ⟨p.1.val,p.2,Fin.elim0⟩)
      ((ENNReal.le_tsum (⟨p.1.val,p.2,Fin.elim0⟩ : SectorWord 0)).trans_lt hMass)
  have hSum : Summable (fun k : FiniteWindowGroupedCutIndex r => read ⟨r,k⟩) := by
    apply (tsum_enorm_ne_top_iff_summable_norm.mp ?_).of_norm
    exact ((ENNReal.tsum_le_tsum fun k : FiniteWindowGroupedCutIndex r => hPrice ⟨r,k⟩).trans_lt
      ((ENNReal.tsum_comp_le_tsum_of_injective
        (show Function.Injective (fun k : FiniteWindowGroupedCutIndex r =>
          (⟨r,k⟩ : Σ r, FiniteWindowGroupedCutIndex r)) from fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        E).trans_lt hE)).ne
  exact finiteWindowLevelOrder_hasSum_of_groupedKineticCuts w g S j r hS hSize U hFin
    hv.2.2.2.2 hSum

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
