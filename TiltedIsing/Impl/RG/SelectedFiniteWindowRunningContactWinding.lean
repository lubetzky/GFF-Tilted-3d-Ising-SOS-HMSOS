-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceClosure
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedQuarticContact
import TiltedIsing.Impl.Reference.PositionContactVariation

/-! # Transfer of a signed plane contact cap to the window rows -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- A cap for the compensated plane contacts and a signed difference
budget at one evaluation period give the actual running contact bound.
Both absolutely summable readouts use the window's outgoing divisor. -/
theorem p267RunningContactsBoundAt_of_signedWinding_and_planeCap
    (w : Window) (g κ ρ S : ℝ) (hS : 0 < S) (j : ℕ)
    (V : ∀ y : SectorWord 0, VM y.1 0) (U : SelectedPlaneWords)
    (cap : ℝ≥0∞) :
    let T := packet7InitialRadius w.D/2*S
    let R := ((2 : ℝ)^j)⁻¹
    let hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    let hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hS
    let ζ := 1 + zAt w g (j+1)
    let term (l : NativePositionLocalLabel 0) (p : Σ r, FiniteWindowGroupedCutIndex r) :=
      letI : Fact (0 < T) := ⟨hT⟩
      letI : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
      let K := finiteWindowGroupedCut p.2.1 p.2.2
      nativePositionContactAmplitude
        (K.trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2) (nativePositionSourceDegree_le 0))
        (nativePositionTrimGeometryT T R hR) K.colors ζ
        (finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w g j) j S)
          (finiteWindowOrdinaryAsPlaneWords V) p.2) l
    let A l := ∑' p, term l p
    let B l := ∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j U l p
    let weight (l : NativePositionLocalLabel 0) :=
      ENNReal.ofReal (nativeJetContactWeight 0 ρ (R/2) (nativePositionLocalWordLabels.directions 0 l))
    (∀ l, Summable (fun p => ‖term l p‖)) →
    (∀ l, Summable (fun p => ‖finiteWindowGroupedPlaneOrdinaryContact w.D (zAt w g j) ζ j U l p‖)) →
    ((∑ l, weight l * ‖A l-B l‖ₑ) +
      ∑ l, weight l * ‖B l-finiteWindowKineticContacts (zAt w g (j+1)) 0 l‖ₑ) ≤ cap →
    P267RunningContactsBoundAt w g κ ρ S hS j V cap := by
  classical
  intro T R hR hT ζ term A B weight hSum _ hCap
  refine ⟨hSum, ?_⟩
  letI : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
  let sub := finiteWindowKineticContacts (zAt w g (j+1)) 0
  let labels := nativePositionLocalWordLabels
  change nativeJetFamilyMass (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
    (fun l => VectorMeasure.dirac 0 (A l-sub l)) ≤ cap
  have hMass : nativeJetFamilyMass (m := 0) (labels.degree 0) T κ ρ (R/2) (R/2) (labels.directions 0)
      (fun l => VectorMeasure.dirac 0 (A l-sub l)) = ∑ l, weight l * ‖A l-sub l‖ₑ := by
    rw [nativeJetFamilyMass, tsum_fintype]
    apply Finset.sum_congr rfl
    intro l _
    rw [nativeJetMass_dirac_contact ⟨.inl ⟨0,labels.positive 0 l⟩⟩]
    simp only [labels, weight, nativeJetContactWeight, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]
  rw [hMass]
  refine le_trans ?_ hCap
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← mul_add, ← sub_add_sub_cancel (A l) (B l) (sub l)]
  exact mul_le_mul' le_rfl (enorm_add_le _ _)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
