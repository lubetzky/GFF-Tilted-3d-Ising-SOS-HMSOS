-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceClosure
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import all TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
import TiltedIsing.Impl.Reference.NativeSeedStepMass
import all TiltedIsing.Impl.Reference.FreeRun

/-! # The zero-coupling ordinary preparation and contact cap -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

private theorem zeroOrdinaryCut (w : Window) (S : ℝ) (hS : 0 < S)
    (j : ℕ) (p : Σ r, FiniteWindowGroupedCutIndex r)
    [Fact (0 < packet7InitialRadius w.D/2*S)] :
    finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w 0 j) j S)
      (finiteWindowOrdinaryAsPlaneWords (fun _ => 0)) p.2 = 0 := by
  have hz : zAt w 0 j = 0 := by
    simp only [zAt,localAt,finiteWindow_ordinary_zero_coupling,scalarRatio_zero_potential]
  have hn : nativeStepRatio w.D 0 j = 0 := by
    have h : 1 + nativeStepRatio w.D 0 j = 1 := nativeDivisor_zero_coupling w.D j
    exact add_eq_left.mp h
  rw [hz, ← hn, selectedTorusGeometryAtRatio_native]
  exact (finiteWindowGroupedCut p.2.1 p.2.2).coefficientT_zero w.D 0 j hS 0 _
    (Fin.elim0 : Fin 0 → Σ k : Fin (p.1+1), Fin 0) _ _

/-- At zero coupling the zero ordinary tables give the exact prepared
read and the vanishing signed restored contacts, at every evaluation
period. In particular the contact estimate uses a zero cap. -/
theorem rowsAt_zero_coupling_and_runningContacts
    (w : Window) (κ ρ S : ℝ) (hS : 0 < S) (j : ℕ) :
    RowsAt w 0 κ ρ j S hS 0 0 (fun _ => 0) ∧
    P267RunningContactsBoundAt w 0 κ ρ S hS j (fun _ => 0) 0 := by
  classical
  have hz (k : ℕ) : zAt w 0 k = 0 := by
    simp only [zAt,localAt,finiteWindow_ordinary_zero_coupling,scalarRatio_zero_potential]
  constructor
  · unfold RowsAt nativeJetFamilyMassAt
    have hSize : 0 < ((2 : ℝ)^j)⁻¹ * (packet7InitialRadius w.D/2*S) :=
      mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
        (mul_pos (packet7InitialRadius_half_pos w.D) hS)
    simp only [dite_eq_left hSize, ite_self, nativeJetFamilyMass, nativeJetMass, VectorMeasure.variation_zero,
      lintegral_zero_measure, mul_zero, tsum_zero, zero_add, le_refl, true_and,
      zero_apply, VectorMeasure.dirac_zero, implies_true,
      finiteWindow_ordinary_zero_coupling, hz, nativeShellInput_free, finiteWindowTransferWord_zero,
      map_zero]
    exact fun _ => hasSum_zero
  · let T := packet7InitialRadius w.D/2*S
    let R := ((2 : ℝ)^j)⁻¹
    have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
    have hT : 0 < T := mul_pos (packet7InitialRadius_half_pos w.D) hS
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let : Fact (0 < (R/2)*T) := ⟨mul_pos (half_pos hR) hT⟩
    have hTerm (l : NativePositionLocalLabel 0) (p : Σ r, FiniteWindowGroupedCutIndex r) :
        let K := finiteWindowGroupedCut p.2.1 p.2.2
        nativePositionContactAmplitude (K.trim (fun k => selectedPlaneDirections ∘ (p.2.1 k).2)
          (nativePositionSourceDegree_le 0)) (nativePositionTrimGeometryT T R hR) K.colors
          (1 + zAt w 0 (j+1))
          (finiteWindowGroupedOrdinaryCutAt (selectedTorusGeometryAtRatio w.D (zAt w 0 j) j S)
            (finiteWindowOrdinaryAsPlaneWords (fun _ => 0)) p.2) l = 0 := by
      dsimp only
      rw [zeroOrdinaryCut w S hS j p]
      exact nativePositionContactAmplitudeT_zero _ _ _ _ _ _ _
    have hKinetic (l : NativePositionLocalLabel 0) : finiteWindowKineticContacts (zAt w 0 (j+1)) 0 l = 0 := by
      rw [hz]
      rcases l with ⟨β,axis⟩ | β
      · cases axis <;> simp [finiteWindowKineticContacts]
      · simp [finiteWindowKineticContacts]
    dsimp only [T, R] at hTerm
    unfold P267RunningContactsBoundAt
    dsimp only
    simp only [hTerm, hKinetic, norm_zero, summable_zero, tsum_zero, sub_zero,
      VectorMeasure.dirac_zero, nativeJetFamilyMass, nativeJetMass,
      VectorMeasure.variation_zero, lintegral_zero_measure, mul_zero, le_refl, and_self, implies_true]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
