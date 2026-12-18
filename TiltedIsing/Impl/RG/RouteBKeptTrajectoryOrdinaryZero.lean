-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectory
import all TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedShellContact
import all TiltedIsing.Impl.Reference.PlaneGradedEmbedding
import TiltedIsing.Impl.Reference.PlaneRowsZero
import TiltedIsing.Impl.Reference.FreeRun

/-! # The signed ordinary recurrence at zero coupling -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The grouped successor has zero ordinary words when both the incoming
ordinary words and the coupling are zero. -/
theorem routeB_keptOrdinaryStep_zero_of_zeroWords
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Y Y' : SelectedPlaneWords)
    (hY : ∀ q : SectorWord 0, Y q.1 0 q.2.1 q.2.2 = 0)
    (hY' : ∀ q : SectorWord 0, Y' q.1 0 q.2.1 q.2.2 = 0) :
    RouteBKeptOrdinaryStep D 0 j Y Y' := by
  classical
  let U := finiteWindowOrdinaryAsPlaneWords (fun q => Y q.1 0 q.2.1 q.2.2)
  let z := nativeStepRatio D (0 : ℂ)
  let A (l : NativePositionLocalLabel 0) :=
    (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j U l p) -
      finiteWindowKineticContacts (z (j+1)) 0 l
  change StagedOrdinaryGroupedPlaneStep D (z j) (1+z (j+1)) j U A
    (fun q => Y' q.1 0 q.2.1 q.2.2)
  have hz (k : ℕ) : z k = 0 := add_eq_left.mp (nativeDivisor_zero_coupling D k)
  have hRaw (p : Σ r, FiniteWindowGroupedCutIndex r) :
      finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio D j (z j)) U p.2 = 0 := by
    unfold finiteWindowGroupedOrdinaryCutAt
    exact shellSubset_coefficient_zero _ _ _ _ _ _ _ _ 0 (hY _)
  have hA (l : NativePositionLocalLabel 0) : A l = 0 := by
    have hContact (p : Σ r, FiniteWindowGroupedCutIndex r) :
        finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j U l p = 0 := by
      unfold finiteWindowGroupedPlaneOrdinaryContact
      dsimp only
      rw [hRaw p, hz, add_zero]
      exact planeContactAmplitude_zero _ _ _
    have hKin : finiteWindowKineticContacts 0 0 l = 0 := by
      rcases l with ⟨β, _ | ⟨k,a⟩⟩ | β <;> simp [finiteWindowKineticContacts]
    have hSum : (∑' p, finiteWindowGroupedPlaneOrdinaryContact D (z j) (1+z (j+1)) j U l p) = 0 := by
      simp only [hContact, tsum_zero]
    dsimp only [A]
    rw [hSum, hz, hKin, sub_zero]
  unfold StagedOrdinaryGroupedPlaneStep
  dsimp only
  intro q E hE
  rw [hY' q, zero_apply]
  refine hasSum_zero.congr_fun ?_
  rintro ⟨p,hp⟩
  cases p with
  | inl p =>
    simp only [nativePositionTrimFamily, hRaw p.1, NativePositionTrim.measure_zero, smul_zero]
    cases hp
    rfl
  | inr p =>
    simp only [hA p, VectorMeasure.dirac_zero]
    cases hp
    rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
