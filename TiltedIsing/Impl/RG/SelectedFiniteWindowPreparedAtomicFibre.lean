-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedReceiverAction
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Carry classification for grouped periodic receiving words -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The native engineering irrelevance of a Taylor branch survives
canonical ordering of the derivatives within each retained leg. -/
theorem finiteWindowReceivingBranch_label_irrelevant
    {f m : ℕ} {d : Fin f → List (Fin 2)} (t : NativePositionTrim f m d)
    (hd : ∀ l, (d l).length ≤ 2) (b : t.Branch) (β : Fin f → Bool × Bool) :
    3 ≤ f/2 + (ordinaryJetOrder (fun l => selectedPlaneDirections
      (β l, receiverJet (t.directions b l) (receiverCap t hd b l))) + m) := by
  have hOrder : ordinaryJetOrder (fun l => selectedPlaneDirections
      (β l, receiverJet (t.directions b l) (receiverCap t hd b l))) =
      ordinaryJetOrder (t.directions b) := by
    apply Finset.sum_congr rfl
    intro l _
    have hp : (selectedPlaneDirections
        (β l, receiverJet (t.directions b l) (receiverCap t hd b l))).Perm
        (t.directions b l) := by
      apply List.perm_iff_count.mpr
      exact receiverJet_counts (β l) (t.directions b l) (receiverCap t hd b l)
    exact hp.length_eq
  rw [hOrder]
  exact t.irrelevant b

/-- A relevant grouped label remains a single contact whenever its
setwise signed fibre comprises contact atoms at the coincident position. -/
theorem finiteWindowPreparedFibre_eq_atom_of_atomicRows
    {I : Type*} {f m : ℕ} (row : I → VM f m) (v : VM f m)
    (hrow : ∀ i, ∃ z, row i = VectorMeasure.dirac 0 z)
    (hs : ∀ E, MeasurableSet E → HasSum (fun i => row i E) (v E)) :
    v = VectorMeasure.dirac 0 (v univ) := by
  apply VectorMeasure.ext
  intro E hE
  by_cases hz : 0 ∈ E
  · rw [VectorMeasure.dirac_apply_of_mem hE hz]
    refine ((hs E hE).congr_fun (fun i => ?_)).unique (hs univ MeasurableSet.univ)
    obtain ⟨z, h⟩ := hrow i
    rw [h, VectorMeasure.dirac_apply_of_mem hE hz,
      VectorMeasure.dirac_apply_of_mem MeasurableSet.univ (mem_univ _)]
  · rw [VectorMeasure.dirac_apply_of_notMem hz]
    have hZero : HasSum (fun _ : I => (0 : ℂ)) 0 := hasSum_zero
    refine ((hs E hE).congr_fun (fun i => ?_)).unique hZero
    obtain ⟨z, h⟩ := hrow i
    rw [h, VectorMeasure.dirac_apply_of_notMem hz]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
