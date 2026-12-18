-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass

/-! # Signed defects after regrouping the outgoing prepared rows -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Regrouping two prepared row families with identical tags sends their
signed difference to the difference of the two grouped tables. The
receiving word defect is bounded by the mass of the aligned row defects. -/
theorem finiteWindowPreparedFibreMass_sub_le_of_gradedRows
    {I : Type*} [Countable I] {m : ℕ} (T κ a s r : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s) (p : I → SectorWord m)
    (hpos : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (U V : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (u v : ∀ q : SectorWord m, VM q.1 m)
    (hU : ∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord m => VM y.1 m)
          (show p i.val = q from i.property)) (U i.val)) E) (u q E))
    (hV : ∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord m => VM y.1 m)
          (show p i.val = q from i.property)) (V i.val)) E) (v q E)) :
    nativeJetFamilyMass (fun q : SectorWord m => q.1) T κ a s r
      (fun q => selectedPlaneDirections ∘ q.2.1) (u-v) ≤
      nativeJetFamilyMass (fun i => (p i).1) T κ a s r d (U-V) := by
  by_cases h : nativeJetFamilyMass (fun i => (p i).1) T κ a s r d (U-V) < ⊤
  swap
  · rw [not_lt_top_iff.mp h]
    exact le_top
  obtain ⟨w,hw,hMass⟩ := finiteWindowPreparedFibreMass_of_gradedRows T κ a s r
    hκ ha hs p hpos d (U-V) hd h
  have hEq : w = u-v := by
    funext q
    apply VectorMeasure.ext
    intro E hE
    apply (hw q E hE).unique
    have hRead := (hU q E hE).sub (hV q E hE)
    change HasSum _ (u q E-v q E) at hRead
    simp only [Pi.sub_apply, VectorMeasure.sub_apply]
    refine hRead.congr_fun fun i => ?_
    obtain ⟨i,hi⟩ := i
    change p i = q at hi
    subst q
    rfl
  simpa only [hEq] using hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
