-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreMass

/-! # Restricted mass of the signed grouped receiving table -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Restricting the signed table to a set of receiving words costs at
most the mass of the raw rows whose labels lie in that set. The bound
holds for the original grouped table by uniqueness on each fibre. -/
theorem finiteWindowPreparedFibre_restrict_mass_le
    {I : Type*} [Countable I] {m : ℕ} (T κ ρ s r : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (p : I → SectorWord m)
    (hpos : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (hMass : nativeJetFamilyMass (fun i => (p i).1) T κ ρ s r d row < ⊤)
    (v : ∀ q : SectorWord m, VM q.1 m)
    (hv : ∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord m => VM y.1 m)
          (show p i.val = q from i.property)) (row i.val)) E) (v q E))
    (P : SectorWord m → Prop) [DecidablePred P] :
    nativeJetFamilyMass (fun q : SectorWord m => q.1) T κ ρ s r
      (fun q => selectedPlaneDirections ∘ q.2.1) (fun q => if P q then v q else 0) ≤
      nativeJetFamilyMass (fun i => (p i).1) T κ ρ s r d (fun i => if P (p i) then row i else 0) := by
  let U (i : I) := if P (p i) then row i else 0
  have hU : nativeJetFamilyMass (fun i => (p i).1) T κ ρ s r d U < ⊤ := by
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun i => ?_) hMass
    by_cases hi : P (p i)
    · rw [show U i = row i from ite_eq_left hi]
    · simp [U, hi, nativeJetMass]
  obtain ⟨V,hV,hBound⟩ :=
    finiteWindowPreparedFibreMass_of_gradedRows T κ ρ s r hκ hρ hs p hpos d U hd hU
  have hEq (q : SectorWord m) : V q = if P q then v q else 0 := by
    ext E hE
    by_cases hq : P q
    · rw [ite_eq_left hq]
      exact (hV q E hE).unique ((hv q E hE).congr_fun fun i => by
        have hi : p i.val = q := i.property
        simp only [U, ite_eq_left (hi.symm ▸ hq)])
    · rw [ite_eq_right hq, zero_apply]
      refine (hV q E hE).unique (hasSum_zero.congr_fun fun i => ?_)
      have hi : p i.val = q := i.property
      simp only [U, ite_eq_right (hi.symm ▸ hq)]
      have castZero {x y : SectorWord m} (e : x = y) :
          cast (congrArg (fun z : SectorWord m => VM z.1 m) e) (0 : VM x.1 m) = 0 := by
        cases e
        rfl
      rw [castZero hi, zero_apply]
  exact (funext hEq) ▸ hBound

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
