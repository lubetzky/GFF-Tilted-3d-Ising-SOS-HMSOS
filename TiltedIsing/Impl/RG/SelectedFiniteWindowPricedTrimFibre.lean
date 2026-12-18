-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreEnvelope
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedAtomicFibre
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Grouping the priced Taylor branches and the actual contact rows -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Canonical word of a Taylor branch. Only the order of the two
coordinate derivatives on an individual leg is canonicalized. -/
@[expose] noncomputable def finiteWindowTrimBranchWord
    {f m : ℕ} {d : Fin f → List (Fin 2)} (trim : NativePositionTrim f m d)
    (hd : ∀ l, (d l).length ≤ 2) (β : Fin f → Bool × Bool) (χ : Fin m → Fin 3)
    (b : trim.Branch) : SectorWord m :=
  ⟨f, fun l => (β l, receiverJet (trim.directions b l) (receiverCap trim hd b l)), χ⟩

/-- Canonicalizing the derivatives of the outgoing word preserves the
engineering derivative order of the actual Taylor branch. -/
theorem finiteWindowTrimBranchWord_order
    {f m : ℕ} {d : Fin f → List (Fin 2)} (trim : NativePositionTrim f m d)
    (hd : ∀ l, (d l).length ≤ 2) (β : Fin f → Bool × Bool) (χ : Fin m → Fin 3)
    (b : trim.Branch) :
    ordinaryJetOrder (selectedPlaneDirections ∘ (finiteWindowTrimBranchWord trim hd β χ b).2.1) =
      ordinaryJetOrder (trim.directions b) := by
  apply Finset.sum_congr rfl
  intro l _
  change (selectedPlaneDirections (β l, receiverJet (trim.directions b l)
    (receiverCap trim hd b l))).length = (trim.directions b l).length
  exact (List.perm_iff_count.mpr (receiverJet_counts _ _ _)).length_eq

/-- Signed localization and restoration can be grouped on the common
outgoing labels with the row price pushed to each fibre. In particular,
a relevant output word is supported on the coincident contact atom.
The measures and their prices are kept on the same branch index. -/
theorem finiteWindowPreparedTrimFibre_of_branchPrice
    {I C : Type*} [Countable I] [Countable C] {m : ℕ} {f : I → ℕ}
    {dirs : ∀ i, Fin (f i) → List (Fin 2)} (hpos : ∀ i, 0 < f i)
    (hd : ∀ i l, (dirs i l).length ≤ 2)
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
    (β : ∀ i, Fin (f i) → Bool × Bool) (χ : ∀ _ : I, Fin m → Fin 3)
    (geometry : NativePositionTrimGeometry) (ζ : ℂ) (U : ∀ i, VM (f i) m)
    (contact : C → SectorWord m) (hc : ∀ i, 0 < (contact i).1) (amp : C → ℂ)
    (T κ a s r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s)
    (e : NativePositionTrimFamilyLabel trim ⊕ C → ℝ≥0∞) (he : (∑' i, e i) < ⊤) :
    let p : NativePositionTrimFamilyLabel trim ⊕ C → SectorWord m :=
      Sum.elim (fun i => finiteWindowTrimBranchWord (trim i.1) (hd i.1) (β i.1) (χ i.1) i.2) contact
    let d : ∀ i, Fin (p i).1 → List (Fin 2)
      | .inl i => (trim i.1).directions i.2
      | .inr i => selectedPlaneDirections ∘ (contact i).2.1
    let row : ∀ i, VM (p i).1 m
      | .inl i => nativePositionTrimFamily trim geometry ζ U i
      | .inr i => VectorMeasure.dirac 0 (amp i)
    (∀ i, nativeJetMass T κ a s r (d i) (row i) ≤ e i) →
    ∃ v : ∀ q : SectorWord m, VM q.1 m,
      (∀ q E, MeasurableSet E → HasSum (fun i : p ⁻¹' {q} =>
        (cast (congrArg (fun z : SectorWord m => VM z.1 m)
          (show p i.val = q from i.property)) (row i.val)) E) (v q E)) ∧
      (∀ q, nativeJetMass T κ a s r (selectedPlaneDirections ∘ q.2.1) (v q) ≤
        ∑' i : p ⁻¹' {q}, e i.val) ∧
      (∀ q, ¬ 3 ≤ q.1/2 + (ordinaryJetOrder (selectedPlaneDirections ∘ q.2.1) + m) →
        v q = VectorMeasure.dirac 0 (v q univ)) := by
  intro p d row hRow
  have hp (i) : 0 < (p i).1 := by
    rcases i with ⟨i,b⟩ | i
    · exact hpos i
    · exact hc i
  have hOrder (i) : ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i) := by
    rcases i with ⟨i,b⟩ | i
    · exact finiteWindowTrimBranchWord_order (trim i) (hd i) (β i) (χ i) b
    · rfl
  have hMass : nativeJetFamilyMass (fun i => (p i).1) T κ a s r d row < ⊤ :=
    (ENNReal.tsum_le_tsum hRow).trans_lt he
  obtain ⟨v,hv,_⟩ := finiteWindowPreparedFibreMass_of_gradedRows
    T κ a s r hκ ha hs p hp d row hOrder hMass
  refine ⟨v,hv,?_,fun q hq => ?_⟩
  · intro q
    by_cases hq : 0 < q.1
    · exact finiteWindowPreparedFibre_mass_le_of_rowEnvelope T κ a s r hκ ha hs p d row
        hOrder v e he hRow hv q hq
    · haveI : IsEmpty (p ⁻¹' ({q} : Set (SectorWord m))) :=
        ⟨fun i => hq ((show p i.val = q from i.property) ▸ hp i.val)⟩
      have hZero : v q = 0 := by
        ext E hE
        rw [← (hv q E hE).tsum_eq, tsum_empty, VectorMeasure.zero_apply]
      simp [hZero, nativeJetMass]
  · apply finiteWindowPreparedFibre_eq_atom_of_atomicRows _ _ ?_ (hv q)
    rintro ⟨i,hi⟩
    change p i = q at hi
    subst q
    rcases i with ⟨i,b⟩ | i
    · exact (hq (finiteWindowReceivingBranch_label_irrelevant (trim i) (hd i) b (β i))).elim
    · exact ⟨amp i,rfl⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
