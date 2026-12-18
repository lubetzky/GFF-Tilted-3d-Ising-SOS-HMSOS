-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowReceivingFibreGrouping
import Mathlib.Tactic

/-! # Periodic receiving families across field degrees -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The signed setwise word table obtained from the full graded receiving
family. The total native mass counts each grouped word at its own degree. -/
theorem finiteWindowPreparedFibreMass_of_gradedRows
    {I : Type*} [Countable I] {m : ℕ} (T κ a s r : ℝ) [Fact (0 < r*T)]
    (hκ : 0 ≤ κ) (ha : 0 < a) (hs : 0 < s) (p : I → SectorWord m)
    (hpos : ∀ i, 0 < (p i).1)
    (d : ∀ i, Fin (p i).1 → List (Fin 2)) (row : ∀ i, VM (p i).1 m)
    (hd : ∀ i, ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) = ordinaryJetOrder (d i))
    (hMass : nativeJetFamilyMass (fun i => (p i).1) T κ a s r d row < ⊤) :
    ∃ v : ∀ q : SectorWord m, VM q.1 m,
      (∀ q E, MeasurableSet E → HasSum
        (fun i : p ⁻¹' {q} =>
          (cast (congrArg (fun y : SectorWord m => VM y.1 m)
            (show p i.val = q from i.property)) (row i.val)) E) (v q E)) ∧
      nativeJetFamilyMass (fun q : SectorWord m => q.1) T κ a s r
        (fun q => selectedPlaneDirections ∘ q.2.1) v ≤
        nativeJetFamilyMass (fun i => (p i).1) T κ a s r d row := by
  classical
  let f (i : I) := (p i).1
  let F (n : ℕ) := {i // f i = n}
  let Z (n : ℕ) := (Fin n → SelectedPlaneLeg) × (Fin m → Fin 3)
  let q (n : ℕ) (i : F n) : Z n := cast (congrArg Z i.property) (p i.val).2
  let V (n : ℕ) (i : F n) : VM n m := cast (congrArg (fun k => VM k m) i.property) (row i.val)
  let D (n : ℕ) (i : F n) : Fin n → List (Fin 2) :=
    cast (congrArg (fun k => Fin k → List (Fin 2)) i.property) (d i.val)
  have hTransport (n : ℕ) (i : F n) :
      ordinaryJetOrder (selectedPlaneDirections ∘ (q n i).1) = ordinaryJetOrder (D n i) ∧
      nativeJetMass T κ a s r (D n i) (V n i) =
        nativeJetMass T κ a s r (d i.val) (row i.val) := by
    rcases i with ⟨i,e⟩
    dsimp [f] at e
    subst n
    exact ⟨hd i,rfl⟩
  have hSector (n : ℕ) :
      ∃ v : Z n → VM n m,
        (∀ z E, MeasurableSet E →
          HasSum (fun i : {i // q n i = z} => V n i.val E) (v z E)) ∧
        nativeJetFamilyMass (fun _ : Z n => n) T κ a s r
          (fun z => selectedPlaneDirections ∘ z.1) v ≤
          ∑' i : F n, nativeJetMass T κ a s r (d i.val) (row i.val) := by
    by_cases hn : 0 < n
    · have hEq : nativeJetFamilyMass (fun _ : F n => n) T κ a s r (D n) (V n) =
          ∑' i : F n, nativeJetMass T κ a s r (d i.val) (row i.val) :=
        tsum_congr fun i => (hTransport n i).2
      have hfin : nativeJetFamilyMass (fun _ : F n => n) T κ a s r (D n) (V n) < ⊤ := by
        rw [hEq]
        exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          (fun i => nativeJetMass T κ a s r (d i) (row i))).trans_lt hMass
      obtain ⟨v,hv,hmass⟩ := finiteWindowReceivingFibreGrouping_of_mass hn T κ a s r hκ ha hs
        (q n) (D n) (V n) (fun i => (hTransport n i).1) hfin
      exact ⟨v,hv,hmass.trans_eq hEq⟩
    · haveI : IsEmpty (F n) := ⟨fun i => hn (i.property ▸ hpos i.val)⟩
      refine ⟨fun _ => 0, fun z E _ => ?_, ?_⟩
      · simpa only [VectorMeasure.zero_apply] using
          (hasSum_empty (f := fun i : {i // q n i = z} => V n i.val E))
      · simp [nativeJetFamilyMass, nativeJetMass]
  choose v hSigned hBound using hSector
  refine ⟨fun y => v y.1 y.2, ?_, ?_⟩
  · rintro ⟨n,z⟩ E hE
    have hSnd {x y : SectorWord m} (h : x = y) :
        cast (congrArg Z (congrArg Sigma.fst h)) x.2 = y.2 := by
      subst y
      rfl
    let e : {i : F n // q n i = z} ≃ (p ⁻¹' ({⟨n,z⟩} : Set (SectorWord m))) :=
      { toFun := fun i => ⟨i.val.val, by
        obtain ⟨⟨i,hi⟩,hz⟩ := i
        dsimp [f] at hi
        subst n
        exact congrArg (Sigma.mk (p i).1) hz⟩
        invFun := fun i => ⟨⟨i.val, congrArg Sigma.fst i.property⟩,
          hSnd (show p i.val = ⟨n,z⟩ from i.property)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    apply e.hasSum_iff.mp
    refine (hSigned n z E hE).congr_fun fun i => ?_
    obtain ⟨⟨i,hi⟩,hz⟩ := i
    dsimp [f] at hi
    subst n
    rfl
  · unfold nativeJetFamilyMass
    rw [ENNReal.tsum_sigma', ← ENNReal.tsum_fiberwise
      (fun i => nativeJetMass T κ a s r (d i) (row i)) f]
    exact ENNReal.tsum_le_tsum hBound

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
