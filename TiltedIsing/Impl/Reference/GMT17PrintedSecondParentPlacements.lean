-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondResolveParent
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondTopRepin
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopDatumReindex
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPointTests
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeTranslation
import Mathlib.Tactic

/-! # Parent relative placements and rooted Wick data -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The ordered field word of a child, with its own first retained leg at zero. -/
abbrev SecondChildShape := Σ d, RootedTopWord d

/-- At fixed parent insertion count and output degree, keep all the rooted
child words, one relative position for each child after the first, and
the ordered retained selection. -/
abbrev SecondParentRelativeDatum (s d : ℕ) :=
  Σ V : Fin (s + 1) → SecondChildShape,
    (Fin s → Position) × (Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (V i).1))

/-- Place the relative children with the first child's anchor held at zero.
The parent output is not pinned by this construction. -/
def secondParentRelativeLegs {s d : ℕ} (A : SecondParentRelativeDatum s d)
    (b : PlaneSlot (fun i => (A.1 i).1)) : Leg :=
  let x := (A.1 b.1).2.val b.2
  (x.1 + Fin.cases 0 A.2.1 b.1, x.2)

/-- Complete parent point words with the first selected external field at zero. -/
abbrev SecondRootedRestoredDatum (s d : ℕ) :=
  {A : PlaneTopRestoredDatum (s + 1) d // (A.2.1 (A.2.2 0)).1 = 0}

/-- Restore all parent legs and pin the first selected external field. -/
def secondParentRelativeRestore {s d : ℕ} (A : SecondParentRelativeDatum s d) :
    SecondRootedRestoredDatum s d :=
  ⟨⟨fun i => (A.1 i).1, parentRootedLegs (secondParentRelativeLegs A) A.2.2, A.2.2⟩, sub_self _⟩

/-- Recover the child words and their relative translations from a rooted parent. -/
def secondParentRelativeRecover {s d : ℕ} (A : SecondRootedRestoredDatum s d) :
    SecondParentRelativeDatum s d :=
  ⟨fun i => ⟨A.val.1 i, rootedParentInput (fun j => A.val.2.1 ⟨i, j⟩)⟩,
    fun j => (A.val.2.1 ⟨j.succ, 0⟩).1 - (A.val.2.1 ⟨0, 0⟩).1, A.val.2.2⟩

theorem secondParentRelativeRestore_left {s d : ℕ} (A : SecondParentRelativeDatum s d) :
    secondParentRelativeRecover (secondParentRelativeRestore A) = A := by
  let W : Fin (s + 1) → SecondChildShape := A.1
  let r := (secondParentRelativeLegs A (A.2.2 0)).1
  have hAnchor (i : Fin (s + 1)) :
      (secondParentRelativeLegs A ⟨i, 0⟩).1 = Fin.cases 0 A.2.1 i := by
    change ((W i).2.val 0).1 + _ = _
    rw [(W i).2.property, zero_add]
  have hShape (i : Fin (s + 1)) :
      rootedParentInput (fun j => parentRootedLegs (secondParentRelativeLegs A) A.2.2 ⟨i, j⟩) =
        (W i).2 := by
    apply Subtype.ext
    funext j
    apply Prod.ext
    · change ((W i).2.val j).1 + Fin.cases 0 A.2.1 i - r -
        ((secondParentRelativeLegs A ⟨i, 0⟩).1 - r) = ((W i).2.val j).1
      rw [hAnchor]
      abel
    · rfl
  let rebuild (v : ∀ i, RootedTopWord ((W i).1)) (t : Fin s → Position) :
      SecondParentRelativeDatum s d := ⟨fun i => ⟨(W i).1, v i⟩, t, A.2.2⟩
  change rebuild _ _ = rebuild (fun i => (W i).2) A.2.1
  apply congrArg₂ rebuild (funext hShape)
  funext j
  change (secondParentRelativeLegs A ⟨j.succ, 0⟩).1 - r -
    ((secondParentRelativeLegs A ⟨0, 0⟩).1 - r) = A.2.1 j
  rw [hAnchor, hAnchor, Fin.cases_succ, Fin.cases_zero]
  abel

theorem secondParentRelativeRestore_right {s d : ℕ} (A : SecondRootedRestoredDatum s d) :
    secondParentRelativeRestore (secondParentRelativeRecover A) = A := by
  let u := A.val.2.1
  let e := A.val.2.2
  let X (i : Fin (s + 1)) := (u ⟨i, 0⟩).1
  let B := secondParentRelativeRecover A
  have hPos (i : Fin (s + 1)) :
      (Fin.cases 0 (fun j : Fin s => X j.succ - X 0) : Fin (s + 1) → Position) i = X i - X 0 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl
  have hLeg (b : PlaneSlot A.val.1) :
      secondParentRelativeLegs B b = ((u b).1 - X 0, (u b).2) := by
    apply Prod.ext
    · change (u b).1 - X b.1 + (Fin.cases 0 (fun j : Fin s => X j.succ - X 0) :
        Fin (s + 1) → Position) b.1 = (u b).1 - X 0
      rw [hPos]
      abel
    · rfl
  apply Subtype.ext
  apply congrArg (Sigma.mk A.val.1)
  refine Prod.ext ?_ ?_
  swap
  · rfl
  funext b
  have hZero : (u (e 0)).1 = 0 := A.property
  change parentRootedLegs (secondParentRelativeLegs B) e b = u b
  unfold parentRootedLegs
  have hb := hLeg b
  have he := hLeg (e 0)
  calc
    _ = (((u b).1 - X 0) - ((u (e 0)).1 - X 0), (u b).2) :=
      congrArg₂ (fun B C : Leg => (B.1 - C.1, B.2)) hb he
    _ = _ := by
      rw [hZero]
      exact Prod.ext (by change _ - _ - (0 - _) = _; abel) rfl

/-- Recover the selected word and internal positions from the complete parent. -/
noncomputable def secondParentWickRestoreEquiv (s d : ℕ) :
    RootedTopWord d × PlaneWickDatum (s + 1) d ≃ SecondRootedRestoredDatum s d :=
  Equiv.ofBijective (fun i => ⟨planeTopRestoreDatum Subtype.val i,
    by exact (congrArg Prod.fst (planeDatumLeg_external i.2 i.1.val 0)).trans i.1.property⟩) (by
      constructor
      · intro A B h
        exact planeTopRestoreDatum_injective Subtype.val Subtype.val_injective (congrArg Subtype.val h)
      · intro A
        let q : PlaneTopContourDatum A.val.1 d := A.val.2
        let w : RootedTopWord d := ⟨planeTopContourOutput q, A.property⟩
        refine ⟨(w, planeTopContourWick q), Subtype.ext ?_⟩
        change (⟨A.val.1, planeDatumLeg (planeTopContourWick q) w.val, q.2⟩ :
          PlaneTopRestoredDatum (s + 1) d) = A.val
        rw [show w.val = planeTopContourOutput q from rfl, planeTopContourWick_restore])

/-- The signed parent expansion can use relative child placements or
rooted output/internal Wick placements with exactly the same multiplicity.
The chosen external embedding is retained by the reindexing. -/
noncomputable def secondParentRelativeEquiv (s d : ℕ) :
    SecondParentRelativeDatum s d ≃ RootedTopWord d × PlaneWickDatum (s + 1) d :=
  (⟨secondParentRelativeRestore, secondParentRelativeRecover,
      secondParentRelativeRestore_left, secondParentRelativeRestore_right⟩ :
    SecondParentRelativeDatum s d ≃ SecondRootedRestoredDatum s d).trans
      (secondParentWickRestoreEquiv s d).symm

/-- The reindexing moves all the parent fields by the same root pin
and preserves the selected embedding. -/
theorem secondParentRelativeEquiv_restore (s d : ℕ) (A : SecondParentRelativeDatum s d) :
    planeTopRestoreDatum Subtype.val (secondParentRelativeEquiv s d A) =
      ⟨fun i => (A.1 i).1, parentRootedLegs (secondParentRelativeLegs A) A.2.2, A.2.2⟩ := by
  exact congrArg Subtype.val ((secondParentWickRestoreEquiv s d).apply_symm_apply
    (secondParentRelativeRestore A))

/-- The fast parent symbol on relative placement coordinates, with
signed ordered tests and the field phases of the complete inputs. -/
noncomputable def secondParentRelativeSymbol (K : PlaneKernel) (z : ℝ)
    {s d : ℕ} (A : SecondParentRelativeDatum s d)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  ((s + 1).factorial : ℂ)⁻¹ *
    (∏ i, K (A.1 i).1 (fun b => secondParentRelativeLegs A ⟨i, b⟩) *
      ∏ b : Fin (2 * ((A.1 i).1 + 1)),
        fermiPhase (secondParentRelativeLegs A ⟨i, b⟩).2 (secondParentRelativeLegs A ⟨i, b⟩).1) *
      parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (secondParentRelativeLegs A b)) A.2.2 c k

/-- Relative-placement testing agrees with testing the rooted native
datum given by the signed repinning, before any sum over parent data. -/
theorem torusPairing_secondParentRelativeSymbol_eq (K : PlaneKernel) (hK : PlaneTranslationInvariant K)
    (z : ℝ) {s d : ℕ} (A : SecondParentRelativeDatum s d) (q : Probe 2 (2 * (d + 1))) :
    torusPairing q (secondParentRelativeSymbol K z A q.color) =
      torusPairing q (secondOrderedWickSymbol K z q.color ⟨s, secondParentRelativeEquiv s d A⟩) := by
  classical
  let u := secondParentRelativeLegs A
  let e := A.2.2
  let V := parentRootedLegs u e
  let D := planeTopContourWick (V, e)
  let w : RootedTopWord d := ⟨planeTopContourOutput (V, e), sub_self _⟩
  have hDatum : secondParentRelativeEquiv s d A = (w, D) := by
    apply planeTopRestoreDatum_injective Subtype.val Subtype.val_injective
    rw [secondParentRelativeEquiv_restore]
    change _ = (⟨_, planeDatumLeg D w.val, e⟩ : PlaneTopRestoredDatum (s + 1) d)
    rw [show w.val = planeTopContourOutput (V, e) from rfl, planeTopContourWick_restore]
  unfold torusPairing
  rw [hDatum]
  congr 1
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with p
  exact congrArg (fun v => v * ∏ i, (q.packet i).density (torusConservingMomenta q.color p i))
    (parentOrderedSymbol_eq_secondOrderedWickSymbol K hK z u e q.color p)

/-- A finite joint Wick mass lets the normalized point preparation be
summed over all relative parent placements and insertion counts. -/
theorem secondParentRelative_hasSum_of_jointMass (K : PlaneKernel) (hK : PlaneTranslationInvariant K)
    (z : ℝ) {d : ℕ} (q : Probe 2 (2 * (d + 1)))
    (h : (∑' s : ℕ, ∑' i, planeSecondWickMass K z s d i) < ⊤) :
    HasSum (fun i : Σ s, SecondParentRelativeDatum s d =>
      torusPairing q (secondParentRelativeSymbol K z i.2 q.color))
      (torusPairing q (topNativeOrderedDensity (secondPointFast K z 0) q.color)) := by
  let E := Equiv.sigmaCongrRight (fun s => secondParentRelativeEquiv s d)
  exact ((E.hasSum_iff.mpr (secondPointFast_test_hasSum_of_jointMass K z q h))).congr_fun
    fun i => torusPairing_secondParentRelativeSymbol_eq K hK z i.2 q

end TiltedIsing.Impl.Reference.GMT17Printed
