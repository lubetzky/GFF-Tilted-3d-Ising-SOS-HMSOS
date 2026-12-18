-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsFiniteCarrier
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteShell

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteShell
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteAssembly
import Mathlib.Tactic

/-! # The empty allocated subword on the same finite shell -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

noncomputable def item5ColorDatum {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (hd : d.external = n)
    (U : SourceRGRawKernel) : FiniteDatum JetLeg (ℤ × ℤ) n :=
  cast (congrArg (FiniteDatum JetLeg (ℤ × ℤ)) hd) (FiniteDatum.ofColor d U ∅)

theorem item5ColorDatum_charge {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (hd : d.external = n)
    (i : Fin ((item5ColorDatum d hd U.value).siblings + 1))
    (a : Fin (((item5ColorDatum d hd U.value).family.words i).length) → JetLeg)
    (x : Fin (((item5ColorDatum d hd U.value).family.words i).length) → ℤ × ℤ)
    (h : (item5ColorDatum d hd U.value).input i a x ≠ 0) :
    ∑ j, jetKernelOneStepColorCharge (a j) = 0 := by
  classical
  subst n
  change (if d.mask i a then U.value _ a x else 0) ≠ 0 at h
  apply (jetKernelOneStep_balanced_iff_charge a).mp
  by_contra hb
  simp [U.support _ a (by tauto) x] at h

theorem item5ColorDatum_translate {p : Fin 2 → ℝ × ℝ} (U : JetKernel p) {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (hd : d.external = n)
    (i : Fin ((item5ColorDatum d hd U.value).siblings + 1))
    (a : Fin (((item5ColorDatum d hd U.value).family.words i).length) → JetLeg)
    (x : Fin (((item5ColorDatum d hd U.value).family.words i).length) → ℤ × ℤ)
    (t : ℤ × ℤ) :
    (item5ColorDatum d hd U.value).input i a (fun j => x j + t) =
      (item5ColorDatum d hd U.value).input i a x *
        renormalizedLatticeCharacter (jetWordMomentum p a) t := by
  classical
  subst n
  change (if d.mask i a then U.value _ a (fun j => x j + t) else 0) =
    (if d.mask i a then U.value _ a x else 0) *
      renormalizedLatticeCharacter (jetWordMomentum p a) t
  split
  · exact U.translate _ a x t
  · exact (zero_mul _).symm

private theorem item5_finiteColor_nil {s : ℕ} (d : JetKernelOneStepColorDatum (s + 1))
    (F : LatticeWindow) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Raw)
    (a : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    item5FiniteColor d F g (fun _ => U) [] a x =
      finiteStep g ({()} : Finset Unit) (fun _ => FiniteDatum.ofColor d U
        (F.internalAt x d.pairs)) a x := by
  rw [finiteStep_eq_cumulant]
  simp [item5FiniteColor, item5FiniteSourceContraction, subword, FiniteDatum.ofColor,
    FiniteDatum.weight]
  rfl

private theorem item5_finiteRows_eq_sum {n : ℕ} {I : Type*}
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (rows : Finset I)
    (d : I → FiniteDatum JetLeg Pt n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    finiteStep g rows d a x =
      ∑ i ∈ rows, finiteStep g ({()} : Finset Unit) (fun _ => d i) a x := by
  simp only [finiteStep_eq_cumulant, jetKernelOneStepAlternating, Finset.sum_singleton,
    Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem item5_finiteColor_nil_cast {s n : ℕ}
    (d : JetKernelOneStepColorDatum (s + 1)) (h : d.external = n)
    (F : LatticeWindow) (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) (U : Raw)
    (a : Fin n → JetLeg) (x : Fin n → Pt) :
    item5FiniteColor d F g (fun _ => U) [] (fun i => a (Fin.cast h i))
      (fun i => x (Fin.cast h i)) =
      finiteStep g ({()} : Finset Unit) (fun _ =>
        (item5ColorDatum d h U).withInternalAt F x) a x := by
  cases h
  exact item5_finiteColor_nil d F g U a x

/-- The canonical finite ordinary step, expressed through the same colour
windows as the positive-source step. The prepared input is a genuine
jet kernel, and the pairing is the supplied primitive table entry. -/
noncomputable def item5FiniteOrdinaryStep {p : Fin 2 → ℝ × ℝ}
    (F : LatticeWindow) (g : JetKernelOneStepPairingData p) (U : JetKernel p) : JetKernel p :=
  let self (n : ℕ) (hn : n ≠ 0) := retainedRowsKernel g (F.self n)
    (fun d => item5ColorDatum d.val.datum d.property U.value) F hn
    (fun d _ => item5ColorDatum_charge U d.val.datum d.property)
    (fun d _ => item5ColorDatum_translate U d.val.datum d.property)
  let branch (n : ℕ) (hn : n ≠ 0) := retainedRowsKernel g (F.branch n)
    (fun d => item5ColorDatum d.2.val d.2.property U.value) F hn
    (fun d _ => item5ColorDatum_charge U d.2.val d.2.property)
    (fun d _ => item5ColorDatum_translate U d.2.val d.2.property)
  let K (n : ℕ) := if hn : n = 0 then JetKernel.zero p else
    (U.add (self n hn)).add (branch n hn)
  { value := fun n => (K n).value n
    antisymmetric := fun n => (K n).antisymmetric n
    support := fun n => (K n).support n
    translate := fun n => (K n).translate n }

/-- A zero-source child uses precisely the empty-word finite field
recursion at the same window, including the separate carry. -/
theorem item5FiniteOrdinaryStep_value {p : Fin 2 → ℝ × ℝ}
    (F : LatticeWindow) (g : JetKernelOneStepPairingData p) (U : JetKernel p)
    {n : ℕ} (hn : n ≠ 0) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    (item5FiniteOrdinaryStep F g U).value n a x =
      item5FiniteOrderedField F g.value (fun _ => U.value) [] n a x := by
  simp only [item5FiniteOrdinaryStep, dite_eq_right hn, JetKernel.add,
    retainedRowsKernel_value, item5FiniteOrderedField]
  simp only [item5_finiteRows_eq_sum (rows := F.self n),
    item5_finiteRows_eq_sum (rows := F.branch n), item5_finiteColor_nil_cast]

end TiltedIsing.Impl.RG.Packet3
