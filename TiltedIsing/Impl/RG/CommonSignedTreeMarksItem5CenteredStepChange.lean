-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredObservations
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFibreIdentity

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FiniteCarry
import Mathlib.Tactic

/-! # Reassembly of the centered shell marks

The finite field difference is the identity carry and the signed contraction
on the same centers. The fixed source projection acts on this sum only after
the exterior average. See and Lemma 5.32 [`lem:marked-source-comparison`].
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

/-- Finite marked contraction with an independent prepared input on each side.
Each selected color and placement is shared, including for empty allocations. -/
noncomputable def unalternatedChange (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : SourceWord) : Raw :=
  fun n l x =>
    let color {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (he : d.external = n) :=
      item5CenteredContractionChange d.family d.mask
        (F.internalAt (fun i : Fin d.external => x (Fin.cast he i)) d.pairs)
        e g.value g'.value (selection D j)
        (fun f _ => V.component H Γ f) (fun f _ => W.component H' Γ' f)
        (fun i => l (Fin.cast he i)) (fun i => x (Fin.cast he i))
    (∑ d ∈ F.self n, color d.val.datum d.property) +
      ∑ d ∈ F.branch n, color d.2.val d.2.property

/-- Sum the canonical Wick changes over the same unary and branching rows. -/
theorem unalternatedChange_eq_sub (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : SourceWord) :
    V.unalternatedChange W H H' Γ Γ' F g g' e =
      sourceRGRawSub (W.unalternated H' Γ' F g' e) (V.unalternated H Γ F g e) := by
  funext n a x
  unfold unalternatedChange unalternated sourceRGRawSub
  dsimp only
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro d _
    exact item5_centeredContractionChange_eq_sub _ _ _ _ _ _ _ _ _ _ _
  · apply Finset.sum_congr rfl
    intro d _
    exact item5_centeredContractionChange_eq_sub _ _ _ _ _ _ _ _ _ _ _

/-- The identity carry is a separate summand. The exterior average acts
once on the signed Wick changes and preserves their signs. -/
theorem field_sub_eq_centeredChange (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : SourceWord) :
    sourceRGRawSub (W.field H' Γ' F g' e) (V.field H Γ F g e) =
      fun n a x => W.prepared H' Γ' e n a x - V.prepared H Γ e n a x +
        jetKernelOneStepAlternating (V.unalternatedChange W H H' Γ Γ' F g g' e n) a x := by
  funext n a x
  rw [V.unalternatedChange_eq_sub W H H' Γ Γ' F g g' e]
  simp only [field, sourceRGRawSub, jetKernelOneStepAlternating, mul_sub, Finset.sum_sub_distrib]
  abel

/-- The complete centered vacuum labels have the same signed Wick change
as the field rows, with empty external words. -/
theorem scalar_sub_eq_centeredChange (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : LatticeWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : PosWord) :
    W.scalar H' Γ' F g' e - V.scalar H Γ F g e =
      ∑ d ∈ F.vacuum,
        item5CenteredContractionChange d.2.family d.2.mask (F.internal (vacuumPairs d.2))
          (e.1 :: e.2) g.value g'.value (selection D j)
          (fun f _ => V.component H Γ f) (fun f _ => W.component H' Γ' f)
          (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0) := by
  simp only [scalar, item5_centeredContractionChange_eq_sub, Finset.sum_sub_distrib]

/-- The fixed finite source trim is applied to the signed marked field
difference for a singleton. Longer positive words propagate it directly. -/
theorem next_source_sub_eq_centeredChange (V W : Item5CenteredState D) (H H' : Hist j)
    (Γ Γ' : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (F : Item5JointWindow)
    (g g' : JetKernelOneStepPairingData D.p) (e : PosWord) :
    let e' := e.1 :: e.2
    let changeField : Raw := fun n a x =>
      W.prepared H' Γ' e' n a x - V.prepared H Γ e' n a x +
        jetKernelOneStepAlternating (V.unalternatedChange W H H' Γ Γ' (F.lattice j) g g' e' n) a x
    sourceRGRawSub ((W.next H' Γ' F g').source e) ((V.next H Γ F g).source e) =
      if e.2 = [] then D.item5FiniteSourceTrim (j + 1) (F.sourceTrim j) e.1 changeField
      else changeField := by
  intro e' changeField
  have hm : sourceRGRawSub (W.field H' Γ' (F.lattice j) g' e') (V.field H Γ (F.lattice j) g e') =
      changeField := V.field_sub_eq_centeredChange W H H' Γ Γ' (F.lattice j) g g' e'
  by_cases he : e.2 = []
  · have hword : e' = [e.1] := congrArg (List.cons e.1) he
    rw [hword] at hm
    simp only [next, he, ite_true, ← D.item5_finiteSourceTrim_sub, hm]
  · simp only [next, he, ite_false]
    exact hm

end Item5CenteredState

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- At every positive shell the inherited singleton remainder contributes
zero to the uncontracted zero-jet bilinear probe. -/
theorem centeredPrepared_succ_bilinear (B : Item5PrimitivePrefix D) (F : Item5JointWindow)
    (j : ℕ) (e : CoefficientRgEdge) (a : Fin 2 → Fin 4) (x : Fin 2 → Pt) :
    (B.centeredPrefix F (j + 1)).prepared (j := j + 1) (fun i => B.history i.val)
        (B.source (j + 1)) [e] 2 (fun i => (a i, JetMultiIndex.zero)) x =
      sourceLocal e (B.source (j + 1) e) 2 (fun i => (a i, JetMultiIndex.zero)) x := by
  have hR : (B.centeredPrefix F (j + 1)).source (e, []) 2 (fun i => (a i, JetMultiIndex.zero)) x = 0 := by
    simp only [centeredPrefix, Item5CenteredState.next, ite_true]
    exact D.item5FiniteSourceTrim_zero_bilinear _ _ _ _ _ _
  have hpos : j + 1 ≠ 0 := Nat.succ_ne_zero j
  simp only [Item5CenteredState.prepared, KernelChart.sourceInput, sourceRGRawAdd,
    sourceRGRawNormalize, and_true, hR, mul_zero, zero_add]
  rw [ite_eq_left hpos]

/-- The finite centered carry subtraction removes the actual endpoint read
at zero and the prescribed local injection at each positive shell, on the
same relative probe used in the contracted observation. -/
theorem centeredPrepared_read_eq_carry (B : Item5PrimitivePrefix D)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) (hz : (B.history 0).2 = 0)
    (e : CoefficientRgEdge) (v w : Fin 2) :
    (∑ x ∈ P, bilinear e
      ((B.centeredPrefix F j).prepared (j := j) (fun i => B.history i.val) (B.source j) [e])
      ![jetBlackLabel v, jetWhiteLabel w] (fun _ => JetMultiIndex.zero) x) =
      B.jointFiniteSourceCarry P j e v w := by
  classical
  cases j with
  | zero =>
    have h : KernelChart.z (fun i : Fin 1 => B.history i.val) = 0 := hz
    simp only [centeredPrefix, Item5CenteredState.prepared, KernelChart.sourceInput, h, sourceRGRawAdd,
      sourceRGRawNormalize, add_zero, inv_one, one_pow, one_mul, ne_eq, not_true_eq_false,
      false_and, ite_false, jointFiniteSourceCarry, ite_true, bilinear]
  | succ j =>
    simp only [bilinear, centeredPrepared_succ_bilinear, item5_sourceLocal_coefficient,
      Finset.sum_ite_eq', jointFiniteSourceCarry, Nat.succ_ne_zero, ite_false]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
