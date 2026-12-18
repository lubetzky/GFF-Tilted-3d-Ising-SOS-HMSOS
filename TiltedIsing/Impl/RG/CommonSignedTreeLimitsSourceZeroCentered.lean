-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ContractObservations

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedCover
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredSourceTrace
import Mathlib.Tactic

/-! # The finite positive-source baseline -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped BigOperators

private theorem exists_subword_ne_nil {r : ℕ} {e : SourceWord} (he : e ≠ [])
    (owner : Fin e.length → Fin r) : ∃ i, subword e owner i ≠ [] := by
  by_contra! h
  have hlen := item5_sum_subword_length e owner
  simp only [h, List.length_nil, Finset.sum_const_zero] at hlen
  exact he (List.length_eq_zero_iff.mp hlen.symm)

private theorem centeredContraction_eq_zero_of_positive {r q n : ℕ}
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (A.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : SourceWord)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (S : SourceWord → Finset Item5InputComponent)
    (U : SourceWord → Fin (r + 1) → Item5InputComponent → Item5InputComponent.Value)
    (he : e ≠ [])
    (hS : ∀ f, f ≠ [] → S f = {.regular})
    (hU : ∀ f, f ≠ [] → ∀ i, U f i .regular = ⟨0, none⟩)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    item5CenteredContraction A mask Z e g S U l x = 0 := by
  classical
  unfold item5CenteredContraction
  suffices h : ∀ owner : Fin e.length → Fin (r + 1),
      ∀ h : ChannelIx A, ∀ z ∈ Z,
      ∀ c ∈ Finset.univ.pi (fun i => S (subword e owner i)),
      item5CenteredRow A h mask g
        (fun i => U (subword e owner i) i (c i (Finset.mem_univ i)))
        (jetKernelOneStepOccurrences z l x) = 0 by
    suffices hz : (∑ owner : Fin e.length → Fin (r + 1),
        (∏ i, ((subword e owner i).length.factorial : ℂ)) *
        ∑ channel : ChannelIx A, ∑ z ∈ Z,
          ∑ c ∈ Finset.univ.pi (fun i => S (subword e owner i)),
            item5CenteredRow A channel mask g (fun i => U (subword e owner i) i
              (c i (Finset.mem_univ i))) (jetKernelOneStepOccurrences z l x)) = 0 by
      rw [hz, mul_zero]
    apply Finset.sum_eq_zero
    intro owner _
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun channel _ => ?_)
    exact Finset.sum_eq_zero fun z hz => Finset.sum_eq_zero (h owner channel z hz)
  intro owner h z hz c hc
  obtain ⟨i, hi⟩ := exists_subword_ne_nil he owner
  have hci := Finset.mem_pi.mp hc i (Finset.mem_univ i)
  rw [hS _ hi, Finset.mem_singleton] at hci
  simp only [item5CenteredRow]
  rw [Finset.prod_eq_zero (Finset.mem_univ i)]
  · exact zero_mul _
  · simp [hci, hU _ hi i, item5CenteredChild]

private theorem sourceLocal_zero (e : CoefficientRgEdge) : sourceLocal e 0 = 0 := by
  funext n a x
  simp [sourceLocal, liftBilinear, sourceBilinearAlternating, sourceRGRawSector,
    jetKernelOneStepAlternating]

namespace Item5CenteredState

variable {D : KernelChart} {j : ℕ}

private theorem prepared_eq_zero_of_positive (V : Item5CenteredState D) (H : Hist j)
    (e : PosWord) (hV : ∀ f, V.source f = 0) :
    V.prepared H 0 (e.1 :: e.2) = 0 := by
  funext n a x
  simp [prepared, KernelChart.sourceInput, hV, sourceLocal_zero,
    sourceRGRawAdd, sourceRGRawNormalize]
  split <;> rfl

private theorem contraction_eq_zero_of_positive (V : Item5CenteredState D) (H : Hist j)
    (g : JetKernelOneStepPairingData D.p) (hV : ∀ f, V.source f = 0)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (A.words i).length → JetLeg) → Prop)
    (Z : Finset (Fin (q + q) → JetLeg × Pt)) (e : PosWord)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    item5CenteredContraction A mask Z (e.1 :: e.2) g.value (selection D j)
      (fun f _ => V.component H 0 f) l x = 0 := by
  refine centeredContraction_eq_zero_of_positive _ _ _ _ _ _ _ (List.cons_ne_nil _ _) ?_ ?_ l x
  · intro f hf
    simp [selection, hf]
  · intro f hf i
    cases f with
    | nil => exact (hf rfl).elim
    | cons a as =>
      simp [component, V.prepared_eq_zero_of_positive H (a, as) hV]

private theorem unalternated_eq_zero_of_positive (V : Item5CenteredState D) (H : Hist j)
    (F : LatticeWindow) (g : JetKernelOneStepPairingData D.p)
    (hV : ∀ f, V.source f = 0) (e : PosWord) :
    V.unalternated H 0 F g (e.1 :: e.2) = 0 := by
  funext n l x
  simp only [unalternated, Pi.zero_apply]
  rw [Finset.sum_eq_zero (fun d _ =>
      V.contraction_eq_zero_of_positive H g hV d.val.datum.family d.val.datum.mask _ e _ _),
    Finset.sum_eq_zero (fun d _ =>
      V.contraction_eq_zero_of_positive H g hV d.2.val.family d.2.val.mask _ e _ _), zero_add]

/-- If the positive inputs and local table vanish, every positive field
coefficient and the connected scalar vanish on the actual common window. -/
theorem next_source_and_scalar_eq_zero (V : Item5CenteredState D) (H : Hist j)
    (F : Item5JointWindow) (g : JetKernelOneStepPairingData D.p)
    (hV : ∀ f, V.source f = 0) (e : PosWord) :
    (V.next H 0 F g).source e = 0 ∧ V.scalar H 0 (F.lattice j) g e = 0 := by
  have hField : V.field H 0 (F.lattice j) g (e.1 :: e.2) = 0 := by
    funext n a x
    simp [field, V.prepared_eq_zero_of_positive H e hV,
      V.unalternated_eq_zero_of_positive H (F.lattice j) g hV e,
      jetKernelOneStepAlternating]
  constructor
  · simp only [next, hField]
    split
    · exact map_zero (D.item5FiniteSourceTrimAdd (j + 1) (F.sourceTrim j) e.1)
    · rfl
  · simp [scalar, V.contraction_eq_zero_of_positive H g hV]

end Item5CenteredState

/-- Every positive coefficient of the finite prefix vanishes for zero
positive endpoints and local tables, for arbitrary ordinary inputs. -/
theorem Item5PrimitivePrefix.centeredPrefix_source_eq_zero_of_source_eq_zero {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hInit : B.initial = 0) (hLocal : B.source = 0)
    (F : Item5JointWindow) (j : ℕ) (e : PosWord) :
    (B.centeredPrefix F j).source e = 0 := by
  induction j generalizing e with
  | zero => simp [Item5PrimitivePrefix.centeredPrefix, hInit]
  | succ j ih =>
    simp only [Item5PrimitivePrefix.centeredPrefix, hLocal, Pi.zero_apply]
    exact ((B.centeredPrefix F j).next_source_and_scalar_eq_zero _ F _ ih e).1

/-- The finite scalar, remainder and bilinear vanish on a zero-source
baseline at every common cutoff. -/
theorem Item5PrimitivePrefix.finite_eq_zero_of_source_eq_zero {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hInit : B.initial = 0) (hLocal : B.source = 0)
    (F : Item5JointWindow) (P : Finset (Fin 2 → Pt)) (j : ℕ) :
    (∀ e, Item5Observation.finite B F P j (.scalar e) = 0) ∧
    (∀ e n a x, Item5Observation.finite B F P j (.remainder e n a x) = 0) ∧
    (∀ e v w, Item5Observation.finite B F P j (.bilinear e v w) = 0) := by
  have h := B.centeredPrefix_source_eq_zero_of_source_eq_zero hInit hLocal F j
  constructor
  · intro e
    simpa only [Item5Observation.finite, centeredScalar, hLocal, Pi.zero_apply] using
      ((B.centeredPrefix F j).next_source_and_scalar_eq_zero _ F _ h e).2
  constructor
  · intro e n a x
    simp [Item5Observation.finite, B.centeredPrefix_source_eq_zero_of_source_eq_zero hInit hLocal]
  · intro e v w
    simp [Item5Observation.finite, centeredBilinearIncrement, hLocal,
      (B.centeredPrefix F j).unalternated_eq_zero_of_positive
        (fun i : Fin (j + 1) => B.history i.val) (F.lattice j) (B.paired j) h (e, []),
      jetKernelOneStepAlternating]

end TiltedIsing.Impl.RG.Packet3
