-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceColorPartition
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import Mathlib.Tactic

/-! # Child masses of the physical color fibers -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators

/-- The complete-degree child mass before color restriction. A marked
child uses all positions relative to its source and the moment reserve.
An ordinary child uses only configurations pinned at its chosen pivot. -/
@[expose] noncomputable def sourceRGChildMassTerm {n : ℕ} (marked : Prop)
    (pivot : Fin n) (κ s b : ℝ) (U : SourceRGRawKernel)
    (z : Fin n → JetLeg × (ℤ × ℤ)) : ℝ :=
  let x := fun t => (z t).2
  let α := fun t => (z t).1
  let A := (s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder α * U n α x‖
  if marked then
    jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 x) * A
  else if x pivot = 0 then
    A * jetPositionWeight κ s x
  else 0

private theorem castWord_eq {A B : Type*} {m n : ℕ} (h : m = n) (z : Fin n → A)
    (F : (l : ℕ) → (Fin l → A) → B) :
    F m (fun t => z (Fin.cast h t)) = F n z := by
  subst n
  rfl

private theorem rawTranslation_cast {m n : ℕ} (h : m = n) (U : SourceRGRawKernel)
    (hU : ∀ α x t, ‖U n α (fun f => x f + t)‖ = ‖U n α x‖) :
    ∀ α x t, ‖U m α (fun f => x f + t)‖ = ‖U m α x‖ := by
  subst n
  exact hU

set_option backward.isDefEq.respectTransparency false in
/-- In the original complete degrees, the real marked and ordinary masses
of every canonical color fiber supply the exact centered input bounds.
Summing those products pays at most the product of unrestricted child
masses for the same retained selection (eq. (5.13) [`eq:infrared-endpoint-norm`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGCenteredColorInputs_of_completeDegreeMass {r : ℕ}
    (d e : Fin (r + 1) → ℕ) (S : JetKernelOneStepSelections (fun i => d i + 2) e)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d i + 2))
    (κ s b : ℝ) (U : Fin (r + 1) → SourceRGRawKernel)
    (hU : ∀ i, i ≠ root → ∀ α x t,
      ‖U i (d i + 2) α (fun f => x f + t)‖ = ‖U i (d i + 2) α x‖) :
    let F i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (U i)
    (∀ i, Summable (F i)) →
    let N (c : JetKernelOneStepColorFiber d e S) (i : Fin (r + 1)) :=
      ∑' z, if jetKernelOneStepWordColorMask (c.val i) (fun t => (z t).1)
        then F i z else 0
    (∀ c, CoefficientRgCenteredColorInputs (jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c) root
      (fun i => Fin.cast ((jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c).length i).symm (pivot i))
      κ s b U (N c)) ∧
    (∑ c, ∏ i, N c i) ≤ ∏ i, ∑' z, F i z := by
  classical
  intro F hF N
  have hpos (i : Fin (r + 1)) (z : Fin (d i + 2) → JetLeg × (ℤ × ℤ)) : 0 ≤ F i z := by
    unfold F sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  have hmask i c := (sourceRGWordColorMass_partition
    (fun (z : Fin (d i + 2) → JetLeg × (ℤ × ℤ)) t => (z t).1)
    (F i) (hpos i) (hF i)).1 c
  constructor
  · intro c
    let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d e S c
    have hslot (i : Fin (r + 1)) (z : Fin (d i + 2) → JetLeg × (ℤ × ℤ)) :
        sourceRGRawMaskedInput a.family a.mask U i
            (fun t => (z (Fin.cast (a.length i) t)).1)
            (fun t => (z (Fin.cast (a.length i) t)).2) =
          if jetKernelOneStepWordColorMask (c.val i) (fun t => (z t).1) then
            U i (d i + 2) (fun t => (z t).1) (fun t => (z t).2)
          else 0 := by
      have hm := a.mask_original i (fun t => (z t).1)
      change a.mask i _ ↔ jetKernelOneStepWordColorMask (c.val i) _ at hm
      unfold sourceRGRawMaskedInput
      split
      · rename_i h
        erw [ite_eq_left (hm.mp h)]
        exact castWord_eq (a.length i) z
          (fun n w => U i n (fun t => (w t).1) (fun t => (w t).2))
      · rename_i h
        erw [ite_eq_right (mt hm.mpr h)]
    have hword (i : Fin (r + 1)) (z : Fin (d i + 2) → JetLeg × (ℤ × ℤ)) :
        jetWordOrder (fun t => (z (Fin.cast (a.length i) t)).1) =
          jetWordOrder (fun t => (z t).1) := by
      exact castWord_eq (a.length i) z (fun _ w => jetWordOrder (fun t => (w t).1))
    have hweight (i : Fin (r + 1)) (z : Fin (d i + 2) → JetLeg × (ℤ × ℤ)) (k : ℝ) :
        jetPositionWeight k s (fun t => (z (Fin.cast (a.length i) t)).2) =
          jetPositionWeight k s (fun t => (z t).2) := by
      exact castWord_eq (a.length i) z (fun _ w => jetPositionWeight k s (fun t => (w t).2))
    refine ⟨?_, ?_, ?_⟩
    · intro i hi α x t
      exact rawTranslation_cast (a.length i) (U i) (hU i hi) α x t
    · intro i hi
      let Y := {z : Fin (d i + 2) → JetLeg × (ℤ × ℤ) // (z (pivot i)).2 = 0}
      let f (z : Y) := if jetKernelOneStepWordColorMask (c.val i) (fun t => (z.val t).1)
        then F i z.val else 0
      let Z := {z : Fin (a.family.words i).length → JetLeg × (ℤ × ℤ) //
        (z (Fin.cast (a.length i).symm (pivot i))).2 = 0}
      let E : Y ≃ Z :=
        { toFun := fun z => ⟨fun t => z.val (Fin.cast (a.length i) t), by
            change (z.val (Fin.cast (a.length i) (Fin.cast (a.length i).symm (pivot i)))).2 = 0
            exact (congrArg (fun j => (z.val j).2) (Fin.ext rfl :
              Fin.cast (a.length i) (Fin.cast (a.length i).symm (pivot i)) = pivot i)).trans z.property⟩
          invFun := fun z => ⟨fun t => z.val (Fin.cast (a.length i).symm t), z.property⟩
          left_inv := fun z => Subtype.ext (funext fun _ => congrArg z.val (Fin.ext rfl))
          right_inv := fun z => Subtype.ext (funext fun _ => congrArg z.val (Fin.ext rfl)) }
      let A (z : Z) :=
        (s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun t => (z.val t).1) *
          sourceRGRawMaskedInput a.family a.mask U i
            (fun t => (z.val t).1) (fun t => (z.val t).2)‖ *
          jetPositionWeight κ s (fun t => (z.val t).2)
      change Summable A ∧ (∑' z, A z) ≤ N c i
      have hA (z : Y) : A (E z) = f z := by
        dsimp only [A, E, f]
        erw [hslot, hword, hweight]
        simp only [F, sourceRGChildMassTerm, hi, ite_false, z.property, ite_true]
        split_ifs <;> simp
      have hf : Summable f := (hmask i (c.val i)).comp_injective Subtype.val_injective
      refine ⟨E.summable_iff.mp (hf.congr fun z => (hA z).symm), ?_⟩
      rw [← E.tsum_eq A, tsum_congr hA]
      exact hf.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
        (fun z _ => by
          change 0 ≤ if jetKernelOneStepWordColorMask (c.val i) (fun t => (z t).1)
            then F i z else 0
          split_ifs <;> simp [hpos]) (fun _ => le_rfl) (hmask i (c.val i))
    · let E : (Fin (d root + 2) → JetLeg × (ℤ × ℤ)) ≃
          (Fin (a.family.words root).length → JetLeg × (ℤ × ℤ)) :=
        { toFun := fun z t => z (Fin.cast (a.length root) t)
          invFun := fun z t => z (Fin.cast (a.length root).symm t)
          left_inv := fun z => funext fun _ => congrArg z (Fin.ext rfl)
          right_inv := fun z => funext fun _ => congrArg z (Fin.ext rfl) }
      let A (z : Fin (a.family.words root).length → JetLeg × (ℤ × ℤ)) :=
        jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s (Fin.cons 0 (fun t => (z t).2)) *
          ((s ^ 2)⁻¹ * ‖(s : ℂ) ^ jetWordOrder (fun t => (z t).1) *
            sourceRGRawMaskedInput a.family a.mask U root (fun t => (z t).1) (fun t => (z t).2)‖)
      change Summable A ∧ (∑' z, A z) ≤ N c root
      have hA (z : Fin (d root + 2) → JetLeg × (ℤ × ℤ)) :
          A (E z) = if jetKernelOneStepWordColorMask (c.val root) (fun t => (z t).1)
            then F root z else 0 := by
        dsimp only [A, E]
        erw [hslot, hword]
        have hw : jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
            (Fin.cons (0 : ℤ × ℤ) (fun t => (z (Fin.cast (a.length root) t)).2)) =
            jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
              (Fin.cons (0 : ℤ × ℤ) (fun t => (z t).2)) := by
          exact castWord_eq (a.length root) z (fun _ w =>
            jetPositionWeight (κ + b * Real.sqrt (Real.sqrt 2)) s
              (Fin.cons 0 (fun t => (w t).2)))
        erw [hw]
        simp only [F, sourceRGChildMassTerm]
        split_ifs <;> simp
      refine ⟨E.summable_iff.mp ((hmask root (c.val root)).congr fun z => (hA z).symm), ?_⟩
      rw [← E.tsum_eq A, tsum_congr hA]
  · let G (c : (i : Fin (r + 1)) → Fin (d i + 2) → Bool) :=
      ∏ i, ∑' z, if jetKernelOneStepWordColorMask (c i) (fun t => (z t).1) then F i z else 0
    calc
      _ ≤ ∑ c, G c := by
        exact Finset.sum_le_sum_of_injOn Subtype.val
          (fun _ _ _ _ h => Subtype.ext h) (by simp)
          (fun _ _ => le_rfl) (fun c _ _ => Finset.prod_nonneg fun i _ =>
            tsum_nonneg fun z => by split_ifs <;> simp [hpos])
      _ = _ := sourceRGWordColorMass_product_partition (fun i => d i + 2)
        (fun i => Fin (d i + 2) → JetLeg × (ℤ × ℤ)) (fun _ z t => (z t).1) F hpos hF

end TiltedIsing.Impl.RG
