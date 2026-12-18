-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryProductionColorSum

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickExteriorContraction
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit
import Mathlib.Tactic

/-! # Restoring the signed ordinary production colors -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem balanced_permuted_iff {n : ℕ} (a : Fin n → JetLeg) (π : Equiv.Perm (Fin n)) :
    InfraredBalancedLabels (fun i => (a (π i)).1) ↔ InfraredBalancedLabels (fun i => (a i).1) := by
  unfold InfraredBalancedLabels
  simp only [Finset.card_filter]
  rw [Equiv.sum_comp π (fun i => if (a i).1.val % 2 = 0 then (1 : ℕ) else 0),
    Equiv.sum_comp π (fun i => if (a i).1.val % 2 = 1 then (1 : ℕ) else 0)]

/-- The original exterior probes, including their phases, restore a
canonical ordinary color at every retained degree and relative field
position. Both arity classes use the same identity. -/
theorem Item5FieldColor.productionCoefficient_nil_eq_sum_exterior {D : KernelChart}
    {n : ℕ} (d : Item5FieldColor (n + 2)) (g : JetKernelOneStepPairingData D.p)
    (K : JetKernel D.p) (U : SourceWord → Raw) (hU : U [] = K.value)
    (a : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    d.productionCoefficient g U [] a x =
      ∑ π : Equiv.Perm (Fin (n + 2)),
        let y := x ∘ π
        let l := a ∘ π
        let p := (Item5RemainderSlot.mk [] (n + 2) a x).exteriorProbe D π
        p.weight * d.unalternatedOrdinary g K.value l (fun i => y i - y 0) := by
  let c := d.datum
  let w := ((d.siblings + 1).factorial : ℂ)⁻¹
  have heven (i : Fin (d.siblings + 1)) : Even (c.family.words i).length := by
    rw [c.length]
    exact c.even i
  have hproduction :
      d.productionCoefficient g U [] a x =
        w * sourceRGRawColorContraction g (d.siblings + 1) c (fun _ => K.value) (n + 2) a x := by
    cases d with
    | inl u => simp only [Item5FieldColor.productionCoefficient, hU, c, Item5FieldColor.datum, w,
        Item5FieldColor.siblings, Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
    | inr u => simp [Item5FieldColor.productionCoefficient, allocate, subword, c,
        Item5FieldColor.datum, w, Item5FieldColor.siblings, hU, Nat.add_assoc]
  rw [hproduction]
  by_cases h : Even (n + 2) ∧ InfraredBalancedLabels (fun i => (a i).1)
  · rw [colorContraction_eq_external_sum g c _ d.external_eq]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    let l := a ∘ π
    let y := x ∘ π
    let l' (i : Fin c.external) := l (Fin.cast d.external_eq i)
    let y' (i : Fin c.external) := y (Fin.cast d.external_eq i) - y 0
    have hp : InfraredBalancedLabels (fun i => (l i).1) := (balanced_permuted_iff a π).mpr h.2
    have hb : 2 ≤ n + 2 ∧ Even (n + 2) ∧ InfraredBalancedLabels (fun i => (l i).1) :=
      ⟨by omega, h.1, hp⟩
    have hpositions : (fun i => y' i + y 0) = fun i => y (Fin.cast d.external_eq i) :=
      funext fun i => sub_add_cancel _ _
    have hmomentum : jetWordMomentum D.p l' = jetWordMomentum D.p l := by
      unfold jetWordMomentum
      exact Equiv.sum_comp (finCongr d.external_eq)
        (fun i => infraredSignedMomentum (l i).1 (D.p (infraredLabelFlavor (l i).1)))
    let A : (Fin c.external → JetLeg) → (Fin c.external → Pt) → ℂ :=
      jetKernelOneStepNormalizedContraction c.family g.value
      (jetKernelOneStepMaskedInput c.family c.mask (fun _ => K))
    have hphase : A l' (fun i => y (Fin.cast d.external_eq i)) =
        A l' y' * renormalizedLatticeCharacter (jetWordMomentum D.p l) (y 0) := by
      have ht := wickSineOrderedContraction_translate g c.family heven c.mask (fun _ => K) l' y' (y 0)
      exact (congrArg (A l') hpositions).symm.trans (ht.trans
        (congrArg (fun m => A l' y' * renormalizedLatticeCharacter m (y 0)) hmomentum))
    let p := (Item5RemainderSlot.mk [] (n + 2) a x).exteriorProbe D π
    let fac := ((n + 2).factorial : ℂ)⁻¹
    let sig := (Equiv.Perm.sign π : ℂ)
    let phase := renormalizedLatticeCharacter (jetWordMomentum D.p l) (y 0)
    have hw : p.weight = fac * sig * phase := ite_eq_left hb
    calc
      _ = w * (fac * (sig * A l' (fun i => y (Fin.cast d.external_eq i)))) := by
        simp only [A, jetKernelOneStepNormalizedContraction, mul_assoc]
        rfl
      _ = p.weight * (w * A l' y') := by
        rw [hw, hphase]
        dsimp only [phase]
        ac_rfl
      _ = _ := by
        change p.weight * (w * (_ * _)) = p.weight * (w * _ * _)
        rw [mul_assoc]
        rfl
  · have hz :
        sourceRGRawColorContraction g (d.siblings + 1) c (fun _ => K.value) (n + 2) a x = 0 := by
      change (JetKernel.oneStepColorContraction g (d.siblings + 1) c (fun _ => K)).value
        (n + 2) a x = 0
      apply JetKernel.support
      exact fun ha => h ⟨ha.2.1, ha.2.2⟩
    rw [hz, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro π _
    have hπ : ¬ (2 ≤ n + 2 ∧ Even (n + 2) ∧
        InfraredBalancedLabels (fun i => (a (π i)).1)) :=
      fun hπ => h ⟨hπ.2.1, (balanced_permuted_iff a π).mp hπ.2.2⟩
    simp only [Item5RemainderSlot.exteriorProbe, Function.comp_apply, ite_eq_right hπ, zero_mul]

end TiltedIsing.Impl.RG.Packet3
