-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5FieldColorExhaustion
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ScalarExhaustion

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RegularFieldColorLimit
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ScalarExhaustion

/-! # Moving complete colors in the production field and scalar -/

public section

open Classical Filter Topology
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- Identify a retained color once its unalternated complete rows converge.
The common center window in the hypothesis is recomputed at each exterior
permutation. The production normalization holds also at arity one. -/
theorem Item5FieldColor.tendsto_finiteCoefficient_of_centeredLimits
    {D : KernelChart} {j n : ℕ} (d : Item5FieldColor n)
    (VF : Item5Cutoff → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (e : SourceWord)
    (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let c := d.datum
    let lπ (π : Equiv.Perm (Fin n)) (i : Fin c.external) := l (π (Fin.cast d.external_eq i))
    let xπ (π : Equiv.Perm (Fin n)) (i : Fin c.external) := x (π (Fin.cast d.external_eq i))
    (∀ π, Tendsto (fun F : Item5Cutoff =>
        item5CenteredContraction c.family c.mask ((F.1.lattice j).internalAt (xπ π) c.pairs)
          e g.value (Item5CenteredState.selection D j) (fun f _ => (VF F).component H Γ f)
          (lπ π) (xπ π)) Item5Cutoff.exhaustion
      (𝓝 (((d.siblings + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization c.family *
        allocate e (V.prepared H Γ) (fun K =>
          jetKernelOneStepContraction c.family g.value (sourceRGRawMaskedInput c.family c.mask K)
            (lπ π) (xπ π))))) →
    Tendsto (fun F : Item5Cutoff => d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e l x)
      Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g (V.prepared H Γ) e l x)) := by
  intro c lπ xπ hlim
  let U := V.prepared H Γ
  let A (π : Equiv.Perm (Fin n)) (K : Fin (d.siblings + 1) → Raw) :=
    jetKernelOneStepContraction c.family g.value (sourceRGRawMaskedInput c.family c.mask K)
      (lπ π) (xπ π)
  let w := ((d.siblings + 1).factorial : ℂ)⁻¹
  let N := jetKernelOneStepDatumNormalization c.family
  have htarget : d.productionCoefficient g U e l x =
      (n.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin n),
        (Equiv.Perm.sign π : ℂ) * (w * N * allocate e U (A π)) := by
    have halloc : d.productionCoefficient g U e l x = w *
        allocate e U (fun K => sourceRGRawColorContraction g (d.siblings + 1) c K n l x) := by
      cases d <;> simp only [productionCoefficient, siblings, c, datum, w, allocate_one,
        Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, add_assoc]
    rw [halloc]
    simp only [allocate, colorContraction_eq_external_sum g c _ d.external_eq, Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm (Fin n))))
      (t := (Finset.univ : Finset (Fin e.length → Fin (d.siblings + 1))))]
    apply Finset.sum_congr rfl
    intro owner _
    apply Finset.sum_congr rfl
    intro π _
    unfold A lπ xπ N
    ac_rfl
  rw [htarget]
  exact (tendsto_const_nhds (x := (n.factorial : ℂ)⁻¹)).mul
    (tendsto_finsetSum Finset.univ fun π _ =>
      (tendsto_const_nhds (x := (Equiv.Perm.sign π : ℂ))).mul (hlim π))

/-- Empty exterior degree makes the vacuum exterior average the identity.
This uses the same unalternated limit as a retained color, with the original
vacuum center window and the original sibling and allocation factors. -/
theorem Item5VacuumColor.tendsto_finiteCoefficient_of_centeredLimit
    {D : KernelChart} {j : ℕ} (d : Item5VacuumColor)
    (VF : Item5Cutoff → Item5CenteredState D) (V : Item5CenteredState D)
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    (g : JetKernelOneStepPairingData D.p) (e : PosWord) :
    let c := d.2
    let l (i : Fin _) : JetLeg := (Fin.cast c.vacuum i).elim0
    let x (i : Fin _) : Pt := (Fin.cast c.vacuum i).elim0
    Tendsto (fun F : Item5Cutoff => d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e)
      Item5Cutoff.exhaustion
      (𝓝 (((d.1 + 1).factorial : ℂ)⁻¹ * jetKernelOneStepDatumNormalization c.family *
        allocate (e.1 :: e.2) (V.prepared H Γ) (fun K =>
          jetKernelOneStepContraction c.family g.value (sourceRGRawMaskedInput c.family c.mask K)
            l x))) →
    Tendsto (fun F : Item5Cutoff => d.finiteCoefficient (VF F) H Γ (F.1.lattice j) g e)
      Item5Cutoff.exhaustion (𝓝 (d.productionCoefficient g (V.prepared H Γ) e)) := by
  intro c l x hlim
  have hrow (K : Fin (d.1 + 1) → Raw) :
      sourceRGVacuumContraction g (d.1 + 1) c K =
        jetKernelOneStepDatumNormalization c.family *
          jetKernelOneStepContraction c.family g.value
            (sourceRGRawMaskedInput c.family c.mask K) l x := by
    unfold sourceRGVacuumContraction jetKernelOneStepAlternatingContraction
    rw [alternating_vacuum c.vacuum]
    rfl
  let U := V.prepared H Γ
  let f : SourceWord := e.1 :: e.2
  let row (K : Fin (d.1 + 1) → Raw) :=
    jetKernelOneStepContraction c.family g.value (sourceRGRawMaskedInput c.family c.mask K) l x
  let w := ((d.1 + 1).factorial : ℂ)⁻¹
  let N := jetKernelOneStepDatumNormalization c.family
  have hprod : d.productionCoefficient g U e = w * N * allocate f U row := by
    change w * allocate f U (sourceRGVacuumContraction g (d.1 + 1) c) = _
    unfold allocate
    simp only [hrow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro owner _
    unfold N row
    ac_rfl
  rw [hprod]
  exact hlim

end TiltedIsing.Impl.RG.Packet3
