-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.FirstFiberBudgetPressure
public import TiltedIsing.Impl.Transfer.PhysicalGraphEnergy
import Mathlib.Data.ZMod.Basic

/-! # Physical reference area bridge

The first-fiber pressure exponent uses the reference plaquette count on the tilted quotient.
For its actual SOS graph this is the frozen graph energy, §2.2 [`sec:enumeration`]; eq. (3.25) [`eq:interface-first-pressure`]. -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
open scoped Classical

private theorem physicalArea_residues_ker (n : ℕ+) :
    (tiltedTorusResidues n).ker = tiltedTorusPeriodSubgroup n := by
  apply le_antisymm
  · intro x hx
    have hx' : ((x.1 : ZMod (n : ℕ)), (x.2 : ZMod (n : ℕ))) = (0, 0) := by
      simpa [tiltedTorusResidues] using hx
    have hx₁ : (x.1 : ZMod (n : ℕ)) = 0 := congrArg Prod.fst hx'
    have hx₂ : (x.2 : ZMod (n : ℕ)) = 0 := congrArg Prod.snd hx'
    obtain ⟨a, ha⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x.1 (n : ℕ)).mp hx₁
    obtain ⟨b, hb⟩ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd x.2 (n : ℕ)).mp hx₂
    change x ∈ Set.range (tiltedTorusPeriodMap n)
    refine ⟨(a,b), ?_⟩
    change tiltedTorusPeriodMap n (a,b) = x
    apply Prod.ext
    · dsimp [tiltedTorusPeriodMap]
      simpa [mul_comm] using ha.symm
    · dsimp [tiltedTorusPeriodMap]
      simpa [mul_comm] using hb.symm
  · intro x hx
    rcases hx with ⟨p, rfl⟩
    simp [tiltedTorusPeriodMap, tiltedTorusResidues]

private theorem physicalArea_residues_surjective (n : ℕ+) :
    Function.Surjective (tiltedTorusResidues n) := by
  intro x
  rcases x with ⟨x,y⟩
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective x
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective y
  refine ⟨(a,b), ?_⟩
  ext <;> simp [tiltedTorusResidues, ha, hb]

private noncomputable def physicalArea_siteResidueHom (n Θ₁ Θ₂ : ℕ+) :
    TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂) →+
      ZMod (n : ℕ) × ZMod (n : ℕ) :=
  QuotientAddGroup.lift (tiltedTorusPeriodSubgroup n) (tiltedTorusResidues n)
    (by rw [physicalArea_residues_ker n])

private theorem physicalArea_siteResidueHom_mk (n Θ₁ Θ₂ : ℕ+) (x : Square) :
    physicalArea_siteResidueHom n Θ₁ Θ₂ (QuotientAddGroup.mk x) =
      tiltedTorusResidues n x := by
  change QuotientAddGroup.lift (tiltedTorusPeriodSubgroup n) (tiltedTorusResidues n)
      (by rw [physicalArea_residues_ker n]) (QuotientAddGroup.mk x) = _
  rw [QuotientAddGroup.lift_mk']

private theorem physicalArea_siteResidueHom_injective (n Θ₁ Θ₂ : ℕ+) :
    Function.Injective (physicalArea_siteResidueHom n Θ₁ Θ₂) := by
  intro a b hab
  obtain ⟨x,rfl⟩ := a.exists_rep
  obtain ⟨y,rfl⟩ := b.exists_rep
  have hxy : tiltedTorusResidues n x = tiltedTorusResidues n y := by
    simpa only [physicalArea_siteResidueHom_mk] using hab
  have hmem : x-y ∈ tiltedTorusPeriodSubgroup n := by
    have hk : x-y ∈ (tiltedTorusResidues n).ker := by
      change tiltedTorusResidues n (x-y) = 0
      rw [map_sub, hxy, sub_self]
    rw [← physicalArea_residues_ker n]
    exact hk
  exact QuotientAddGroup.eq_iff_sub_mem.mpr hmem

private theorem physicalArea_siteResidueHom_surjective (n Θ₁ Θ₂ : ℕ+) :
    Function.Surjective (physicalArea_siteResidueHom n Θ₁ Θ₂) := by
  intro y
  obtain ⟨x,hx⟩ := physicalArea_residues_surjective n y
  refine ⟨QuotientAddGroup.mk x, ?_⟩
  rw [physicalArea_siteResidueHom_mk]
  exact hx

private noncomputable def physicalArea_siteResidueEquiv (n Θ₁ Θ₂ : ℕ+) :
    TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ≃
      ZMod (n : ℕ) × ZMod (n : ℕ) :=
  Equiv.ofBijective (physicalArea_siteResidueHom n Θ₁ Θ₂)
    ⟨physicalArea_siteResidueHom_injective n Θ₁ Θ₂,
      physicalArea_siteResidueHom_surjective n Θ₁ Θ₂⟩

private theorem physicalArea_siteResidueEquiv_mk (n Θ₁ Θ₂ : ℕ+) (x : Square) :
    physicalArea_siteResidueEquiv n Θ₁ Θ₂ (QuotientAddGroup.mk x) =
      tiltedTorusResidues n x := by
  change physicalArea_siteResidueHom n Θ₁ Θ₂ (QuotientAddGroup.mk x) = _
  rw [physicalArea_siteResidueHom_mk]

private noncomputable def physicalArea_siteEquiv (n Θ₁ Θ₂ : ℕ+) :
    TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ≃ Fin n × Fin n :=
  (physicalArea_siteResidueEquiv n Θ₁ Θ₂).trans
    ((ZMod.finEquiv (n : ℕ)).toEquiv.symm.prodCongr
      ((ZMod.finEquiv (n : ℕ)).toEquiv.symm))

private theorem physicalArea_finEquiv_symm_intCast (m : ℕ) [NeZero m] (p : Fin m) :
    (ZMod.finEquiv m).symm (((p.val : ℤ) : ZMod m)) = p := by
  apply (ZMod.finEquiv m).injective
  calc
    (ZMod.finEquiv m) ((ZMod.finEquiv m).symm (((p.val : ℤ) : ZMod m))) =
        ((p.val : ℤ) : ZMod m) := by simp
    _ = (ZMod.finEquiv m) p := by
      rw [Int.cast_natCast]
      have hv : (ZMod.finEquiv m p).val = p.val := by
        cases m with
        | zero => exact Fin.elim0 p
        | succ k => rfl
      rw [← hv]
      exact ZMod.natCast_zmod_val _

private theorem physicalArea_siteEquiv_mk (n Θ₁ Θ₂ : ℕ+)
    (p : Fin n × Fin n) :
    physicalArea_siteEquiv n Θ₁ Θ₂
      (QuotientAddGroup.mk (torusSquareRepresentative n p)) = p := by
  rw [physicalArea_siteEquiv, Equiv.trans_apply,
    physicalArea_siteResidueEquiv_mk]
  apply Prod.ext
  · exact physicalArea_finEquiv_symm_intCast (n : ℕ) p.1
  · exact physicalArea_finEquiv_symm_intCast (n : ℕ) p.2

private def physicalAreaCell (n : ℕ+) :=
  {x : Square // x ∈
    Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) ×ˢ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ)}

private noncomputable def physicalArea_cellFinEquiv (n : ℕ+) :
    Fin n × Fin n ≃ physicalAreaCell n := by
  let f : Fin n × Fin n → physicalAreaCell n := fun p =>
    ⟨((p.1.val : ℕ), (p.2.val : ℕ)), by
      simp only [Finset.mem_product, Finset.mem_Ico, Finset.mem_coe]
      exact ⟨⟨Int.natCast_nonneg _, by exact_mod_cast p.1.isLt⟩,
        ⟨Int.natCast_nonneg _, by exact_mod_cast p.2.isLt⟩⟩⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    have h : ((p.1.val : ℤ), (p.2.val : ℤ)) =
        ((q.1.val : ℤ), (q.2.val : ℤ)) := congrArg Subtype.val hpq
    have hvals : (p.1.val, p.2.val) = (q.1.val, q.2.val) := by
      apply Prod.ext
      · have hfst : (p.1.val : ℤ) = (q.1.val : ℤ) := congrArg Prod.fst h
        exact Int.ofNat.inj hfst
      · have hsnd : (p.2.val : ℤ) = (q.2.val : ℤ) := congrArg Prod.snd h
        exact Int.ofNat.inj hsnd
    exact Prod.ext (Fin.ext (congrArg Prod.fst hvals))
      (Fin.ext (congrArg Prod.snd hvals))
  have hsurj : Function.Surjective f := by
    intro x
    refine ⟨⟨⟨x.1.1.toNat, ?_⟩, ⟨x.1.2.toNat, ?_⟩⟩, ?_⟩
    · have hx := (Finset.mem_Ico.mp (Finset.mem_product.mp x.2).1)
      have hcast : ((x.1.1.toNat : ℕ) : ℤ) = x.1.1 := Int.toNat_of_nonneg hx.1
      rw [← hcast] at hx
      exact_mod_cast hx.2
    · have hy := (Finset.mem_Ico.mp (Finset.mem_product.mp x.2).2)
      have hcast : ((x.1.2.toNat : ℕ) : ℤ) = x.1.2 := Int.toNat_of_nonneg hy.1
      rw [← hcast] at hy
      exact_mod_cast hy.2
    · apply Subtype.ext
      apply Prod.ext
      · exact Int.toNat_of_nonneg
          (Finset.mem_Ico.mp (Finset.mem_product.mp x.2).1).1
      · exact Int.toNat_of_nonneg
          (Finset.mem_Ico.mp (Finset.mem_product.mp x.2).2).1
  exact Equiv.ofBijective f ⟨hinj,hsurj⟩

private theorem physicalArea_cellFinEquiv_mk (n : ℕ+) (p : Fin n × Fin n) :
    physicalArea_cellFinEquiv n p =
      ⟨torusSquareRepresentative n p, by
        simp [physicalAreaCell, torusSquareRepresentative, Finset.mem_product,
          Finset.mem_Ico]⟩ := by
  apply Subtype.ext
  rfl

private noncomputable def physicalArea_siteCellEquiv (n Θ₁ Θ₂ : ℕ+) :
    TransverseQuotientSites (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ≃
      physicalAreaCell n :=
  (physicalArea_siteEquiv n Θ₁ Θ₂).trans (physicalArea_cellFinEquiv n)

private theorem physicalArea_siteCellEquiv_mk (n Θ₁ Θ₂ : ℕ+)
    (p : Fin n × Fin n) :
    physicalArea_siteCellEquiv n Θ₁ Θ₂
      (QuotientAddGroup.mk (torusSquareRepresentative n p)) =
        ⟨torusSquareRepresentative n p, by
          simp [physicalAreaCell, torusSquareRepresentative, Finset.mem_product,
            Finset.mem_Ico]⟩ := by
  rw [physicalArea_siteCellEquiv, Equiv.trans_apply,
    physicalArea_siteEquiv_mk]
  change physicalArea_cellFinEquiv n p = _
  exact physicalArea_cellFinEquiv_mk n p

/-- The quotient reference area of the actual first-fiber SOS graph equals its frozen graph
energy (§2.2 [`sec:enumeration`]; eq. (3.25) [`eq:interface-first-pressure`]). -/
theorem interfaceFirstFiberArea_eq_graphIsingEnergy
    {n Θ₁ Θ₂ : ℕ+} (M : ℕ) (S : SosCylinderHeight n Θ₁ Θ₂ M) :
    (sosInnerReferenceArea (tiltedTorusQuotientCarrier n Θ₁ Θ₂)
        (interfaceFirstFiberReferenceHeight M S) : ℤ) =
      TiltedIsing.isingEnergy n (occupiedCubeConfiguration S.1) := by
  classical
  let Q := tiltedTorusQuotientCarrier n Θ₁ Θ₂
  let h := interfaceFirstFiberReferenceHeight M S
  let E := physicalArea_siteCellEquiv n Θ₁ Θ₂
  letI : Finite (TransverseQuotientSites Q) := transverseQuotientSites_finite Q
  letI : Fintype (TransverseQuotientSites Q) := Fintype.ofFinite _
  letI : Fintype (QuotientEdgeOrbit Q) := inferInstance
  letI : Fintype (physicalAreaCell n) :=
    Fintype.ofEquiv (Fin n × Fin n) (physicalArea_cellFinEquiv n)
  have harea := quotientReferenceWindowAll_card Q h
  have hsites : Nat.card (TransverseQuotientSites Q) = (n : ℕ)^2 := by
    calc
      Nat.card (TransverseQuotientSites Q) = Fintype.card (Fin n × Fin n) := by
        calc
          Nat.card (TransverseQuotientSites Q) = Nat.card (Fin n × Fin n) :=
            Nat.card_congr (physicalArea_siteEquiv n Θ₁ Θ₂)
          _ = Fintype.card (Fin n × Fin n) := Nat.card_eq_fintype_card
      _ = (n : ℕ)^2 := by simp [pow_two]
  have hgrad :
      (∑ e : QuotientEdgeOrbit Q,
        Int.natAbs (h.1 (quotientEdgeLift Q e).2 - h.1 (quotientEdgeLift Q e).1)) =
        ∑ pj : physicalAreaCell n × Fin 2,
          Int.natAbs (h.1 (pj.1.1 + quotientDirectionVector pj.2) - h.1 pj.1.1) := by
    let e := E.prodCongr (Equiv.refl (Fin 2))
    exact Fintype.sum_equiv e
      (fun v : QuotientEdgeOrbit Q =>
        Int.natAbs (h.1 (quotientEdgeLift Q v).2 - h.1 (quotientEdgeLift Q v).1))
      (fun pj : physicalAreaCell n × Fin 2 =>
        Int.natAbs (h.1 (pj.1.1 + quotientDirectionVector pj.2) - h.1 pj.1.1))
      (by
        intro v
        rcases v with ⟨v,j⟩
        let p := E v
        let q := (physicalArea_cellFinEquiv n).symm p
        have hq : physicalArea_siteEquiv n Θ₁ Θ₂ v = q := by
          apply (physicalArea_cellFinEquiv n).injective
          calc
            physicalArea_cellFinEquiv n (physicalArea_siteEquiv n Θ₁ Θ₂ v) = E v := rfl
            _ = physicalArea_cellFinEquiv n q :=
              (Equiv.apply_symm_apply (physicalArea_cellFinEquiv n) p).symm
        have hxq : QuotientAddGroup.mk (torusSquareRepresentative n q) = v := by
          apply (physicalArea_siteEquiv n Θ₁ Θ₂).injective
          rw [physicalArea_siteEquiv_mk, hq]
        have hp : physicalArea_cellFinEquiv n q = p :=
          Equiv.apply_symm_apply (physicalArea_cellFinEquiv n) p
        have hrep : p.1 = torusSquareRepresentative n q := by
          have hq' := physicalArea_cellFinEquiv_mk n q
          calc
            p.1 = (physicalArea_cellFinEquiv n q).1 := by rw [hp]
            _ = torusSquareRepresentative n q := by rw [hq']
        have hx : QuotientAddGroup.mk p.1 = v := by rw [hrep]; exact hxq
        have hlift := quotientHeight_edgeGradient_lift Q h (v,j) p.1 hx
        simpa [e, p, hrep] using hlift)
  have hcell :
      (∑ pj : physicalAreaCell n × Fin 2,
        (Int.natAbs (h.1 (pj.1.1 + quotientDirectionVector pj.2) - h.1 pj.1.1) : ℤ)) =
      TiltedIsing.sosEnergy n S.1 := by
    have hh : h.1 = S.1 := interfaceFirstFiberReferenceHeight_eq M S
    rw [Fintype.sum_prod_type]
    rw [hh]
    unfold TiltedIsing.sosEnergy
    rw [Finset.sum_subtype
      (Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ) ×ˢ Finset.Ico (0 : ℤ) ((n : ℕ) : ℤ))
      (by intro x; rfl)]
    apply Finset.sum_congr rfl
    intro a ha
    simp [Fin.sum_univ_two, quotientDirectionVector, Int.natCast_natAbs,
      Prod.add_def]
  have hareaZ :
      (sosInnerReferenceArea Q h : ℤ) = (n : ℤ)^2 + TiltedIsing.sosEnergy n S.1 := by
    rw [harea]
    rw [Nat.cast_add, hsites, hgrad]
    simp only [Nat.cast_sum]
    have hcast : (((n : ℕ)^2 : ℕ) : ℤ) = (n : ℤ)^2 := by norm_cast
    rw [hcast]
    rw [hcell]
  calc
    (sosInnerReferenceArea Q h : ℤ) = (n : ℤ)^2 + TiltedIsing.sosEnergy n S.1 := hareaZ
    _ = TiltedIsing.isingEnergy n (occupiedCubeConfiguration S.1) :=
      (physicalGraph_isingEnergy n S.1).symm

end TiltedIsing.Impl.Transfer
end
