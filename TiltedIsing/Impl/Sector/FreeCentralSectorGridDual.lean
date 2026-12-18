-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorReciprocalCells
public import TiltedIsing.Impl.RG.RGBerezin
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! # The shifted Fourier grid has the quotient volume -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped Classical

noncomputable section

private abbrev CellQuotient (T : RGTorusShape) := HexCoord ⧸ rgPeriodLattice T.basis

/-- A Fourier point evaluated on an integer displacement. The reflected second
coordinate is the same one as in the restriction to period generators. -/
def freeSectorLatticeCharacter (z : Circle × Circle) : AddChar HexCoord Circle where
  toFun v := z.1 ^ v.1 * z.2 ^ (-v.2)
  map_zero_eq_one' := by simp
  map_add_eq_mul' v w := by
    change z.1 ^ (v.1 + w.1) * z.2 ^ (-(v.2 + w.2)) =
      (z.1 ^ v.1 * z.2 ^ (-v.2)) * (z.1 ^ w.1 * z.2 ^ (-w.2))
    rw [neg_add, zpow_add, zpow_add]
    ac_rfl

/-- The values of a lattice character on the two period generators. -/
theorem freeSectorLatticeCharacter_periods (T : RGTorusShape) (z : Circle × Circle) :
    freeSectorPeriodHom T z =
      (freeSectorLatticeCharacter z (T.basis.a, T.basis.c),
        freeSectorLatticeCharacter z (T.basis.b, T.basis.d)) := rfl

/-- An untwisted Fourier point evaluates to one on the full period lattice. -/
theorem freeSectorLatticeCharacter_trivial (T : RGTorusShape)
    (z : ↥(freeSectorCharacterGrid T 1)) :
    rgPeriodLattice T.basis ≤ (freeSectorLatticeCharacter z).toAddMonoidHom.ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro v ⟨i, rfl⟩
  have hz := mem_freeSectorCharacterGrid.mp z.2
  rw [← freeSectorPeriodHom_apply, freeSectorLatticeCharacter_periods] at hz
  fin_cases i
  · exact congrArg Prod.fst hz
  · exact congrArg Prod.snd hz

/-- The untwisted Fourier grid point as a character of the actual finite cell quotient. -/
def freeSectorQuotientCharacter (T : RGTorusShape)
    (z : ↥(freeSectorCharacterGrid T 1)) : AddChar (HexCoord ⧸ rgPeriodLattice T.basis) Circle := by
  exact AddChar.toAddMonoidHomEquiv.symm <|
    QuotientAddGroup.lift (rgPeriodLattice T.basis) (freeSectorLatticeCharacter z).toAddMonoidHom
      (freeSectorLatticeCharacter_trivial T z)

theorem freeSectorQuotientCharacter_apply (T : RGTorusShape)
    (z : ↥(freeSectorCharacterGrid T 1)) (v : HexCoord) :
    freeSectorQuotientCharacter T z (QuotientAddGroup.mk' (rgPeriodLattice T.basis) v) =
      freeSectorLatticeCharacter z v := rfl

/-- The quotient character determines its Fourier point. -/
theorem freeSectorQuotientCharacter_injective (T : RGTorusShape) :
    Function.Injective (freeSectorQuotientCharacter T) := by
  intro z w h
  have h₁ := congrArg (fun χ : AddChar (CellQuotient T) Circle =>
    χ (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (1, 0))) h
  have h₂ := congrArg (fun χ : AddChar (CellQuotient T) Circle =>
    χ (QuotientAddGroup.mk' (rgPeriodLattice T.basis) (0, -1))) h
  simp only [freeSectorQuotientCharacter_apply, freeSectorLatticeCharacter, AddChar.coe_mk,
    Int.reduceNeg, neg_zero, zpow_zero, zpow_one, one_mul, mul_one] at h₁ h₂
  exact Subtype.ext (Prod.ext h₁ h₂)

/-- Every circle-valued quotient character comes from the untwisted grid. -/
theorem freeSectorQuotientCharacter_surjective (T : RGTorusShape) :
    Function.Surjective (freeSectorQuotientCharacter T) := by
  intro χ
  let q := QuotientAddGroup.mk' (rgPeriodLattice T.basis)
  let ψ := χ.compAddMonoidHom q
  let z := (ψ (1, 0), ψ (0, -1))
  have he (v : HexCoord) : freeSectorLatticeCharacter z v = ψ v := by
    have hv : v.1 • ((1, 0) : HexCoord) + (-v.2) • ((0, -1) : HexCoord) = v := by
      apply Prod.ext <;> simp
    conv_rhs => rw [← hv]
    rw [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow]
    rfl
  have hp (v : HexCoord) (hv : v ∈ rgPeriodLattice T.basis) : ψ v = 1 := by
    change χ (q v) = 1
    have hq : q v = 0 := (QuotientAddGroup.eq_zero_iff v).mpr hv
    rw [hq, AddChar.map_zero_eq_one]
  have hz : z ∈ freeSectorCharacterGrid T 1 := by
    rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, freeSectorLatticeCharacter_periods,
      he, he]
    apply Prod.ext
    · exact hp _ (AddSubgroup.subset_closure ⟨(0 : Fin 2), by simp⟩)
    · exact hp _ (AddSubgroup.subset_closure ⟨(1 : Fin 2), by simp⟩)
  refine ⟨⟨z, hz⟩, ?_⟩
  apply AddChar.ext
  intro x
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk'_surjective (rgPeriodLattice T.basis) x
  exact (freeSectorQuotientCharacter_apply T ⟨z, hz⟩ v).trans (he v)

/-- Translating one fixed point of a shifted grid gives a bijection from the
untwisted grid to that grid. -/
def freeSectorCharacterGridTranslate (T : RGTorusShape) {θ : Circle × Circle}
    (z : ↥(freeSectorCharacterGrid T θ)) :
    ↥(freeSectorCharacterGrid T 1) ≃ ↥(freeSectorCharacterGrid T θ) where
  toFun p := ⟨p.1 * z.1, by
    have hp := mem_freeSectorCharacterGrid.mp p.2
    have hz := mem_freeSectorCharacterGrid.mp z.2
    rw [← freeSectorPeriodHom_apply] at hp hz
    rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, map_mul, hp, hz, one_mul]⟩
  invFun p := ⟨p.1 / z.1, by
    have hp := mem_freeSectorCharacterGrid.mp p.2
    have hz := mem_freeSectorCharacterGrid.mp z.2
    rw [← freeSectorPeriodHom_apply] at hp hz
    rw [mem_freeSectorCharacterGrid, ← freeSectorPeriodHom_apply, map_div, hp, hz, div_self']⟩
  left_inv p := Subtype.ext (mul_div_cancel_right _ _)
  right_inv p := Subtype.ext (div_mul_cancel _ _)

/-- The circle-valued and complex-valued character types of the finite quotient coincide. -/
def freeSectorCircleCharEquiv (T : RGTorusShape) :
    AddChar (HexCoord ⧸ rgPeriodLattice T.basis) Circle ≃
      AddChar (HexCoord ⧸ rgPeriodLattice T.basis) ℂ where
  toFun χ := Circle.coeHom.compAddChar χ
  invFun χ :=
    { toFun := fun v => ⟨χ v, by
        exact mem_sphere_zero_iff_norm.mpr (χ.norm_apply v)⟩
      map_zero_eq_one' := Subtype.ext χ.map_zero_eq_one
      map_add_eq_mul' v w := Subtype.ext (χ.map_add_eq_mul v w) }
  left_inv χ := by ext v; rfl
  right_inv χ := by ext v; rfl

/-- Statement — the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]; the proof of Lemma 5.41 [`lem:free-central-sector`]. At every
boundary character the full Fourier grid has one point per torus cell.
The shifted fiber is a translate of the finite quotient's dual. -/
theorem freeSectorCharacterGrid_card (T : RGTorusShape) (θ : Circle × Circle) :
    ((freeSectorCharacterGrid T θ).card : ℝ) = freeSectorVolume T := by
  let z : ↥(freeSectorCharacterGrid T θ) :=
    ⟨freeSectorReciprocalCellCenter T θ 1, freeSectorReciprocalCellCenter_mem T θ 1⟩
  let e := (Equiv.ofBijective (freeSectorQuotientCharacter T)
    ⟨freeSectorQuotientCharacter_injective T, freeSectorQuotientCharacter_surjective T⟩).trans
      (freeSectorCircleCharEquiv T)
  let b : CellQuotient T ≃ RGTorusBlackVertex T :=
    ⟨fun q => ⟨(q, true), rfl⟩, fun q => q.1.1, fun _ => rfl,
      fun q => Subtype.ext (Prod.ext rfl q.2.symm)⟩
  have h := Fintype.card_congr ((freeSectorCharacterGridTranslate T z).symm.trans e)
  rw [Fintype.card_coe, AddChar.card_eq, Fintype.card_congr b] at h
  exact congrArg (fun n : ℕ => (n : ℝ)) h

end

end TiltedIsing.Impl.RG

end
