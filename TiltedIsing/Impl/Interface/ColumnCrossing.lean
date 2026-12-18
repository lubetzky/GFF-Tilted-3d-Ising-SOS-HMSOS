-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ColumnDisplacement
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # First repetition of a displacement column

The geometric step of `lem:sos-column-component#column-crossing`. The quotient is the direction-zero support
torus. Lifted paths are explicit consecutive squares, so a closing
period records the winding rather than just ambient connectivity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos

/-- A vertical transverse period is precisely a multiple of Θ₁. -/
theorem columnCrossing_verticalPeriod (n Θ₁ Θ₂ : ℕ+) (k : ℤ) :
    (0, k) ∈ (axisPeriodMap n Θ₁ Θ₂ 0).range ↔ (Θ₁ : ℤ) ∣ k := by
  constructor
  · rintro ⟨⟨a,b⟩, hab⟩
    have hx := congrArg Prod.fst hab
    have hy := congrArg Prod.snd hab
    change b * (n : ℤ) = 0 at hx
    change -(a * (Θ₁ : ℤ)) - b * (Θ₂ : ℤ) = k at hy
    have hb : b = 0 := (mul_eq_zero.mp hx).resolve_right (by exact_mod_cast n.ne_zero)
    refine ⟨-a, ?_⟩
    rw [hb] at hy
    nlinarith [hy]
  · rintro ⟨a, rfl⟩
    refine ⟨(-a,0), ?_⟩
    change (0 * (n : ℤ), -(-a * (Θ₁ : ℤ)) - 0 * (Θ₂ : ℤ)) = _
    ext <;> simp <;> ring

/-- Equality along a projected vertical column occurs exactly at
multiples of Θ₁. -/
theorem columnCrossing_eq_iff (n Θ₁ Θ₂ : ℕ+) (x k l : ℤ) :
    (QuotientAddGroup.mk (x,k) : AxisSquareTorus n Θ₁ Θ₂ 0) =
      QuotientAddGroup.mk (x,l) ↔ (Θ₁ : ℤ) ∣ k-l := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  simpa using columnCrossing_verticalPeriod n Θ₁ Θ₂ (k-l)

/-- Every segment of at most Θ₁ consecutive squares has no repetition. -/
theorem columnCrossing_injective (n Θ₁ Θ₂ : ℕ+) (x a : ℤ)
    (r : ℕ) (hr : r ≤ (Θ₁ : ℕ)) :
    Function.Injective (fun j : Fin r =>
      (QuotientAddGroup.mk (x,a+j.val) : AxisSquareTorus n Θ₁ Θ₂ 0)) := by
  intro i j hij
  have hd := (columnCrossing_eq_iff n Θ₁ Θ₂ x (a+i.val) (a+j.val)).mp hij
  have hi : (i.val : ℤ) < (Θ₁ : ℤ) := by exact_mod_cast i.isLt.trans_le hr
  have hj : (j.val : ℤ) < (Θ₁ : ℤ) := by exact_mod_cast j.isLt.trans_le hr
  have he : (a+(i.val : ℤ))-(a+j.val) = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  apply Fin.ext
  omega

/-- The full Θ₁-step column closes with a nonzero lift displacement.
This gives an explicit noncontractible loop whenever these squares
lie in the defect. -/
theorem columnCrossing_closingPeriod (n Θ₁ Θ₂ : ℕ+) (x a : ℤ) :
    (QuotientAddGroup.mk (x,a+(Θ₁ : ℤ)) : AxisSquareTorus n Θ₁ Θ₂ 0) =
      QuotientAddGroup.mk (x,a) ∧
    ((x,a+(Θ₁ : ℤ)) : Square) - (x,a) ≠ 0 ∧
    (∀ k : ℤ, SqStarAdj (x,k) (x,k+1)) := by
  refine ⟨(columnCrossing_eq_iff n Θ₁ Θ₂ x _ _).mpr ?_, ?_, ?_⟩
  · simp
  · intro he
    have hy := congrArg Prod.snd he
    simp at hy
  · intro k
    simp [SqStarAdj, Prod.ext_iff]

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.val}

/-- The periodic column-crossing clause. The
entire differing interval has one actual outer owner; its first r
squares are distinct and the reference face lies in its footprint.
No emptiness condition on the inner stage is needed. -/
theorem displacementSupport_columnCrossing_periodic
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ) (z : Square) (r : ℕ)
    (hr : 1 ≤ r) (hrΘ : r ≤ (Θ₁ : ℕ))
    (hdisp : r ≤ (TiltedIsing.columnHeight h.intermediate z -
      TiltedIsing.columnHeight φ.val z).natAbs) :
    ∃ d : HistoryOuterDefect h,
      columnReferenceFace φ.val z ∈ historyOuterFootprint h d ∧
      (∀ k : ℤ,
        min (TiltedIsing.columnHeight h.intermediate z)
          (TiltedIsing.columnHeight φ.val z) ≤ k →
        k < max (TiltedIsing.columnHeight h.intermediate z)
          (TiltedIsing.columnHeight φ.val z) →
        (QuotientAddGroup.mk (z.2,k) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.val.support) ∧
      (let a := min (TiltedIsing.columnHeight h.intermediate z)
          (TiltedIsing.columnHeight φ.val z)
       (∀ j : Fin r, (QuotientAddGroup.mk (z.2,a+j.val) :
          AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.val.support) ∧
       Function.Injective (fun j : Fin r =>
         (QuotientAddGroup.mk (z.2,a+j.val) : AxisSquareTorus n Θ₁ Θ₂ 0))) := by
  have hne : TiltedIsing.columnHeight h.intermediate z ≠
      TiltedIsing.columnHeight φ.val z := by
    intro he
    rw [he, sub_self, Int.natAbs_zero] at hdisp
    omega
  obtain ⟨hint,d,hd,hface⟩ := sosColumnComponent_outerDisplacement h z hne
  have hlen : (r : ℤ) ≤ max (TiltedIsing.columnHeight h.intermediate z)
      (TiltedIsing.columnHeight φ.val z) -
      min (TiltedIsing.columnHeight h.intermediate z) (TiltedIsing.columnHeight φ.val z) := by
    have hc : (r : ℤ) ≤ ((TiltedIsing.columnHeight h.intermediate z -
        TiltedIsing.columnHeight φ.val z).natAbs : ℤ) := by exact_mod_cast hdisp
    rw [Int.natCast_natAbs] at hc
    omega
  have hmem (k : ℤ) (hk : min (TiltedIsing.columnHeight h.intermediate z)
      (TiltedIsing.columnHeight φ.val z) ≤ k)
      (hk' : k < max (TiltedIsing.columnHeight h.intermediate z)
        (TiltedIsing.columnHeight φ.val z)) :
      (QuotientAddGroup.mk (z.2,k) : AxisSquareTorus n Θ₁ Θ₂ 0) ∈ d.val.support := by
    exact hd k ((hint k).mpr ⟨hk,hk'⟩)
  refine ⟨d,hface,hmem,?_,columnCrossing_injective n Θ₁ Θ₂ z.2 _ r hrΘ⟩
  intro j
  apply hmem <;> have hj : (j.val : ℤ) < r := by exact_mod_cast j.isLt
  all_goals omega

end TiltedIsing.Impl.Interface
