-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedSupportProbability
public import TiltedIsing.Impl.Transfer.PhysicalHmsosQuotientHeights
public import TiltedIsing.Impl.Interface.ColumnCrossing

/-! # Displacement components in the complete marked fiber

The component below is an
actual mark of the complete gas, not a chosen two-step history.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) :=
  Classical.decEq _

/-- Displacement of a complete fiber atom at its original physical base
square, before choosing any separate root for the reference. -/
def hmsosCompleteFiberDisplacement {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) (z : Square) : ℤ :=
  TiltedIsing.columnHeight (physicalHmsosQuotientSpin σ.1) z -
    TiltedIsing.columnHeight φ.spin z

/-- Every changed quotient column is carried by a full marked component
of this same complete-fiber atom. -/
theorem hmsosCompleteFiber_changed_column_carried {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) (p : Square)
    (hp : p ∈ PlaneDiffSupport σ.1.1 φ.quotientHeight.1) :
    ∃ d ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1,
      (QuotientAddGroup.mk p : TransverseTorus n Θ₁ Θ₂) ∈ d.support := by
  let m := hmsosPeriodicCompleteState_toMarkedFamily σ
  have hrec : hmsosPeriodicMarkedFamily_toState m = σ :=
    (hmsosPeriodicMarkedCompleteEquiv φ).apply_symm_apply σ
  have hu := hmsosPeriodicMarkedFamily_toState_support m
  rw [hrec] at hu
  rw [quotientFiberDefectSupport_lift] at hp
  change QuotientAddGroup.mk p ∈
    (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ.1 : Finset (TransverseTorus n Θ₁ Θ₂)) at hp
  have hmem := congrArg (fun U : Finset (TransverseQuotientSites
    (periodicFootprintQuotient n Θ₁ Θ₂)) => QuotientAddGroup.mk p ∈ U) hu
  have hp' : QuotientAddGroup.mk p ∈ m.1.biUnion (fun d => d.support) :=
    hmem.mp hp
  exact Finset.mem_biUnion.mp hp'

/-- A displacement forces one actual gas mark containing the whole
changed vertical interval. It has at least `r` distinct quotient squares,
and contains one of the two transverse squares adjacent to the reference
horizontal face. The periodic range is precisely `r ≤ Θ₁`.
-/
theorem hmsosCompleteFiber_displacement_carried {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) (z : Square) (r : ℕ)
    (hr : 1 ≤ r) (hrΘ : r ≤ (Θ₁ : ℕ))
    (hdisp : r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs) :
    ∃ d ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1,
      r ≤ d.support.card ∧
      ((QuotientAddGroup.mk (z.2, TiltedIsing.columnHeight φ.spin z) :
          TransverseTorus n Θ₁ Θ₂) ∈ d.support ∨
        (QuotientAddGroup.mk (z.2, TiltedIsing.columnHeight φ.spin z - 1) :
          TransverseTorus n Θ₁ Θ₂) ∈ d.support) ∧
      ∀ k : ℤ,
        min (TiltedIsing.columnHeight (physicalHmsosQuotientSpin σ.1) z)
          (TiltedIsing.columnHeight φ.spin z) ≤ k →
        k < max (TiltedIsing.columnHeight (physicalHmsosQuotientSpin σ.1) z)
          (TiltedIsing.columnHeight φ.spin z) →
        (QuotientAddGroup.mk (z.2,k) : TransverseTorus n Θ₁ Θ₂) ∈ d.support := by
  classical
  let H := physicalHmsosQuotientSpin σ.1
  let u := TiltedIsing.columnHeight H z
  let v := TiltedIsing.columnHeight φ.spin z
  let a := min u v
  let b := max u v
  have hlen : (r : ℤ) ≤ b - a := by
    have hh : (r : ℤ) ≤ ((hmsosCompleteFiberDisplacement σ z).natAbs : ℤ) :=
      by exact_mod_cast hdisp
    rw [Int.natCast_natAbs] at hh
    change (r : ℤ) ≤ |u - v| at hh
    change (r : ℤ) ≤ max u v - min u v
    simpa only [max_sub_min_eq_abs', abs_sub_comm] using hh
  have hab : a < b := by omega
  have hcover (k : ℤ) (hak : a ≤ k) (hkb : k < b) :
      ∃ d ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1,
        (QuotientAddGroup.mk (z.2,k) : TransverseTorus n Θ₁ Θ₂) ∈ d.support := by
    apply hmsosCompleteFiber_changed_column_carried σ (z.2,k)
    have hchange := (graph_spin_ne_iff_interval H φ.spin
      (physicalHmsosQuotientSpin_graph σ.1 σ.2)
      (footprintStack_graph φ.spin φ.monotone (φ.ends 2)) z k).mpr ⟨hak,hkb⟩
    intro heq
    have he := congrFun heq z.1
    change σ.1.1 (z.2,k,z.1) = sosSpin φ.quotientHeight.1 (z.2,k,z.1) at he
    rw [φ.quotientHeight_spin] at he
    exact hchange he
  obtain ⟨d, hd, had⟩ := hcover a le_rfl hab
  have hall : ∀ k : ℤ, a ≤ k → k < b →
      (QuotientAddGroup.mk (z.2,k) : TransverseTorus n Θ₁ Θ₂) ∈ d.support := by
    intro k hk
    induction k, hk using Int.leInduction with
    | base => exact fun _ => had
    | succ k hk ih =>
      intro hkb
      have hkd := ih (by omega)
      obtain ⟨e, he, hke⟩ := hcover (k+1) (by omega) hkb
      have heq : d = e := by
        by_contra hne
        have hsep := (hmsosPeriodicCompleteState_toMarkedFamily σ).2 hd he hne
        apply hsep _ hkd _ hke
        refine Or.inr ⟨(z.2,k),(z.2,k+1),rfl,rfl,?_⟩
        simp [SqStarAdj, Prod.ext_iff]
      simpa [← heq] using hke
  have hcard : r ≤ d.support.card := by
    let f : Fin r → TransverseTorus n Θ₁ Θ₂ :=
      fun j => QuotientAddGroup.mk (z.2,a+j.val)
    have hinj : Function.Injective f :=
      columnCrossing_injective n Θ₁ Θ₂ z.2 a r hrΘ
    have hsub : Set.range f ⊆ (d.support : Set (TransverseTorus n Θ₁ Θ₂)) := by
      rintro x ⟨j,rfl⟩
      have hj : (j.val : ℤ) < r := by exact_mod_cast j.isLt
      apply hall <;> omega
    have hh := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective hinj] at hh
    simpa using hh
  refine ⟨d,hd,hcard,?_,hall⟩
  by_cases huv : u < v
  · right
    apply hall <;> dsimp [a,b] <;> omega
  · left
    apply hall <;> dsimp [a,b] <;> omega

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosCompleteFiber_changed_column_carried`

```lean
theorem hmsosCompleteFiber_changed_column_carried {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) (p : Square)
    (hp : p ∈ PlaneDiffSupport σ.1.1 φ.quotientHeight.1) :
    ∃ d ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1,
      (QuotientAddGroup.mk p : TransverseTorus n Θ₁ Θ₂) ∈ d.support
```

### `hmsosCompleteFiber_displacement_carried`

```lean
theorem hmsosCompleteFiber_displacement_carried {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (σ : HmsosPeriodicCompleteFiberState φ) (z : Square) (r : ℕ)
    (hr : 1 ≤ r) (hrΘ : r ≤ (Θ₁ : ℕ))
    (hdisp : r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs) :
    ∃ d ∈ (hmsosPeriodicCompleteState_toMarkedFamily σ).1,
      r ≤ d.support.card ∧
      ((QuotientAddGroup.mk (z.2, TiltedIsing.columnHeight φ.spin z) :
          TransverseTorus n Θ₁ Θ₂) ∈ d.support ∨
        (QuotientAddGroup.mk (z.2, TiltedIsing.columnHeight φ.spin z - 1) :
          TransverseTorus n Θ₁ Θ₂) ∈ d.support) ∧
      ∀ k : ℤ,
        min (TiltedIsing.columnHeight (physicalHmsosQuotientSpin σ.1) z)
          (TiltedIsing.columnHeight φ.spin z) ≤ k →
        k < max (TiltedIsing.columnHeight (physicalHmsosQuotientSpin σ.1) z)
          (TiltedIsing.columnHeight φ.spin z) →
        (QuotientAddGroup.mk (z.2,k) : TransverseTorus n Θ₁ Θ₂) ∈ d.support
```

* Source objects: the displayed reference, complete fiber, support, mark,
  height pair, or probability law has its full carrier meaning.
* Quantifiers and parameter scope: the displayed binders are universal;
  each existential and its scope is written in the conclusion.
* Normalization: a displayed summability certificate or temperature
  certificate types the actual normalized law. The periodic assembly
  derives the uniform summability and radius certificates internally.
* Conditional ingredients: only the hypotheses explicitly displayed in
  the helper signature are used. The unconditional periodic and annealed
  assemblies supply their quenched and normalization ingredients.
* Conclusions: the entire displayed result, including the periodic radius
  range and the source common-root stationarity clause where present.
-/
