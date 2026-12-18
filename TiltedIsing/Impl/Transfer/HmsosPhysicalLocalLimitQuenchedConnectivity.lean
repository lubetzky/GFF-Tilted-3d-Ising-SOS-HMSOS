-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedComponent

/-! # Lifting the connected support of a complete marked defect

Quotient components use graph connectivity; geometric
witnesses use lifted paths with arbitrary deck displacement at the end.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) :=
  Classical.decEq _

/-- A quotient support walk lifts from every prescribed starting square,
with no injectivity or nonwrapping assumption. -/
theorem hmsosQuotientSupportWalk_lift {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    {u v : (D : Set (TransverseTorus n Θ₁ Θ₂))}
    (p : ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
      (D : Set (TransverseTorus n Θ₁ Θ₂))).Walk u v)
    (a : periodicSupportLift D)
    (ha : (QuotientAddGroup.mk a.1 : TransverseTorus n Θ₁ Θ₂) = u.1) :
    ∃ b : periodicSupportLift D,
      (QuotientAddGroup.mk b.1 : TransverseTorus n Θ₁ Θ₂) = v.1 ∧
      Nonempty ((sqStarGraph.induce (periodicSupportLift D)).Walk a b) := by
  induction p generalizing a with
  | nil => exact ⟨a,ha,⟨.nil⟩⟩
  | @cons u w v huw p ih =>
    have hstep : quotientSqStarAdj (periodicFootprintQuotient n Θ₁ Θ₂) u.1 w.1 := huw.2
    rcases hstep with heq | ⟨x,y,hx,hy,hxy⟩
    · exact False.elim (huw.1 heq)
    · let t := a.1 - x
      have hmk : (QuotientAddGroup.mk (y+t) : TransverseTorus n Θ₁ Θ₂) = w.1 := by
        have ht : (QuotientAddGroup.mk t : TransverseTorus n Θ₁ Θ₂) = 0 := by
          change QuotientAddGroup.mk (a.1-x) = 0
          rw [QuotientAddGroup.mk_sub]
          exact sub_eq_zero.mpr (ha.trans hx.symm)
        calc
          _ = (QuotientAddGroup.mk y : TransverseTorus n Θ₁ Θ₂) +
              QuotientAddGroup.mk t := by rw [QuotientAddGroup.mk_add]
          _ = w.1 + 0 := congrArg₂ (· + ·) hy ht
          _ = _ := add_zero _
      let b : periodicSupportLift D := ⟨y+t, by
        change (QuotientAddGroup.mk (y+t) : TransverseTorus n Θ₁ Θ₂) ∈ D
        rw [hmk]
        exact w.2⟩
      have hab : (sqStarGraph.induce (periodicSupportLift D)).Adj a b := by
        change SqStarAdj a.1 (y+t)
        have hat : a.1 = x+t := by dsimp [t]; abel
        rw [hat]
        constructor
        · intro heq
          exact hxy.1 (add_right_cancel heq)
        · simpa only [Prod.add_def, add_sub_add_right_eq_sub] using hxy.2
      obtain ⟨c,hc,⟨q⟩⟩ := ih b hmk
      exact ⟨c,hc,⟨q.cons hab⟩⟩

/-- Graph-connected marked supports satisfy the exact lifted-path
connectivity predicate used by the source witness construction. -/
theorem hmsosPeriodicMarkedDefect_support_connected {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (d : HmsosPeriodicMarkedDefect φ) : PeriodicSupportConnected d.support := by
  refine ⟨d.supportConnected.1, ?_⟩
  intro a b
  let u : (d.support : Set (TransverseTorus n Θ₁ Θ₂)) :=
    ⟨QuotientAddGroup.mk a.1,a.2⟩
  let v : (d.support : Set (TransverseTorus n Θ₁ Θ₂)) :=
    ⟨QuotientAddGroup.mk b.1,b.2⟩
  obtain ⟨p⟩ := d.supportConnected.2.preconnected u v
  exact hmsosQuotientSupportWalk_lift d.support p a rfl

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosQuotientSupportWalk_lift`

```lean
theorem hmsosQuotientSupportWalk_lift {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂))
    {u v : (D : Set (TransverseTorus n Θ₁ Θ₂))}
    (p : ((quotientSupportGraph (periodicFootprintQuotient n Θ₁ Θ₂)).induce
      (D : Set (TransverseTorus n Θ₁ Θ₂))).Walk u v)
    (a : periodicSupportLift D)
    (ha : (QuotientAddGroup.mk a.1 : TransverseTorus n Θ₁ Θ₂) = u.1) :
    ∃ b : periodicSupportLift D,
      (QuotientAddGroup.mk b.1 : TransverseTorus n Θ₁ Θ₂) = v.1 ∧
      Nonempty ((sqStarGraph.induce (periodicSupportLift D)).Walk a b)
```

### `hmsosPeriodicMarkedDefect_support_connected`

```lean
theorem hmsosPeriodicMarkedDefect_support_connected {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (d : HmsosPeriodicMarkedDefect φ) : PeriodicSupportConnected d.support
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
