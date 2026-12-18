-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCarrier

/-! # Finite physical energy of planar histories

§3.2.3 [`sec:sos-positive-expansion`]. Relative energies are finite sums over physical
bonds, with every direction retained. Finiteness follows from finite spin
changes, without an energy cutoff or a periodic-realization choice.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Every nonzero relative-energy bond meets the finite changed-cube set. -/
theorem planarHistory_bondWeight_finite {τ : Cube → Bool} (σ : SosFinitePlanarState τ) :
    (Function.support (sosLocalityBondWeight σ.1 τ)).Finite := by
  let S : Set Cube := {c | σ.1 c ≠ τ c}
  let K : Set Bond := (S ×ˢ Set.univ) ∪
    ⋃ i : Fin 3, (fun c => (c - TiltedIsing.unitVec i, i)) '' S
  have hK : K.Finite := (σ.2.prod (Set.finite_univ : (Set.univ : Set (Fin 3)).Finite)).union
    (Set.finite_iUnion (fun i => σ.2.image (fun c => (c - TiltedIsing.unitVec i, i))))
  apply hK.subset
  intro b hb
  by_cases h₀ : σ.1 b.1 = τ b.1
  · have h₁ : σ.1 (b.1 + TiltedIsing.unitVec b.2) ≠
        τ (b.1 + TiltedIsing.unitVec b.2) := by
      intro he
      exact hb (by simp only [sosLocalityBondWeight, h₀, he, sub_self])
    exact Or.inr (Set.mem_iUnion.mpr ⟨b.2,
      ⟨b.1 + TiltedIsing.unitVec b.2, h₁, by simp⟩⟩)
  · exact Or.inl ⟨h₀, Set.mem_univ _⟩

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- First-stage physical excess relative to the planar reference. -/
def excess1 (h : SosFinitePlanarHistory φ) : ℝ :=
  (∑' b : Bond, sosLocalityBondWeight h.intermediate.1 φ.spin b : ℤ)

/-- Second-stage physical excess relative to the actual intermediate. -/
def excess2 (h : SosFinitePlanarHistory φ) : ℝ :=
  (∑' b : Bond, sosLocalityBondWeight h.finalState.1 h.intermediate.1 b : ℤ)

/-- Actual physical two-step energy in the source Boltzmann weight. -/
def excess (h : SosFinitePlanarHistory φ) : ℝ := h.excess1 + h.excess2

/-- The final and intermediate configurations differ at finitely many cubes. -/
theorem final_relative_finite (h : SosFinitePlanarHistory φ) :
    {c | h.finalState.1 c ≠ h.intermediate.1 c}.Finite := by
  apply (h.finalState.2.union h.intermediate.2).subset
  intro c hc
  by_cases hf : h.finalState.1 c = φ.spin c
  · exact Or.inr (fun hi => hc (hf.trans hi.symm))
  · exact Or.inl hf

/-- Both stages' physical energy series have finite support. -/
theorem energy_supports_finite (h : SosFinitePlanarHistory φ) :
    (Function.support (sosLocalityBondWeight h.intermediate.1 φ.spin)).Finite ∧
    (Function.support (sosLocalityBondWeight h.finalState.1 h.intermediate.1)).Finite :=
  ⟨planarHistory_bondWeight_finite h.intermediate,
    planarHistory_bondWeight_finite ⟨h.finalState.1, h.final_relative_finite⟩⟩

/-- Every isolated excess is likewise supported on finitely many bonds. -/
theorem isolated_energy_support_finite (h : SosFinitePlanarHistory φ) (d : h.Defect) :
    (Function.support (match d with
      | .inl a => sosLocalityBondWeight a.1.1.1 φ.spin
      | .inr g => sosLocalityBondWeight g.1.1.1 h.intermediate.1)).Finite := by
  cases d with
  | inl a => exact planarHistory_bondWeight_finite a.1.1
  | inr g => exact planarHistory_bondWeight_finite g.1.1

/-- The component allocation partitions the isolated defect excesses.
Physical patch additivity is a separate statement, not this definition. -/
theorem sum_componentExcess (h : SosFinitePlanarHistory φ) :
    (∑ C : h.overlapGraph.ConnectedComponent, h.componentExcess C) =
      ∑ d : h.Defect, h.defectExcess d := by
  unfold componentExcess
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  simp [SimpleGraph.ConnectedComponent.mem_supp_iff]

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## Construction helpers

Namespace and implicit variables are those of the declarations above.

```lean
theorem planarHistory_bondWeight_finite {τ : Cube → Bool} (σ : SosFinitePlanarState τ):
 (Function.support (sosLocalityBondWeight σ.1 τ)).Finite
```

```lean
theorem energy_supports_finite (h: SosFinitePlanarHistory φ):
 (Function.support (sosLocalityBondWeight h.intermediate.1 φ.spin)).Finite ∧
 (Function.support (sosLocalityBondWeight h.finalState.1 h.intermediate.1)).Finite
```

```lean
theorem sum_componentExcess (h: SosFinitePlanarHistory φ):
 (∑ C: h.overlapGraph.ConnectedComponent, h.componentExcess C) =
 ∑ d: h.Defect, h.defectExcess d
```

* Finite states are actual spin fields with finite change sets.
* The first finite-support conclusion is over all physical bonds, with
 direction label retained; each nonzero bond meets a changed cube.
* The two stage supports use respectively the original planar reference
 and the actual intermediate reference.
* allocation partitions isolated-defect energies by actual graph
 components. It does not define total physical excess to force additivity.
* These are carrier helpers. Physical patch additivity and periodic energy
 transport remain separate proof obligations.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `excess1`

```lean
def excess1 (h : SosFinitePlanarHistory φ) : ℝ
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `excess2`

```lean
def excess2 (h : SosFinitePlanarHistory φ) : ℝ
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `excess`

```lean
def excess (h : SosFinitePlanarHistory φ) : ℝ
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `final_relative_finite`

```lean
theorem final_relative_finite (h : SosFinitePlanarHistory φ) :
    {c | h.finalState.1 c ≠ h.intermediate.1 c}.Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `isolated_energy_support_finite`

```lean
theorem isolated_energy_support_finite (h : SosFinitePlanarHistory φ) (d : h.Defect) :
    (Function.support (match d with
      | .inl a => sosLocalityBondWeight a.1.1.1 φ.spin
      | .inr g => sosLocalityBondWeight g.1.1.1 h.intermediate.1)).Finite
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
