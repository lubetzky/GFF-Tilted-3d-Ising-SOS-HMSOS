-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesOrderedSupport
public import TiltedIsing.Impl.RG.InfraredLocalizationPhysical
import Mathlib.Tactic

/-! # Physical flavor splitting of support coefficients

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The first integration has two color
slots, embedded as labels 0 and 1. Splitting each field into its two
Fermi flavors forgets the flavor when reading its original coefficient,
and multiplies by the actual Fermi phase. Repeated original occurrences
vanish by alternation, including tuples with different new flavor labels.
These helpers do not assert the bulk endpoint smallness theorem.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

variable [LinearOrder FieldOccurrence]

/-- Original two-color label of a quasiparticle label, with the source
order black+, white+, black−, white− (§5.4.1 [`sec:infrared-scales`]). -/
@[expose] def initialEndpoint_originalColor (a : Fin 4) : Fin 4 :=
  ⟨a.val % 2, by omega⟩

/-- The physical occurrence tuple before splitting its fields into
Fermi flavors. -/
@[expose] def initialEndpoint_originalTuple {n : ℕ}
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) : Fin n → FieldOccurrence :=
  fun i => (initialEndpoint_originalColor (α i), x i)

/-- The alternating ordered kernel of a physical support coefficient,
including its unanchored Fermi phases. The exterior order for K
is the ambient occurrence order used by `initialEndpoint_exteriorBasis`.
Transport of the first-step enumeration to this order is a separate
identification; it is not assumed by this definition. -/
@[expose] noncomputable def initialEndpoint_fermiKernel
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) :
    ConditionalRGOrderedKernelFamily :=
  fun _ α x => initialEndpoint_orderedSupport K (initialEndpoint_originalTuple α x) *
    infraredFermiPhase p α x

/-- The actual phase split is alternating under simultaneous exchange
of positions and flavor labels; no trivial-translation-character premise
is needed. -/
theorem initialEndpoint_fermiKernel_swap
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    initialEndpoint_fermiKernel K p n (fun k => α (Equiv.swap i j k))
      (fun k => x (Equiv.swap i j k)) = -initialEndpoint_fermiKernel K p n α x := by
  change initialEndpoint_orderedSupport K
      (initialEndpoint_originalTuple α x ∘ Equiv.swap i j) *
      infraredFermiPhase p (α ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) = _
  have hp : infraredFermiPhase p (α ∘ Equiv.swap i j) (x ∘ Equiv.swap i j) =
      infraredFermiPhase p α x := infraredFermiPhase_reindex p α x (Equiv.swap i j)
  rw [initialEndpoint_orderedSupport_swap K _ i j hij, hp]
  exact neg_mul _ _

/-- The flavor split on the ordered-kernel carrier. -/
@[expose] noncomputable def initialEndpoint_fermiOrderedKernels
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ) : ConditionalRGOrderedKernels where
  kernel := initialEndpoint_fermiKernel K p
  alternating := initialEndpoint_fermiKernel_swap K p

/-- The pointwise absolute-value identity for the physical flavor split.
It retains coincident positions and excludes only repeated original
field occurrences, whose exterior word is zero. -/
theorem initialEndpoint_fermiKernel_norm
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    ‖initialEndpoint_fermiKernel K p n α x‖ =
      if Function.Injective (initialEndpoint_originalTuple α x) then
        ‖K (Finset.univ.image (initialEndpoint_originalTuple α x))‖ else 0 := by
  rw [initialEndpoint_fermiKernel, norm_mul, infraredFermiPhase_norm, mul_one,
    initialEndpoint_orderedSupport_norm]
  split_ifs <;> congr 2 <;> ext y <;> simp

/-- The whole endpoint norm, including root supremum, all label choices,
nonroot factorial and both spatial weights, is unchanged when the
ordering signs and unit Fermi phases are removed inside absolute values.
The original support is retained, so repetitions are not overcounted. -/
theorem initialEndpoint_fermiKernel_endpointNorm
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) :
    conditionalRGInfraredEndpointNorm ε s₀ κ (initialEndpoint_fermiKernel K p) =
      conditionalRGInfraredEndpointNorm ε s₀ κ (fun _ α x =>
        if Function.Injective (initialEndpoint_originalTuple α x) then
          K (Finset.univ.image (initialEndpoint_originalTuple α x)) else 0) := by
  simp only [conditionalRGInfraredEndpointNorm, initialEndpoint_fermiKernel_norm,
    apply_ite (fun z : ℂ => ‖z‖), norm_zero]

end TiltedIsing.Impl.RG

/-!
## Statement — internal FermiSupport helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_fermiKernel_swap
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (i j : Fin n) (hij : i ≠ j)
    (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    initialEndpoint_fermiKernel K p n (fun k => α (Equiv.swap i j k))
      (fun k => x (Equiv.swap i j k)) = -initialEndpoint_fermiKernel K p n α x

theorem initialEndpoint_fermiKernel_norm
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (n : ℕ) (α : Fin n → Fin 4) (x : Fin n → ℤ × ℤ) :
    ‖initialEndpoint_fermiKernel K p n α x‖ =
      if Function.Injective (initialEndpoint_originalTuple α x) then
        ‖K (Finset.univ.image (initialEndpoint_originalTuple α x))‖ else 0

theorem initialEndpoint_fermiKernel_endpointNorm
    (K : Finset FieldOccurrence → ℂ) (p : Fin 2 → ℝ × ℝ)
    (ε : ConditionalRGDegreeParameter) (s₀ κ : {x : ℝ // 0 < x}) :
    conditionalRGInfraredEndpointNorm ε s₀ κ (initialEndpoint_fermiKernel K p) =
      conditionalRGInfraredEndpointNorm ε s₀ κ (fun _ α x =>
        if Function.Injective (initialEndpoint_originalTuple α x) then
          K (Finset.univ.image (initialEndpoint_originalTuple α x)) else 0)
```

- The ambient `[LinearOrder FieldOccurrence]` is the exterior order of K.
- Original physical color is retained while the new Fermi flavor is forgotten when reading K.
- Full unanchored Fermi phases are included; their translation characters are not discarded.
- The exact endpoint norm is preserved before local subtraction, including coincident positions.
-/
