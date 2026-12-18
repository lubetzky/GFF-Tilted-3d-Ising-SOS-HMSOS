-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesFermiSupport
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSupportCounting
import Mathlib.Tactic

/-! # Flavor-choice multiplicity in absolute spatial sums

See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. Reading the original color of a Fermi label forgets
exactly one two-valued choice per field. We retain that choice as data
before applying the positive-sum reindexing inequality.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- Flavor index forgotten by the original physical color map. -/
@[expose] def initialEndpoint_flavorIndex (a : Fin 4) : Fin 2 := ⟨a.val / 2, by omega⟩

/-- Record original occurrences and flavor choices separately. -/
@[expose] def initialEndpoint_occurrenceFlavorCode {n : ℕ}
    (u : (Fin n → Fin 4) × (Fin n → ℤ × ℤ)) :
    (Fin n → FieldOccurrence) × (Fin n → Fin 2) :=
  (initialEndpoint_originalTuple u.1 u.2, fun i => initialEndpoint_flavorIndex (u.1 i))

/-- The original occurrences and the retained flavor choices determine
the full quasiparticle tuple, including every repeated position. -/
theorem initialEndpoint_occurrenceFlavorCode_injective (n : ℕ) :
    Function.Injective (initialEndpoint_occurrenceFlavorCode (n := n)) := by
  rintro ⟨α,x⟩ ⟨β,y⟩ h
  apply Prod.ext
  · funext i
    apply Fin.ext
    have hc := congrArg (fun a => ((a.1 i).1).val) h
    have hf := congrArg (fun a => (a.2 i).val) h
    change (α i).val % 2 = (β i).val % 2 at hc
    change (α i).val / 2 = (β i).val / 2 at hf
    have ha := (α i).isLt
    have hb := (β i).isLt
    dsimp only at *
    omega
  · funext i
    exact congrArg (fun a => (a.1 i).2) h

/-- Splitting into Fermi flavors costs at most two choices per field
in every nonnegative spatial sum. No spatial entropy or range factor
is introduced, and no convergence premise is needed. -/
theorem initialEndpoint_flavor_tsum_le (n : ℕ)
    (B : (Fin n → FieldOccurrence) → ℝ≥0∞) :
    (∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
      B (initialEndpoint_originalTuple α x)) ≤
      (2 : ℝ≥0∞) ^ n * ∑' v : Fin n → FieldOccurrence, B v := by
  have h := ENNReal.tsum_comp_le_tsum_of_injective
    (initialEndpoint_occurrenceFlavorCode_injective n)
    (fun u : (Fin n → FieldOccurrence) × (Fin n → Fin 2) => B u.1)
  change (∑' u : (Fin n → Fin 4) × (Fin n → ℤ × ℤ),
      B (initialEndpoint_originalTuple u.1 u.2)) ≤
    ∑' u : (Fin n → FieldOccurrence) × (Fin n → Fin 2), B u.1 at h
  simpa only [ENNReal.tsum_prod',
    tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ENNReal.tsum_mul_left] using h

end TiltedIsing.Impl.RG

/-!
## Statement — internal FlavorCounting helpers

These declarations are internal proof ingredients for the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. They are not the endpoint-verification source node.

Verbatim statements:

```lean
theorem initialEndpoint_occurrenceFlavorCode_injective (n : ℕ) :
    Function.Injective (initialEndpoint_occurrenceFlavorCode (n := n))

theorem initialEndpoint_flavor_tsum_le (n : ℕ)
    (B : (Fin n → FieldOccurrence) → ℝ≥0∞) :
    (∑' α : Fin n → Fin 4, ∑' x : Fin n → ℤ × ℤ,
      B (initialEndpoint_originalTuple α x)) ≤
      (2 : ℝ≥0∞) ^ n * ∑' v : Fin n → FieldOccurrence, B v
```

- Original color together with the retained two-valued flavor determines the original Fermi label.
- The injective coding preserves all positions, including repetitions.
- The extended nonnegative sum costs at most 2^n choices; no convergence or spatial-range premise is added.
-/
