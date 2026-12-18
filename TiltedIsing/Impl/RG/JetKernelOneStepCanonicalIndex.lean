-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
import Mathlib.Tactic

/-! # Exact reindexing of canonical data

 The degree, retained degree, occurrence selection and
valid color fiber record each canonical datum once, including its proofs.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG

/-- All possible retained degrees at fixed complete input degrees. -/
@[expose] noncomputable def jetKernelOneStepRetainedBox {r : ℕ} (d : Fin r → ℕ) :=
  Fintype.piFinset (fun i => Finset.range (d i + 2 + 1))

/-- The retained degree is bounded by the complete input degree because
it is the cardinality of an actual occurrence subset. -/
theorem JetKernelOneStepColorDatum.retained_mem {r : ℕ}
    (d : JetKernelOneStepColorDatum r) : d.retained ∈ jetKernelOneStepRetainedBox d.degree := by
  simp only [jetKernelOneStepRetainedBox, Fintype.mem_piFinset, Finset.mem_range]
  intro i
  have hc := Finset.card_le_univ (d.selection i).val
  rw [(d.selection i).property, Fintype.card_fin] at hc
  dsimp only at hc
  omega

/-- Grouped canonical data at arity `r`. -/
@[expose] noncomputable def JetKernelOneStepCanonicalIndex (r : ℕ) :=
  Σ d : Fin r → ℕ, Σ e : {e // e ∈ jetKernelOneStepRetainedBox d},
    Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
      JetKernelOneStepColorFiber d e.val S

/-- Exact occurrence-preserving enumeration of canonical color data. -/
@[expose] noncomputable def jetKernelOneStepCanonicalEquiv {r : ℕ} (hr : 0 < r) :
    JetKernelOneStepColorDatum r ≃ JetKernelOneStepCanonicalIndex r where
  toFun d := ⟨d.degree, ⟨d.retained, d.retained_mem⟩, d.selection,
    ⟨d.color, d.balanced, d.nonconstant, d.even⟩⟩
  invFun z := jetKernelOneStepDatumOfFiber hr z.1 z.2.1.val z.2.2.1 z.2.2.2
  left_inv d := by cases d; rfl
  right_inv z := by
    rcases z with ⟨d, ⟨e,he⟩, S, ⟨b,hb⟩⟩
    rfl

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernelOneStepColorDatum.retained_mem`

```lean
theorem JetKernelOneStepColorDatum.retained_mem {r: ℕ}
 (d: JetKernelOneStepColorDatum r): d.retained ∈ jetKernelOneStepRetainedBox d.degree
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
