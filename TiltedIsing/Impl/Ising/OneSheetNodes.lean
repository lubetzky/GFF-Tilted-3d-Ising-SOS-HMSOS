-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.GasRepresentationProof
import Mathlib

/-!
# Node-facing one-sheet contour identities

The source display `eq:ising-one-sheet-gas` is the finite-cylinder identity proved by the
gas-representation step (eq. (6.38) [`eq:ising-one-sheet-gas`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

/-- **Statement — `eq:ising-one-sheet-gas`** (eq. (6.38) [`eq:ising-one-sheet-gas`]).

Verbatim Lean statement:

```lean
theorem eq_ising_one_sheet_gas (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :
    oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I =
      interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I
```

Source correspondence:
* `For every bubble-free I fitting in Λ`: `I : ErasureInterface n Θ₁ Θ₂ M`.
* The finite cylinder `Λ`: `n`, `Θ₁`, `Θ₂`, and `M`.
* The inverse temperature: the free parameter `β`; the identity has no large-β premise.
* `Ξ⁽¹⁾_{β,Λ}(I)`: `oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I`.
* Sum over compatible contour families avoiding `I`: `interfaceCompatibleContourPartitionFunction`
  (its definition is the source family sum with activities `zβ`). -/
theorem eq_ising_one_sheet_gas (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (I : ErasureInterface n Θ₁ Θ₂ M) :
    oneSheetErasurePartitionFunction β n Θ₁ Θ₂ M I =
      interfaceCompatibleContourPartitionFunction β n Θ₁ Θ₂ M I := by
  exact oneSheetErasurePartitionFunction_eq_interfaceCompatibleContourPartitionFunction
    β n Θ₁ Θ₂ M I

end TiltedIsing.Impl.Ising

end
