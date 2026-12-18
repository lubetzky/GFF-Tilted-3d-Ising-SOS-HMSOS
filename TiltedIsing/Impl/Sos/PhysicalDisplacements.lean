-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.ColumnComponent

/-! # The two physical SOS displacements
The common-lift convention of `sec:sos-physical-limit#def-displacements`,
§6.4 [`sec:sos-physical-limit`]. These definitions apply to all three spin fields, so
finite planar histories and periodic histories use the same convention.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
noncomputable section

/-- Outer displacement `H(z)-φ(z)` on the common physical lift. -/
def sosPhysicalDisplacement₁ (φ H : Cube → Bool) (z : Square) : ℤ :=
  TiltedIsing.columnHeight H z - TiltedIsing.columnHeight φ z

/-- Inner displacement `S(z)-H(z)` on the same physical lift. -/
def sosPhysicalDisplacement₂ (H S : Cube → Bool) (z : Square) : ℤ :=
  TiltedIsing.columnHeight S z - TiltedIsing.columnHeight H z

/-- The total physical displacement is the sum of the two stages
(`sec:sos-physical-limit#def-displacements`, §6.4 [`sec:sos-physical-limit`]). -/
theorem sosPhysicalDisplacements (φ H S : Cube → Bool) (z : Square) :
    sosPhysicalDisplacement₁ φ H z + sosPhysicalDisplacement₂ H S z =
      TiltedIsing.columnHeight S z - TiltedIsing.columnHeight φ z := by
  unfold sosPhysicalDisplacement₁ sosPhysicalDisplacement₂
  omega

/-- A nonzero displacement between graph surfaces changes an actual spin. -/
theorem sosPhysicalDisplacement_ne_zero_iff (σ τ : Cube → Bool)
    (hσ : IsGraphConfiguration σ) (hτ : IsGraphConfiguration τ) (z : Square) :
    TiltedIsing.columnHeight σ z - TiltedIsing.columnHeight τ z ≠ 0 ↔
      ∃ k : ℤ, σ (z.1,z.2,k) ≠ τ (z.1,z.2,k) := by
  constructor
  · intro hn
    have hne : TiltedIsing.columnHeight σ z ≠ TiltedIsing.columnHeight τ z :=
      sub_ne_zero.mp hn
    refine ⟨min (TiltedIsing.columnHeight σ z) (TiltedIsing.columnHeight τ z), ?_⟩
    apply (graph_spin_ne_iff_interval σ τ hσ hτ z _).mpr
    constructor
    · exact le_rfl
    · omega
  · rintro ⟨k,hk⟩ he
    have heq := sub_eq_zero.mp he
    exact hk (by rw [hσ z k, hτ z k, heq])

end
end TiltedIsing.Impl.Sos
end

/-!
## `sec:sos-physical-limit#def-displacements`

```lean
def sosPhysicalDisplacement₁ (φ H : Cube → Bool) (z : Square) : ℤ :=
  TiltedIsing.columnHeight H z - TiltedIsing.columnHeight φ z
def sosPhysicalDisplacement₂ (H S : Cube → Bool) (z : Square) : ℤ :=
  TiltedIsing.columnHeight S z - TiltedIsing.columnHeight H z
theorem sosPhysicalDisplacements (φ H S : Cube → Bool) (z : Square) :
    sosPhysicalDisplacement₁ φ H z + sosPhysicalDisplacement₂ H S z =
      TiltedIsing.columnHeight S z - TiltedIsing.columnHeight φ z
```

* Common lift and origin: the three spin fields are functions on the same `Cube`.
* Every physical column: `z : Square`.
* First and second displacements: the two literal column-height differences.
* Total displacement: the theorem's equality, with no extra premise.
-/
