-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusLattice

/-! # No physical vertical period in the interface first fiber

`prop:interface-first-fiber#no-vertical-period`, the proof of Proposition 3.23 [`prop:interface-first-fiber`].
The physical generators have independent nonzero horizontal components.
This is independent of the SOS reference, its height, and the temperature.
-/

public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Lozenge

/-- The physical period lattice contains no nonzero vertical vector
(the proof of Proposition 3.23 [`prop:interface-first-fiber`]). -/
theorem interfaceFirstFiber_noVerticalPeriod (n Θ₁ Θ₂ : ℕ+)
    (γ : ℤ × ℤ × ℤ) (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ)
    (hx : γ.1 = 0) (hy : γ.2.1 = 0) : γ = 0 := by
  obtain ⟨a, b, rfl⟩ := hγ
  have hn : ((n : ℕ) : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have ha : a = 0 := (mul_eq_zero.mp hx).resolve_right hn
  have hb : b = 0 := (mul_eq_zero.mp hy).resolve_right hn
  simp [ha, hb]

end TiltedIsing.Impl.Interface

/-!
## `prop:interface-first-fiber#no-vertical-period`

```lean
theorem interfaceFirstFiber_noVerticalPeriod (n Θ₁ Θ₂ : ℕ+)
    (γ : ℤ × ℤ × ℤ) (hγ : TiltedIsing.InPeriodLattice n Θ₁ Θ₂ γ)
    (hx : γ.1 = 0) (hy : γ.2.1 = 0) : γ = 0
```

* Physical lattice of the tilted torus: `n Θ₁ Θ₂` and the frozen predicate `hγ`.
* Every physical period: `γ hγ`; no reference or temperature is fixed first.
* Vertical: `hx hy` say its two horizontal components vanish.
* No nonzero such vector: the conclusion `γ = 0`.
* No constants or extra proof hypotheses occur.
-/
