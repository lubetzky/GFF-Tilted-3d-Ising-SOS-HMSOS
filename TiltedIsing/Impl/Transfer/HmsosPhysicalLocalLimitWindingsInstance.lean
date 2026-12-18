-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMomentsStatement

/-! # Nonvacuous admissible windings at every positive physical slope

Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Rounded positive winding numbers give an actual
sequence, used to identify the sequence-independent limiting coupling.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter Topology
noncomputable section

/-- Positive rounding error is at most one lattice height. -/
theorem hmsosRoundedWindingRatio_tendsto (θ : ℝ) (hθ : 0 < θ) :
    Tendsto (fun k : ℕ => ((Nat.floor (θ*(k+1))+1 : ℕ) : ℝ)/(k+1)) atTop (𝓝 θ) := by
  have hn : Tendsto (fun k : ℕ => (k : ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hzero : Tendsto (fun k : ℕ => (1 : ℝ)/((k : ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have hlow (k : ℕ) : 0 ≤ ((Nat.floor (θ*(k+1))+1 : ℕ) : ℝ)/(k+1)-θ := by
    have hfloor := Nat.lt_floor_add_one (θ*((k : ℝ)+1))
    have hden : (0 : ℝ) < k+1 := by positivity
    rw [sub_nonneg,le_div_iff₀ hden]
    simpa only [Nat.cast_add,Nat.cast_one] using hfloor.le
  have hupp (k : ℕ) : ((Nat.floor (θ*(k+1))+1 : ℕ) : ℝ)/(k+1)-θ ≤ 1/(k+1) := by
    have hfloor := Nat.floor_le (show (0 : ℝ) ≤ θ*((k : ℝ)+1) by positivity)
    have hden : (0 : ℝ) < k+1 := by positivity
    apply (sub_le_iff_le_add).mpr
    rw [div_le_iff₀ hden]
    simp only [Nat.cast_add,Nat.cast_one]
    have he : (1/((k : ℝ)+1)+θ)*((k : ℝ)+1) = 1+θ*((k : ℝ)+1) := by
      field_simp
    rw [he]
    linarith
  have hd := squeeze_zero hlow hupp hzero
  have hh := hd.add_const θ
  simpa only [zero_add,sub_add_cancel] using hh

/-- Every positive pair of source slopes has admissible positive windings. -/
theorem hmsosWindingsConverge_exists (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ := by
  let n : ℕ → ℕ+ := fun k => ⟨k+1,Nat.succ_pos k⟩
  let Θ₁ : ℕ → ℕ+ := fun k => ⟨Nat.floor (θ₁*((k : ℝ)+1))+1,Nat.succ_pos _⟩
  let Θ₂ : ℕ → ℕ+ := fun k => ⟨Nat.floor (θ₂*((k : ℝ)+1))+1,Nat.succ_pos _⟩
  refine ⟨n,Θ₁,Θ₂,?_,?_,?_⟩
  · exact tendsto_add_atTop_nat 1
  · simpa only [n,Θ₁,PNat.mk_coe,Nat.cast_add,Nat.cast_one] using hmsosRoundedWindingRatio_tendsto θ₁ hθ₁
  · simpa only [n,Θ₂,PNat.mk_coe,Nat.cast_add,Nat.cast_one] using hmsosRoundedWindingRatio_tendsto θ₂ hθ₂

end
end TiltedIsing.Impl.Transfer
end

/-!
## Continuation statements

The declarations below are construction results or conditional helpers.
They do not register an unconditional source theorem. The source locations
and mathematical objects are specified in this provider's module docstring
and declaration docstrings. Verbatim Lean statements follow.

* Object hypotheses: the explicitly named reference, full fiber/family,
 measure, or matching arguments have their source carrier meanings.
* Dependency hypotheses: exactly the named source statement Props, or
 the displayed hypotheses of the construction helper; no construction
 helper is substituted for an unconditional source node.
* Quantifiers: every parameter preceding the colon is universal; all
 existential witnesses and their scope appear after the colon.
* Conclusions: the displayed type is the entire claimed construction
 result, including both observation branches where applicable.

### `hmsosRoundedWindingRatio_tendsto`

```lean
theorem hmsosRoundedWindingRatio_tendsto (θ : ℝ) (hθ : 0 < θ):
 Tendsto (fun k: ℕ => ((Nat.floor (θ*(k+1))+1 : ℕ): ℝ)/(k+1)) atTop (𝓝 θ)
```

### `hmsosWindingsConverge_exists`

```lean
theorem hmsosWindingsConverge_exists (θ₁ θ₂ : ℝ) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂):
 ∃ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂
```

-/
