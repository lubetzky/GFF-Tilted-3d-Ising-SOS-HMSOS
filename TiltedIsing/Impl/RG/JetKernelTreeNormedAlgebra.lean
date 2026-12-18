-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTrimAssembly
public import TiltedIsing.Impl.RG.JetKernelNormAlgebra
public import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! # Linear algebra for the finite-kernel charts

The operations below are the existing pointwise
operations on full signed kernels. No quotient or degree cutoff is used.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

instance {p : Fin 2 → ℝ × ℝ} : Zero (JetKernel p) := ⟨JetKernel.zero p⟩
instance {p : Fin 2 → ℝ × ℝ} : Add (JetKernel p) := ⟨JetKernel.add⟩
instance {p : Fin 2 → ℝ × ℝ} : Neg (JetKernel p) := ⟨fun K => K.smul (-1)⟩
instance {p : Fin 2 → ℝ × ℝ} : Sub (JetKernel p) := ⟨fun K L => K.add (L.smul (-1))⟩
instance {p : Fin 2 → ℝ × ℝ} : SMul ℕ (JetKernel p) := ⟨fun n K => K.smul n⟩
instance {p : Fin 2 → ℝ × ℝ} : SMul ℤ (JetKernel p) := ⟨fun n K => K.smul n⟩
instance {p : Fin 2 → ℝ × ℝ} : SMul ℂ (JetKernel p) := ⟨JetKernel.smul⟩

instance {p : Fin 2 → ℝ × ℝ} : AddCommGroup (JetKernel p) :=
  Function.Injective.addCommGroup JetKernel.value (fun K L => JetKernel.ext_value K L)
    rfl (fun _ _ => rfl)
    (fun K => by funext n a x; change (-1 : ℂ) * _ = -_; ring)
    (fun K L => by funext n a x; change _ + (-1 : ℂ) * _ = _ - _; ring)
    (fun K n => by funext m a x; change (n : ℂ) * _ = n • _; simp)
    (fun K n => by funext m a x; change (n : ℂ) * _ = n • _; simp)

instance {p : Fin 2 → ℝ × ℝ} : Module ℂ (JetKernel p) :=
  Function.Injective.module ℂ
    ({ toFun := JetKernel.value, map_zero' := rfl, map_add' := fun _ _ => rfl } : JetKernel p →+
      ((n : ℕ) → (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ))
    (fun K L => JetKernel.ext_value K L) (fun _ _ => rfl)

/-- Exact homogeneity of the full norm. -/
theorem JetKernel.smul_normAt {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) (c : ℂ) (κ ρ s : ℝ) :
    (K.smul c).normAt κ ρ s = ENNReal.ofReal ‖c‖ * K.normAt κ ρ s := by
  have hsec (n : ℕ) (a : Fin (n + 1) → JetLeg) :
      (K.smul c).sectorNorm κ s n a = ENNReal.ofReal ‖c‖ * K.sectorNorm κ s n a := by
    rw [(K.smul c).sectorNorm_eq_at κ s n a 0, K.sectorNorm_eq_at κ s n a 0]
    simp only [JetKernel.smul, norm_mul, mul_assoc,
      ENNReal.ofReal_mul (norm_nonneg _), ENNReal.tsum_mul_left]
  unfold normAt degreeNorm
  simp_rw [hsec, ENNReal.tsum_mul_left]
  simp_rw [← mul_assoc, mul_comm _ (ENNReal.ofReal ‖c‖), mul_assoc]
  rw [ENNReal.tsum_mul_left]

/-- Irrelevance is a linear subspace of the actual carrier. -/
@[expose] def jetKernelTreeIrrelevantSubmodule (p : Fin 2 → ℝ × ℝ) :
    Submodule ℂ (JetKernel p) where
  carrier := {K | K.IsIrrelevant}
  zero_mem' := by exact ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  add_mem' := by
    intro K L hK hL
    exact ⟨fun a ha x => by change _ + _ = 0; rw [hK.1 a ha x, hL.1 a ha x, add_zero],
      fun a ha x => by change _ + _ = 0; rw [hK.2.1 a ha x, hL.2.1 a ha x, add_zero],
      fun a ha x => by change _ + _ = 0; rw [hK.2.2 a ha x, hL.2.2 a ha x, add_zero]⟩
  smul_mem' := by
    intro c K hK
    exact ⟨fun a ha x => by change c * _ = 0; rw [hK.1 a ha x, mul_zero],
      fun a ha x => by change c * _ = 0; rw [hK.2.1 a ha x, mul_zero],
      fun a ha x => by change c * _ = 0; rw [hK.2.2 a ha x, mul_zero]⟩

/-- Finite norm is closed under addition at a positive scale. -/
theorem JetKernel.FiniteAt.add {p : Fin 2 → ℝ × ℝ}
    {K L : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hL : L.FiniteAt κ ρ s) (hs : 0 ≤ s) : (K.add L).FiniteAt κ ρ s :=
  lt_of_le_of_lt (K.add_normAt_le L κ ρ s hs) (ENNReal.add_lt_top.mpr ⟨hK, hL⟩)

/-- Finite norm is closed under arbitrary complex scalars. -/
theorem JetKernel.FiniteAt.smul {p : Fin 2 → ℝ × ℝ}
    {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s) (c : ℂ) :
    (K.smul c).FiniteAt κ ρ s := by
  unfold FiniteAt
  rw [JetKernel.smul_normAt]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are assembly helpers or diagnostics, not source-node declarations.

### `JetKernel.smul_normAt`

```lean
theorem JetKernel.smul_normAt {p: Fin 2 → ℝ × ℝ}
 (K: JetKernel p) (c: ℂ) (κ ρ s: ℝ):
 (K.smul c).normAt κ ρ s = ENNReal.ofReal ‖c‖ * K.normAt κ ρ s
```

Parameters: K is any full kernel; c is any complex scalar; κ, ρ, s are arbitrary norm parameters.

Conclusion: the actual extended norm is homogeneous with factor ofReal ‖c‖.

### `JetKernel.FiniteAt.add`

```lean
theorem JetKernel.FiniteAt.add {p: Fin 2 → ℝ × ℝ}
 {K L: JetKernel p} {κ ρ s: ℝ} (hK: K.FiniteAt κ ρ s)
 (hL: L.FiniteAt κ ρ s) (hs: 0 ≤ s): (K.add L).FiniteAt κ ρ s
```

Parameters: K and L share p, κ, ρ, s.

Hypotheses: hK and hL assert finite norms; hs is scale nonnegativity.

Conclusion: the existing pointwise sum has finite norm at those same parameters.

### `JetKernel.FiniteAt.smul`

```lean
theorem JetKernel.FiniteAt.smul {p: Fin 2 → ℝ × ℝ}
 {K: JetKernel p} {κ ρ s: ℝ} (hK: K.FiniteAt κ ρ s) (c: ℂ):
 (K.smul c).FiniteAt κ ρ s
```

Parameters: K, p, κ, ρ, s and arbitrary complex c.

Hypothesis: hK is finite norm.

Conclusion: the existing scalar multiple has finite norm.
-/
