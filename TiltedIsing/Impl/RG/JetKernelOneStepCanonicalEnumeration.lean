-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass
import Mathlib.Tactic

/-! # Canonical datum fibers

 Input degrees and retained occurrence subsets are counted
before valid color patterns. All remaining fields are structural proofs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Valid colors for fixed original degrees and a retained selection. -/
@[expose] noncomputable def JetKernelOneStepColorFiber {r : ℕ}
    (d e : Fin r → ℕ) (S : JetKernelOneStepSelections (fun i => d i + 2) e) :=
  {b : (i : Fin r) → Fin (d i + 2) → Bool //
    firstTreeRoleCount (jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (b i j))) .fastWhite =
    firstTreeRoleCount (jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (b i j))) .fastBlack ∧
    2 ≤ firstTreeRoleCount (jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (b i j))) .external ∧
    ∀ i, Even (d i + 2)}

noncomputable instance jetKernelOneStepColorFiberFintype {r : ℕ} (d e : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => d i + 2) e) :
    Fintype (JetKernelOneStepColorFiber d e S) := by
  unfold JetKernelOneStepColorFiber
  infer_instance

/-- Reassemble one actual canonical datum from its degree/selection/color
fiber, retaining all original occurrence identities. -/
@[expose] noncomputable def jetKernelOneStepDatumOfFiber {r : ℕ} (hr : 0 < r)
    (d e : Fin r → ℕ) (S : JetKernelOneStepSelections (fun i => d i + 2) e)
    (b : JetKernelOneStepColorFiber d e S) : JetKernelOneStepColorDatum r where
  arity_pos := hr
  degree := d
  retained := e
  selection := S
  color := b.val
  balanced := b.property.1
  nonconstant := b.property.2.1
  even := b.property.2.2

/-- Valid canonical color fibers form a subpartition of the real
complete-input masses, without a multiplicity for omitted colors. -/
theorem jetKernelOneStepColorFiber_input_partition
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (hr : 0 < r)
    (d e : Fin r → ℕ) (S : JetKernelOneStepSelections (fun i => d i + 2) e)
    (K : Fin r → JetKernel p) (κ ρ s : ℝ)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (hρ : 0 < ρ) (hs : 0 < s)
    (c : Fin r → ℂ) :
    (∑ b : JetKernelOneStepColorFiber d e S,
      ∏ i, (jetKernelOneStepDatumOfFiber hr d e S b).inputMass K κ s c i) ≤
      ∏ i, ((s ^ 2)⁻¹ * ‖c i‖) * ((K i).degreeNorm κ s (d i)).toReal := by
  let F := fun b : (i : Fin r) → Fin (d i + 2) → Bool =>
    ∏ i, ((s ^ 2)⁻¹ * ‖c i‖) *
      ((K i).maskedDegreeNorm κ s (d i) (jetKernelOneStepWordColorMask (b i))).toReal
  have he (b : JetKernelOneStepColorFiber d e S) :
      (∏ i, (jetKernelOneStepDatumOfFiber hr d e S b).inputMass K κ s c i) = F b.val := by
    apply Finset.prod_congr rfl
    intro i _
    unfold JetKernelOneStepColorDatum.inputMass
    congr 3
    funext α
    exact propext ((jetKernelOneStepDatumOfFiber hr d e S b).mask_original i α)
  simp_rw [he]
  calc
    _ ≤ ∑ b, F b := by
      exact Finset.sum_le_sum_of_injOn Subtype.val
        (fun _ _ _ _ h => Subtype.ext h) (by simp)
        (fun _ _ => le_rfl) (fun b _ _ => by dsimp [F]; positivity)
    _ = _ := JetKernel.oneStep_wordColorMask_product_mass d K κ ρ s hK hρ hs c

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStepColorFiber_input_partition`

```lean
theorem jetKernelOneStepColorFiber_input_partition
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (hr: 0 < r)
 (d e: Fin r → ℕ) (S: JetKernelOneStepSelections (fun i => d i + 2) e)
 (K: Fin r → JetKernel p) (κ ρ s: ℝ)
 (hK: ∀ i, (K i).FiniteAt κ ρ s) (hρ : 0 < ρ) (hs: 0 < s)
 (c: Fin r → ℂ):
 (∑ b: JetKernelOneStepColorFiber d e S,
 ∏ i, (jetKernelOneStepDatumOfFiber hr d e S b).inputMass K κ s c i) ≤
 ∏ i, ((s ^ 2)⁻¹ * ‖c i‖) * ((K i).degreeNorm κ s (d i)).toReal
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
