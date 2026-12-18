-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorGeometry
import Mathlib.Tactic

/-! # Primitive norm data for canonical color data

 The finite-input construction is specialized to
the actual complete input words and color masks. Occurrence capacities,
lengths and the retained pivot identity are proved from the datum.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The exact real input mass of a canonical color datum. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.inputMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ}
    (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (κ s : ℝ) (c : Fin r → ℂ) (i : Fin r) : ℝ :=
  ((s ^ 2)⁻¹ * ‖c i‖) *
    ((K i).maskedDegreeNorm κ s (d.degree i)
      (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal

set_option backward.isDefEq.respectTransparency false in
/-- The canonical color primitive datum. Its only analytic hypotheses
are primitive unit Gram and line bounds, and finite original input norms.
It assumes no capacity, pivot, input summability or contracted bound. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.primitiveData
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1))
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ ρ s lam : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ lam / s ^ 2)
    (K : Fin (r + 1) → JetKernel p)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (c : Fin (r + 1) → ℂ) :
    JetKernelOneStepNormData JetLeg (ℤ × ℤ) H
      (fun i => d.degree i + 2) d.retained (d.inputMass K κ s c) lam := by
  let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
  let root := (d.retained_pivot_exists pin).choose
  let pivot := (d.retained_pivot_exists pin).choose_spec.choose
  have hpivot := (d.retained_pivot_exists pin).choose_spec.choose_spec
  exact jetKernelOneStepFinitePrimitiveData d.family d.degree d.retained d.length
    (fun i => (d.length i).symm ▸ d.even i) d.external_eq d.capacity
    g ht A B hg hA hB κ ρ s lam hρ hκ hs hgs hgl d.mask K hK c
    pin root pivot hpivot

end TiltedIsing.Impl.RG

/-!
## Assembly statements

These declarations implement on the actual occurrence and jet carriers.

-/
