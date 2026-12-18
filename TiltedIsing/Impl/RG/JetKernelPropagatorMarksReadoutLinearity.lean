-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksDatumPath
public import TiltedIsing.Impl.RG.JetKernelReadoutBound
public import TiltedIsing.Impl.RG.JetKernelFlowStatements
import Mathlib.Tactic

/-! # Finite-norm linearity of the actual seven-coordinate readout
 Spatial and first-moment
summability are derived from the kernel norm before interchanging sums.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Fourier symbols commute with a finite complex linear combination
of kernels having the actual finite spatial norm. -/
theorem jetPropagatorMark_symbol_finSum
    {p : Fin 2 → ℝ × ℝ} {J : Type*} [Fintype J]
    (K : J → JetKernel p) (c : J → ℂ) (κ ρ s : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ j, (K j).FiniteAt κ ρ s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    (JetKernel.finSum (fun j => (K j).smul (c j))).symbol (n + 1) α q =
      ∑ j, c j * (K j).symbol (n + 1) α q := by
  let phase := fun x : RGAnchoredPositionTuple (n + 1) =>
    Complex.exp (Complex.I * ((∑ i, jetLabelSign (α i) *
      momentumPairing (q i) (rgIntegerDisplacement (x.val i))) : ℂ))
  have hc (j : J) (m : Fin (n + 2) → JetMultiIndex) :
      Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
        (K j).value (n + 2) (fun i => (α i, m i)) x.val * phase x) := by
    apply Summable.of_norm
    convert (hK j).pinned_summable hκ hρ hs n (fun i => (α i, m i)) using 1
    funext x
    simp [phase, norm_mul, Complex.norm_exp]
  have he (m : Fin (n + 2) → JetMultiIndex) :
      (∑' x : RGAnchoredPositionTuple (n + 1),
        (∑ j, c j * (K j).value (n + 2) (fun i => (α i, m i)) x.val) * phase x) =
      ∑ j, c j * ∑' x : RGAnchoredPositionTuple (n + 1),
        (K j).value (n + 2) (fun i => (α i, m i)) x.val * phase x := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Summable.tsum_finsetSum (fun j _ => (hc j m).mul_left (c j))]
    simp only [tsum_mul_left]
  change (∑ m : Fin (n + 2) → JetMultiIndex,
      (∑' x : RGAnchoredPositionTuple (n + 1),
        (∑ j, c j * (K j).value (n + 2) (fun i => (α i, m i)) x.val) * phase x) *
          jetWordMultiplier α m q) = _
  simp_rw [he]
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact (Finset.mul_sum _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The genuine symbol-jet readout is complex-linear on finite sums;
its real momentum derivative does not alter the complex scalar. -/
theorem jetPropagatorMark_readout_finSum
    {p : Fin 2 → ℝ × ℝ} {J : Type*} [Fintype J]
    (K : J → JetKernel p) (c : J → ℂ) (κ ρ s s' : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ j, (K j).FiniteAt κ ρ s) :
    jetFlowLocalEncode ((JetKernel.finSum (fun j => (K j).smul (c j))).localReadout s') =
      ∑ j, c j • jetFlowLocalEncode ((K j).localReadout s') := by
  have hsymbol := jetPropagatorMark_symbol_finSum K c κ ρ s hκ.le hρ hs hK
  have hnu (w : Fin 2) :
      ((JetKernel.finSum (fun j => (K j).smul (c j))).localReadout s').nu w =
        ∑ j, c j * ((K j).localReadout s').nu w := by
    change _ / (s' : ℂ) = ∑ j, c j * (_ / (s' : ℂ))
    rw [hsymbol 0, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hq : ((JetKernel.finSum (fun j => (K j).smul (c j))).localReadout s').quartic =
      ∑ j, c j * ((K j).localReadout s').quartic := hsymbol 2 id 0
  have hv (w a : Fin 2) :
      ((JetKernel.finSum (fun j => (K j).smul (c j))).localReadout s').slope w a =
        ∑ j, c j * ((K j).localReadout s').slope w a := by
    have hd (j : J) : DifferentiableAt ℝ (fun t : ℝ =>
        (K j).symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) 0 :=
      ((K j).symbolLine_hasDerivAt_zero 1 (jetQuadraticLabels w) (fun _ => jetMomentumBasis a)
        (fun m => (hK j).pinned_summable hκ.le hρ hs 0 (fun i => (jetQuadraticLabels w i, m i)))
        (fun m => (hK j).fourier_moment_summable hκ hρ hs 0
          (fun i => (jetQuadraticLabels w i, m i)) (fun _ => jetMomentumBasis a))).differentiableAt
    have hh := HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => (hd j).hasDerivAt.const_mul (c j))
    have he : (fun t : ℝ => (JetKernel.finSum (fun j => (K j).smul (c j))).symbol 1
        (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a)) =
        fun t => ∑ j, c j * (K j).symbol 1 (jetQuadraticLabels w) (fun _ => t • jetMomentumBasis a) := by
      funext t
      exact hsymbol 0 _ _
    change deriv _ 0 = _
    rw [he]
    exact hh.deriv
  apply Prod.ext
  · funext w
    simpa [jetFlowLocalEncode, ← prod_mk_sum] using hnu w
  · apply Prod.ext
    · funext w a
      simpa [jetFlowLocalEncode, ← prod_mk_sum] using hv w a
    · simpa [jetFlowLocalEncode, ← prod_mk_sum] using hq

/-- Encoding the seven coordinates preserves their supremum bound. -/
theorem jetPropagatorMark_encode_norm_le (l : JetLocalCoefficients) :
    ‖jetFlowLocalEncode l‖ ≤ (l.magnitude : ℝ) := by
  have hn w : ‖l.nu w‖₊ ≤ l.magnitude :=
    (Finset.le_sup (f := fun w : Fin 2 => ‖l.nu w‖₊) (Finset.mem_univ w)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  have hv w a : ‖l.slope w a‖₊ ≤ l.magnitude :=
    (Finset.le_sup (f := fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊)
      (Finset.mem_univ (w,a))).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hq : ‖l.quartic‖₊ ≤ l.magnitude := le_max_right _ _
  change max ‖l.nu‖ (max ‖l.slope‖ ‖l.quartic‖) ≤ _
  refine max_le ((pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr ?_)
    (max_le ((pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr ?_) ?_)
  · intro w
    exact_mod_cast hn w
  · intro w
    apply (pi_norm_le_iff_of_nonneg (NNReal.coe_nonneg _)).mpr
    intro a
    exact_mod_cast hv w a
  · exact_mod_cast hq

set_option backward.isDefEq.respectTransparency false in
/-- Exact finite kernel interpolation gives an entire path of actual
beta readouts, with all spatial and momentum sums justified by norm finiteness. -/
theorem jetPropagatorMark_readout_interpolation_path
    {p : Fin 2 → ℝ × ℝ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → ℂ) (N : ℂ → JetKernel p) (κ ρ s s' : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hN : ∀ j, (N (v j)).FiniteAt κ ρ s)
    (hi : ∀ θ, N θ = ∑ j, (Lagrange.basis Finset.univ v j).eval θ • N (v j)) :
    Differentiable ℂ (fun θ => jetFlowLocalEncode ((N θ).localReadout s')) := by
  have he (θ : ℂ) : jetFlowLocalEncode ((N θ).localReadout s') =
      ∑ j, (Lagrange.basis Finset.univ v j).eval θ •
        jetFlowLocalEncode ((N (v j)).localReadout s') := by
    have hk : (∑ j, (Lagrange.basis Finset.univ v j).eval θ • N (v j)) =
        JetKernel.finSum (fun j => (N (v j)).smul ((Lagrange.basis Finset.univ v j).eval θ)) := by
      apply JetKernel.ext_value
      funext n a x
      let ev : JetKernel p →ₗ[ℂ] ℂ := {
        toFun := fun K => K.value n a x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
      change ev (∑ j, (Lagrange.basis Finset.univ v j).eval θ • N (v j)) = _
      rw [map_sum]
      simp only [map_smul]
      rfl
    rw [hi θ, hk]
    exact jetPropagatorMark_readout_finSum (fun j => N (v j))
      (fun j => (Lagrange.basis Finset.univ v j).eval θ) κ ρ s s' hκ hρ hs hN
  have hefun := funext he
  rw [hefun]
  exact Differentiable.fun_sum (fun j _ =>
    (Lagrange.basis Finset.univ v j).differentiable.smul_const _)

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetPropagatorMark_symbol_finSum`

```lean
theorem jetPropagatorMark_symbol_finSum
 {p: Fin 2 → ℝ × ℝ} {J: Type*} [Fintype J]
 (K: J → JetKernel p) (c: J → ℂ) (κ ρ s: ℝ)
 (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs: 0 < s)
 (hK: ∀ j, (K j).FiniteAt κ ρ s)
 (n: ℕ) (α : Fin (n + 2) → Fin 4) (q: Fin (n + 2) → ℝ × ℝ):
 (JetKernel.finSum (fun j => (K j).smul (c j))).symbol (n + 1) α q =
 ∑ j, c j * (K j).symbol (n + 1) α q
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_readout_finSum`

```lean
theorem jetPropagatorMark_readout_finSum
 {p: Fin 2 → ℝ × ℝ} {J: Type*} [Fintype J]
 (K: J → JetKernel p) (c: J → ℂ) (κ ρ s s' : ℝ)
 (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (hK: ∀ j, (K j).FiniteAt κ ρ s):
 jetFlowLocalEncode ((JetKernel.finSum (fun j => (K j).smul (c j))).localReadout s') =
 ∑ j, c j • jetFlowLocalEncode ((K j).localReadout s')
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_encode_norm_le`

```lean
theorem jetPropagatorMark_encode_norm_le (l: JetLocalCoefficients):
 ‖jetFlowLocalEncode l‖ ≤ (l.magnitude: ℝ)
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetPropagatorMark_readout_interpolation_path`

```lean
theorem jetPropagatorMark_readout_interpolation_path
 {p: Fin 2 → ℝ × ℝ} {J: Type*} [Fintype J] [DecidableEq J]
 (v: J → ℂ) (N: ℂ → JetKernel p) (κ ρ s s' : ℝ)
 (hκ : 0 < κ) (hρ : 0 < ρ) (hs: 0 < s)
 (hN: ∀ j, (N (v j)).FiniteAt κ ρ s)
 (hi: ∀ θ, N θ = ∑ j, (Lagrange.basis Finset.univ v j).eval θ • N (v j)):
 Differentiable ℂ (fun θ => jetFlowLocalEncode ((N θ).localReadout s'))
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
