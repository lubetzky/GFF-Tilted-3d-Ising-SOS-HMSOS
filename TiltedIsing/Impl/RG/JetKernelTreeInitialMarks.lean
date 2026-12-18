-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeMarkedFamily
import Mathlib.Tactic

/-!
# Initial endpoint marks in the reduced kernel family 

A mark records one occurrence of the initial endpoint. The norms are
summed before signs and before flavor words are combined downstream.
The majorant is the derivative of the pre-absorption equality recursion,
with the absorbed solution used only to transfer numerical value bounds.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The positive local plus irrelevant input family at an absolute scale. -/
@[expose] noncomputable def jetKernelTreePositiveInputFamily
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p) (h : ℕ) :
    JetKernelTreeLocalIndex ⊕ JetKernelTreePositiveIndex G I₀ h → JetKernel p :=
  jetKernelTreeInputFamily (infraredScale D h) (H.localCoefficients h)
    (jetKernelTreePositiveFamily G D H K₀ h)

/-- The magnitude controls each local leaf separately, including all
seven coordinates and their actual endpoint kernels. -/
theorem jetKernelTreeInputFamily_sum_normAt_le_of_magnitude
    {p : Fin 2 → ℝ × ℝ} {I : Type*} (K : I → JetKernel p)
    (κ ρ s ε : ℝ) (hs : 0 < s) (hε : 0 ≤ ε) (l : JetLocalCoefficients)
    (hloc : (l.magnitude : ℝ) ≤ ε) :
    (∑' t, (jetKernelTreeInputFamily s l K t).normAt κ ρ s) ≤
      ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ε) + ∑' t, (K t).normAt κ ρ s := by
  have hl := hloc
  have hnu (w : Fin 2) : ‖l.nu w‖ ≤ ε := by
    have ht := Finset.le_sup (s := Finset.univ)
      (f := fun w : Fin 2 => ‖l.nu w‖₊) (Finset.mem_univ w)
    exact (show ‖l.nu w‖ ≤
      (l.magnitude : ℝ) by
        exact_mod_cast ht.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl
  have hv (w a : Fin 2) : ‖l.slope w a‖ ≤ ε := by
    have ht := Finset.le_sup (s := Finset.univ)
      (f := fun wa : Fin 2 × Fin 2 => ‖l.slope wa.1 wa.2‖₊)
      (Finset.mem_univ (w,a))
    exact (show ‖l.slope w a‖ ≤
      (l.magnitude : ℝ) by
        exact_mod_cast ht.trans ((le_max_right _ _).trans (le_max_left _ _))).trans hl
  have hq : ‖l.quartic‖ ≤ ε := by
    apply le_trans _ hl
    exact_mod_cast le_max_right
      (max (Finset.univ.sup (fun w : Fin 2 => ‖l.nu w‖₊))
        (Finset.univ.sup (fun wa : Fin 2 × Fin 2 =>
          ‖l.slope wa.1 wa.2‖₊)))
      ‖l.quartic‖₊
  exact jetKernelTreeInputFamily_sum_normAt_le s l K κ ρ ε hs hε hnu hv hq

/-- The initial endpoint family, with one occurrence distinguished in
every tree. Each signed term uses the original contraction operators. -/
@[expose] noncomputable def jetKernelTreeInitialMarkedFamily
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) {I₀ : Type} (K₀ : I₀ → JetKernel p) (h : ℕ) :=
  jetKernelTreeMarkedFamily G D H (jetKernelTreePositiveInputFamily G D H K₀) K₀ 0 h

set_option backward.isDefEq.respectTransparency false in
/-- The full positive sum of actual initial-marked tree kernels is
bounded by the derivative of the pre-absorption solution. It therefore
has the constant-one decay. This is a helper on the
reduced family, using precisely the established primitive estimates. -/
theorem jetKernelTreeInitialMarkedFamily_sum_normAt_le_tangent
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (G : JetKernelIntegration p) (D : InfraredShellData) (H : JetKernelPrescribedHistory)
    {I₀ : Type} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
    (j : ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
    (hinit : (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
      ENNReal.ofReal (3 * C.cS * δ))
    (hA : ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
      jetKernelOneStepSelfConstant ε (H.normalization h))
    (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
    (hreserve : ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
    (htrim : ∀ h ≤ j, ∀ K : JetKernel p,
      (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
        ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
    (hloc : ∀ h ≤ j, ((H.localCoefficients h).magnitude : ℝ) ≤ ε)
    (hsmall : ∀ h ≤ j, (C.c₁ / C.cΓ) *
      (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1) :
    ∀ h ≤ j + 1,
      (∑' t, (jetKernelTreeInitialMarkedFamily G D H K₀ h t).normAt C.κ C.ρ
        (infraredScale D h)) ≤ ENNReal.ofReal
          (jetKernelTreeInitialTangent
            (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
              (Real.sqrt C.cΓ / C.ρ) ^ 2)
            (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h *
              (3 * C.cS * δ)) := by
  let a := jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
    (Real.sqrt C.cΓ / C.ρ) ^ 2
  let b := C.cR * (C.c₁ / C.cΓ)
  have hcR : 0 ≤ C.cR := by dsimp [JetFlowConstants.cR]; positivity [C.cS_pos, C.mom₁_pos]
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  have ha : 0 ≤ a := add_nonneg (Real.rpow_nonneg (by norm_num) _) (by positivity)
  have hb : 0 ≤ b := by dsimp [b]; positivity [C.c₁_pos, C.cΓ_pos]
  have hL : 0 ≤ C.CLoc * ε := by
    dsimp [JetFlowConstants.CLoc]; positivity [hδ.trans hδε]
  have hA₀ : 0 ≤ 3 * C.cS * δ := by positivity [C.cS_pos]
  have ht : ∀ h, 0 ≤ jetKernelTreeInitialTangent a b (C.CLoc * ε) (3 * C.cS * δ) h := by
    intro h
    induction h with
    | zero => norm_num [jetKernelTreeInitialTangent]
    | succ h ih =>
      change 0 ≤ (a + 4 * b * (C.CLoc * ε +
        jetKernelTreeUnabsorbedMajorant a b (C.CLoc * ε) (3 * C.cS * δ) h)) * _
      have hu := jetKernelTreeUnabsorbedMajorant_nonneg a b (C.CLoc * ε) (3 * C.cS * δ) ha hb hA₀ h
      positivity
  have hmass := jetKernelTreePositiveFamily_sum_normAt_le_preabsorption C G D H K₀ hK₀
    j ε δ hδ hδε hε hinit hA hζ hreserve htrim hloc hsmall
  let x := fun h => C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h
  let u := fun h => jetKernelTreeInitialTangent a b (C.CLoc * ε) (3 * C.cS * δ) h *
    (3 * C.cS * δ)
  have hinput (n : ℕ) (hn : n < j + 1) :
      (∑' i, (jetKernelTreePositiveInputFamily G D H K₀ n i).normAt C.κ C.ρ
        (infraredScale D n)) ≤ ENNReal.ofReal (x n) := by
    have hh := jetKernelTreeInputFamily_sum_normAt_le_of_magnitude
      (jetKernelTreePositiveFamily G D H K₀ n) C.κ C.ρ (infraredScale D n) ε
      (div_pos D.dStar.property (by positivity)) (hδ.trans hδε)
      (H.localCoefficients n) (hloc n (by omega))
    exact hh.trans ((add_le_add le_rfl (hmass n (by omega))).trans_eq
      (ENNReal.ofReal_add hL (jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ n)).symm)
  have hbound := jetKernelTreeMarkedFamily_sum_normAt_le_subsolution G D H
    (jetKernelTreePositiveInputFamily G D H K₀) K₀ 0 (j + 1)
    C.κ C.ρ C.c₁ C.cΓ jetKernelOneStepSelfConstant ε C.cR x u
    C.κ_pos.le (by linarith [C.rho_ge_one])
    (hε.trans (C.epsilon_le.trans (min_le_left _ _))) hcR hCs
    (fun n => mul_nonneg (ht n) hA₀) hK₀
    (by simpa only [u, jetKernelTreeInitialTangent, one_mul] using hinit)
    (fun n _ => by simpa only [Nat.zero_add, Nat.add_zero, x] using
      (add_nonneg hL (jetKernelTreePreabsorptionMajorant_nonneg C ε δ hδ n)))
    (fun n hn => hinput (n + 0) (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hA n (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hζ n (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hreserve n (by omega))
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using htrim n (by omega))
    (div_nonneg C.c₁_pos.le C.cΓ_pos.le)
    (fun n hn => by simpa only [Nat.zero_add, Nat.add_zero, x] using hsmall n (by omega))
    (fun n _ => by
      dsimp only [u, x, jetKernelTreePreabsorptionMajorant]
      rw [jetKernelTreeInitialTangent]
      dsimp [a, b]
      ring_nf
      rfl)
  simpa only [Nat.zero_add, Nat.add_zero, u, a, b, jetKernelTreeInitialMarkedFamily] using hbound

end TiltedIsing.Impl.RG

/-!
## Verbatim helper statements

### `jetKernelTreeInputFamily_sum_normAt_le_of_magnitude`

```lean
theorem jetKernelTreeInputFamily_sum_normAt_le_of_magnitude
 {p: Fin 2 → ℝ × ℝ} {I: Type*} (K: I → JetKernel p)
 (κ ρ s ε : ℝ) (hs: 0 < s) (hε : 0 ≤ ε) (l: JetLocalCoefficients)
 (hloc: (l.magnitude: ℝ) ≤ ε):
 (∑' t, (jetKernelTreeInputFamily s l K t).normAt κ ρ s) ≤
 ENNReal.ofReal ((6 * ρ ^ 2 + ρ ^ 4) * ε) + ∑' t, (K t).normAt κ ρ s
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
Role: an internal helper.

### `jetKernelTreeInitialMarkedFamily_sum_normAt_le_tangent`

```lean
theorem jetKernelTreeInitialMarkedFamily_sum_normAt_le_tangent
 {p: Fin 2 → ℝ × ℝ} (C: JetFlowConstants)
 (G: JetKernelIntegration p) (D: InfraredShellData) (H: JetKernelPrescribedHistory)
 {I₀ : Type} (K₀ : I₀ → JetKernel p) (hK₀ : ∀ i, (K₀ i).IsIrrelevant)
 (j: ℕ) (ε δ : ℝ) (hδ : 0 ≤ δ) (hδε : δ ≤ ε) (hε : ε ≤ C.ε₀)
 (hinit: (∑' i, (K₀ i).normAt C.κ C.ρ (infraredScale D 0)) ≤
 ENNReal.ofReal (3 * C.cS * δ))
 (hA: ∀ h ≤ j, G.OneStepEstimate h C.κ C.ρ (infraredScale D h) C.c₁ C.cΓ
 jetKernelOneStepSelfConstant ε (H.normalization h))
 (hζ : ∀ h ≤ j, ‖H.normalization h - 1‖ ≤ ε)
 (hreserve: ∀ h ≤ j, (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) +
 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1)
 (htrim: ∀ h ≤ j, ∀ K: JetKernel p,
 (K.trim D (h + 1)).normAt C.κ C.ρ (infraredScale D h / 2) ≤
 ENNReal.ofReal C.cR * K.pretrimNorm C.κ C.ρ (infraredScale D h))
 (hloc: ∀ h ≤ j, ((H.localCoefficients h).magnitude: ℝ) ≤ ε)
 (hsmall: ∀ h ≤ j, (C.c₁ / C.cΓ) *
 (C.CLoc * ε + jetKernelTreePreabsorptionMajorant C ε δ h) ≤ 1):
 ∀ h ≤ j + 1,
 (∑' t, (jetKernelTreeInitialMarkedFamily G D H K₀ h t).normAt C.κ C.ρ
 (infraredScale D h)) ≤ ENNReal.ofReal
 (jetKernelTreeInitialTangent
 (jetFlowCarryDecay + 4 * C.cR * jetKernelOneStepSelfConstant *
 (Real.sqrt C.cΓ / C.ρ) ^ 2)
 (C.cR * (C.c₁ / C.cΓ)) (C.CLoc * ε) (3 * C.cS * δ) h *
 (3 * C.cS * δ))
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
