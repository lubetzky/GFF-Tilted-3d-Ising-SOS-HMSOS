-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
public import TiltedIsing.Impl.RG.JetKernelTreeNormedAlgebra
import Mathlib.Tactic

/-! # Multilinearity of the actual canonical contractions

Theorem 5.17 [`thm:conditional-renormalized-trees`]. The input carrier includes local
endpoints and irrelevant kernels. Additivity follows from the proved
normal-family identity; scalar homogeneity retains all exterior signs.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Independent input scalars factor out of the full alternating kernel. -/
theorem JetKernel.oneStepColorContraction_smul_inputs
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → JetKernel p) (c : Fin r → ℂ) :
    JetKernel.oneStepColorContraction g r d (fun i => (K i).smul (c i)) =
      (JetKernel.oneStepColorContraction g r d K).smul (∏ i, c i) := by
  have hm : jetKernelOneStepMaskedInput d.family d.mask (fun i => (K i).smul (c i)) =
      fun i a x => c i * jetKernelOneStepMaskedInput d.family d.mask K i a x := by
    funext i a x
    simp only [jetKernelOneStepMaskedInput, JetKernel.smul]
    split_ifs <;> simp
  apply JetKernel.ext_value
  funext n a x
  by_cases hn : n = d.external
  · subst n
    change _ = (∏ i, c i) * _
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value]
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    simp_rw [hm, jetKernelOneStepNormalizedContraction,
      jetKernelOneStepContraction_smul_inputs]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    ring
  · dsimp only [JetKernelOneStepColorDatum.external] at hn
    simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, dite_eq_right hn, JetKernel.smul, mul_zero]

/-- A normal-family identity implies single-slot additivity on finite inputs. -/
theorem jetKernel_vertex_update_add_of_tsum
    {p : Fin 2 → ℝ × ℝ} {κ ρ s : ℝ} {r : ℕ}
    (f : (Fin (r + 1) → JetKernel p) → JetKernel p)
    (hmap : ∀ (I : Fin (r + 1) → Type) (L : (k : Fin (r + 1)) → I k → JetKernel p),
      (∀ k, (∑' t, (L k t).normAt κ ρ s) < ⊤) →
      f (fun k => JetKernel.tsum (L k)) =
        JetKernel.tsum (fun t : (k : Fin (r + 1)) → I k => f (fun k => L k (t k))))
    (K : Fin (r + 1) → JetKernel p) (i : Fin (r + 1)) (X Y : JetKernel p)
    (hK : ∀ k, (K k).FiniteAt κ ρ s) (hX : X.FiniteAt κ ρ s)
    (hY : Y.FiniteAt κ ρ s) :
    f (Function.update K i (X.add Y)) =
      (f (Function.update K i X)).add (f (Function.update K i Y)) := by
  let I := fun k : Fin (r + 1) => {b : Bool // b = false ∨ k = i}
  let L : (k : Fin (r + 1)) → I k → JetKernel p :=
    fun k b => if k = i then (if b.val then Y else X) else K k
  have hf : ∀ k, (∑' t, (L k t).normAt κ ρ s) < ⊤ := by
    intro k
    rw [tsum_fintype]
    apply ENNReal.sum_lt_top.mpr
    intro b _
    dsimp [L]
    split_ifs
    · exact hY
    · exact hX
    · exact hK k
  have hsum : (fun k => JetKernel.tsum (L k)) = Function.update K i (X.add Y) := by
    funext k
    apply JetKernel.ext_value
    funext n a x
    change (∑' b : I k, (L k b).value n a x) = _
    rw [tsum_fintype]
    change (∑ b : {b : Bool // b = false ∨ k = i},
      (if k = i then (if b.val then Y else X) else K k).value n a x) = _
    rw [← Finset.sum_subtype (Finset.univ.filter (fun b : Bool => b = false ∨ k = i))
      (by simp) (fun b => (if k = i then (if b then Y else X) else K k).value n a x)]
    by_cases hk : k = i
    · subst k
      simp [JetKernel.add, Fintype.sum_bool, add_comm]
    · simp [hk, Fintype.univ_bool, Finset.filter_insert, Finset.filter_singleton]
  let e : Bool ≃ ((k : Fin (r + 1)) → I k) :=
    { toFun := fun b k => ⟨if k = i then b else false, by by_cases h : k = i <;> simp [h]⟩
      invFun := fun t => (t i).val
      left_inv := fun b => by simp
      right_inv := fun t => by
        funext k
        apply Subtype.ext
        by_cases hk : k = i
        · subst k; simp
        · have ht : (t k).val = false := (t k).property.resolve_right hk
          simp [hk, ht] }
  have he (b : Bool) : (fun k => L k (e b k)) =
      Function.update K i (if b then Y else X) := by
    funext k
    by_cases hk : k = i
    · subst k; simp [L, e]
    · simp [L, hk, Function.update_of_ne hk]
  have ht := hmap I L hf
  rw [hsum] at ht
  apply JetKernel.ext_value
  funext n a x
  have ht' := congrArg (fun K : JetKernel p => K.value n a x) ht
  change _ = ∑' t : (k : Fin (r + 1)) → I k, (f (fun k => L k (t k))).value n a x at ht'
  rw [← e.tsum_eq] at ht'
  simp_rw [he] at ht'
  change _ = _ + _
  simpa only [tsum_fintype, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true,
    add_comm] using ht'

/-- Additivity of the concrete signed vertex follows from its normal-family law. -/
theorem JetKernelTreeShellControl.vertex_update_add
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → JetKernel p) (i : Fin (r + 1)) (X Y : JetKernel p)
    (hK : ∀ k, (K k).FiniteAt κ ρ s) (hX : X.FiniteAt κ ρ s)
    (hY : Y.FiniteAt κ ρ s) :
    JetKernel.oneStepColorContraction g (r + 1) d (Function.update K i (X.add Y)) =
      (JetKernel.oneStepColorContraction g (r + 1) d (Function.update K i X)).add
        (JetKernel.oneStepColorContraction g (r + 1) d (Function.update K i Y)) :=
  jetKernel_vertex_update_add_of_tsum _ (fun I L hL => S.vertex_tsum ρ hρ d I L hL)
    K i X Y hK hX hY

/-- Every finite-norm kernel, including all local endpoints, is an input. -/
@[expose] def jetKernelFiniteInputSubmodule (p : Fin 2 → ℝ × ℝ)
    (κ ρ s : ℝ) (hs : 0 ≤ s) : Submodule ℂ (JetKernel p) where
  carrier := {K | K.FiniteAt κ ρ s}
  zero_mem' := by change (JetKernel.zero p).normAt κ ρ s < ⊤; rw [JetKernel.zero_normAt]; simp
  add_mem' := fun hK hL => hK.add hL hs
  smul_mem' := fun c _ hK => hK.smul c

/-- Scalar multiplication in one slot is exact even before summability. -/
theorem JetKernel.oneStepColorContraction_update_smul
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (i : Fin r) (c : ℂ) (X : JetKernel p) :
    JetKernel.oneStepColorContraction g r d (Function.update K i (X.smul c)) =
      (JetKernel.oneStepColorContraction g r d (Function.update K i X)).smul c := by
  have he : (fun k => ((Function.update K i X) k).smul
      ((Function.update (fun _ => (1 : ℂ)) i c) k)) =
      Function.update K i (X.smul c) := by
    funext k
    by_cases hk : k = i
    · subst k; simp
    · simp [hk, JetKernel.oneStep_smul_one]
  have ht := JetKernel.oneStepColorContraction_smul_inputs g d
    (Function.update K i X) (Function.update (fun _ => (1 : ℂ)) i c)
  simpa [he, Finset.prod_update_of_mem] using ht

/-- Restrict proved slotwise linear laws to a submodule of finite inputs. -/
@[expose] noncomputable def jetKernelMultilinear_of_update
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (U : Submodule ℂ (JetKernel p))
    (f : (Fin r → JetKernel p) → JetKernel p)
    (hadd : ∀ K i X Y, (∀ k, K k ∈ U) → X ∈ U → Y ∈ U →
      f (Function.update K i (X + Y)) = f (Function.update K i X) + f (Function.update K i Y))
    (hsmul : ∀ K i (c : ℂ) X, f (Function.update K i (c • X)) = c • f (Function.update K i X)) :
    MultilinearMap ℂ (fun _ : Fin r => ↥U) (JetKernel p) where
  toFun K := f (fun i => (K i).val)
  map_update_add' K i X Y := by
    rename_i instDec
    cases Subsingleton.elim instDec (instDecidableEqFin r)
    have hu (Z : ↥U) : (fun k => ((Function.update K i Z) k).val) =
        Function.update (fun k => (K k).val) i Z.val := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    simp_rw [hu]
    simpa only [Function.update, Submodule.coe_add] using
      hadd (fun k => (K k).val) i X.val Y.val (fun k => (K k).property) X.property Y.property
  map_update_smul' K i c X := by
    rename_i instDec
    cases Subsingleton.elim instDec (instDecidableEqFin r)
    have hu (Z : ↥U) : (fun k => ((Function.update K i Z) k).val) =
        Function.update (fun k => (K k).val) i Z.val := by
      funext k
      by_cases hk : k = i <;> simp [hk]
    simp_rw [hu]
    simpa only [Function.update, Submodule.coe_smul] using
      hsmul (fun k => (K k).val) i c X.val

/-- The actual signed operator is multilinear on all finite inputs.
No contraction law or estimate is assumed as a field of the carrier. -/
@[expose] noncomputable def JetKernelTreeShellControl.vertexMultilinear
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) :
    MultilinearMap ℂ (fun _ : Fin (r + 1) =>
      ↥(jetKernelFiniteInputSubmodule p κ ρ s S.scale_pos.le)) (JetKernel p) :=
  jetKernelMultilinear_of_update (jetKernelFiniteInputSubmodule p κ ρ s S.scale_pos.le)
    (JetKernel.oneStepColorContraction g (r + 1) d)
    (fun K i X Y hK hX hY => S.vertex_update_add ρ hρ d K i X Y hK hX hY)
    (fun K i c X => JetKernel.oneStepColorContraction_update_smul g d K i c X)

end TiltedIsing.Impl.RG

/-!
## Verbatim internal statements

These are internal proof ingredients for Theorem 5.17 [`thm:conditional-renormalized-trees`].
No source-node declaration is asserted. Module-level variables above supply
the ambient carriers and parameters in their displayed order.

### `JetKernel.oneStepColorContraction_smul_inputs`

```lean
theorem JetKernel.oneStepColorContraction_smul_inputs
 {p: Fin 2 → ℝ × ℝ} (g: JetKernelOneStepPairingData p)
 {r: ℕ} (d: JetKernelOneStepColorDatum r)
 (K: Fin r → JetKernel p) (c: Fin r → ℂ):
 JetKernel.oneStepColorContraction g r d (fun i => (K i).smul (c i)) =
 (JetKernel.oneStepColorContraction g r d K).smul (∏ i, c i)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernel_vertex_update_add_of_tsum`

```lean
theorem jetKernel_vertex_update_add_of_tsum
 {p: Fin 2 → ℝ × ℝ} {κ ρ s: ℝ} {r: ℕ}
 (f: (Fin (r + 1) → JetKernel p) → JetKernel p)
 (hmap: ∀ (I: Fin (r + 1) → Type) (L: (k: Fin (r + 1)) → I k → JetKernel p),
 (∀ k, (∑' t, (L k t).normAt κ ρ s) < ⊤) →
 f (fun k => JetKernel.tsum (L k)) =
 JetKernel.tsum (fun t: (k: Fin (r + 1)) → I k => f (fun k => L k (t k))))
 (K: Fin (r + 1) → JetKernel p) (i: Fin (r + 1)) (X Y: JetKernel p)
 (hK: ∀ k, (K k).FiniteAt κ ρ s) (hX: X.FiniteAt κ ρ s)
 (hY: Y.FiniteAt κ ρ s):
 f (Function.update K i (X.add Y)) =
 (f (Function.update K i X)).add (f (Function.update K i Y))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertex_update_add`

```lean
theorem JetKernelTreeShellControl.vertex_update_add
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
 {r: ℕ} (d: JetKernelOneStepColorDatum (r + 1))
 (K: Fin (r + 1) → JetKernel p) (i: Fin (r + 1)) (X Y: JetKernel p)
 (hK: ∀ k, (K k).FiniteAt κ ρ s) (hX: X.FiniteAt κ ρ s)
 (hY: Y.FiniteAt κ ρ s):
 JetKernel.oneStepColorContraction g (r + 1) d (Function.update K i (X.add Y)) =
 (JetKernel.oneStepColorContraction g (r + 1) d (Function.update K i X)).add
 (JetKernel.oneStepColorContraction g (r + 1) d (Function.update K i Y))
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelFiniteInputSubmodule`

```lean
@[expose] def jetKernelFiniteInputSubmodule (p: Fin 2 → ℝ × ℝ)
 (κ ρ s: ℝ) (hs: 0 ≤ s): Submodule ℂ (JetKernel p)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernel.oneStepColorContraction_update_smul`

```lean
theorem JetKernel.oneStepColorContraction_update_smul
 {p: Fin 2 → ℝ × ℝ} (g: JetKernelOneStepPairingData p)
 {r: ℕ} (d: JetKernelOneStepColorDatum r) (K: Fin r → JetKernel p)
 (i: Fin r) (c: ℂ) (X: JetKernel p):
 JetKernel.oneStepColorContraction g r d (Function.update K i (X.smul c)) =
 (JetKernel.oneStepColorContraction g r d (Function.update K i X)).smul c
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `jetKernelMultilinear_of_update`

```lean
@[expose] noncomputable def jetKernelMultilinear_of_update
 {p: Fin 2 → ℝ × ℝ} {r: ℕ} (U: Submodule ℂ (JetKernel p))
 (f: (Fin r → JetKernel p) → JetKernel p)
 (hadd: ∀ K i X Y, (∀ k, K k ∈ U) → X ∈ U → Y ∈ U →
 f (Function.update K i (X + Y)) = f (Function.update K i X) + f (Function.update K i Y))
 (hsmul: ∀ K i (c: ℂ) X, f (Function.update K i (c • X)) = c • f (Function.update K i X)):
 MultilinearMap ℂ (fun _ : Fin r => ↥U) (JetKernel p)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

### `JetKernelTreeShellControl.vertexMultilinear`

```lean
@[expose] noncomputable def JetKernelTreeShellControl.vertexMultilinear
 {p: Fin 2 → ℝ × ℝ} {g: JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
 (S: JetKernelTreeShellControl g κ s c₁ cΓ) (ρ : ℝ) (hρ : 0 < ρ)
 {r: ℕ} (d: JetKernelOneStepColorDatum (r + 1)):
 MultilinearMap ℂ (fun _ : Fin (r + 1) =>
 ↥(jetKernelFiniteInputSubmodule p κ ρ s S.scale_pos.le)) (JetKernel p)
```

Quantifiers: the displayed binders and the module-level variables used by the statement, in order.
Carriers: the complete finite input space and complete irrelevant output chart wherever present.
Hypotheses: precisely the displayed positivity, normalization, reserve, summability and small-activity clauses.
Proof ingredients: pretrim and trimming bounds in helpers are proved dependencies to instantiate, not source hypotheses.
Conclusion: the entire type following the last binder colon.

-/
