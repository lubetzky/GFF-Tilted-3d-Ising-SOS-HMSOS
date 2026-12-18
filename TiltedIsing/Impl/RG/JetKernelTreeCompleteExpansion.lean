-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeJointMajorant
import Mathlib.Tactic

/-!
# Signed Fubini from complete positive spatial data
 The complete spatial series
is sliced by an injective occurrence map at a fixed retained output.
Gram–Hadamard is applied to the entire cumulant before passing from
that positive series to the signed internal integrand.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Joint summability of the actual signed integrand follows from the
complete BBF majorant. In particular a norm estimate on an already
summed contraction is not used as a Fubini hypothesis. -/
theorem jetKernelTreeContraction_joint_summable_of_complete_majorant
    {L X H : Type*} [Zero X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ l, ‖B l‖ ≤ R)
    (I : Fin r → Type*)
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ) (pin : Fin n)
    (hfull : Summable (fun ty : ((i : Fin r) → I i) ×
        {y : Fin (q + q + n) → L × X // (y (Fin.natAdd (q + q) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g (fun i => K i (ty.1 i)) R weight ty.2.val))
    (α : Fin n → L) (x : Fin n → X) (hx : x pin = 0) (hw : 0 < weight α x) :
    Summable (fun tz : ((i : Fin r) → I i) × (Fin (q + q) → L × X) =>
      ‖jetKernelOneStepInputProduct a (fun i => K i (tz.1 i))
        (jetKernelOneStepOccurrences tz.2 α x) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g tz.2)‖) := by
  let E := fun (tz : ((i : Fin r) → I i) × (Fin (q + q) → L × X)) =>
    (tz.1, (⟨jetKernelOneStepOccurrences tz.2 α x,
      by simpa only [jetKernelOneStepOccurrences, Fin.append_right] using hx⟩ :
        {y : Fin (q + q + n) → L × X // (y (Fin.natAdd (q + q) pin)).2 = 0}))
  have hE : Function.Injective E := by
    intro t u he
    apply Prod.ext
    · exact congrArg (fun v : ((i : Fin r) → I i) ×
        {y : Fin (q + q + n) → L × X // (y (Fin.natAdd (q + q) pin)).2 = 0} => v.1) he
    · funext j
      have hh := congrArg (fun v => v.2.val (Fin.castAdd n j)) he
      simpa only [E, jetKernelOneStepOccurrences, Fin.append_left] using hh
  have hp : Summable (fun tz : ((i : Fin r) → I i) × (Fin (q + q) → L × X) =>
      weight α x * jetKernelOneStepKernelMajorant a g (fun i => K i (tz.1 i)) R α x tz.2) := by
    have hh := hfull.comp_injective hE
    simpa only [E, Function.comp_def, jetKernelOneStepCompleteMajorant_occurrences] using hh
  have hm : Summable (fun tz : ((i : Fin r) → I i) × (Fin (q + q) → L × X) =>
      jetKernelOneStepKernelMajorant a g (fun i => K i (tz.1 i)) R α x tz.2) :=
    (summable_mul_left_iff hw.ne').mp hp
  apply hm.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro tz
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left
    (jetKernelOneStep_cumulant_le_majorant a heven _
      (fun i => A (tz.2 (Fin.castAdd q i)))
      (fun j => B (tz.2 (Fin.natAdd q j))) R hR
      (fun _ _ => hg _ _) (fun _ => hA _) (fun _ => hB _)) (norm_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- The signed infinite vertex expansion, consuming the primitive
complete spatial series and the separate child coefficient series. -/
theorem jetKernelTreeContraction_map_tsum_of_complete_majorant
    {L X H : Type*} [Zero X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ l, ‖B l‖ ≤ R)
    (I : Fin r → Type*)
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ) (pin : Fin n)
    (hfull : Summable (fun ty : ((i : Fin r) → I i) ×
        {y : Fin (q + q + n) → L × X // (y (Fin.natAdd (q + q) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g (fun i => K i (ty.1 i)) R weight ty.2.val))
    (α : Fin n → L) (x : Fin n → X) (hx : x pin = 0) (hw : 0 < weight α x)
    (hchild : ∀ (z : Fin (q + q) → L × X) (i : Fin r),
      Summable (fun t => ‖K i t
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).2)‖)) :
    jetKernelOneStepContraction a g (fun i β y => ∑' t, K i t β y) α x =
      ∑' t : (i : Fin r) → I i,
        jetKernelOneStepContraction a g (fun i => K i (t i)) α x := by
  exact jetKernelTreeContraction_map_tsum_of_summable a g I K α x hchild
    (jetKernelTreeContraction_joint_summable_of_complete_majorant a heven g A B R hR
      hg hA hB I K weight pin hfull α x hx hw)

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreeContraction_joint_summable_of_complete_majorant`

```lean
theorem jetKernelTreeContraction_joint_summable_of_complete_majorant
    {L X H : Type*} [Zero X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ l, ‖B l‖ ≤ R)
    (I : Fin r → Type*)
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ) (pin : Fin n)
    (hfull : Summable (fun ty : ((i : Fin r) → I i) ×
        {y : Fin (q + q + n) → L × X // (y (Fin.natAdd (q + q) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g (fun i => K i (ty.1 i)) R weight ty.2.val))
    (α : Fin n → L) (x : Fin n → X) (hx : x pin = 0) (hw : 0 < weight α x) :
    Summable (fun tz : ((i : Fin r) → I i) × (Fin (q + q) → L × X) =>
      ‖jetKernelOneStepInputProduct a (fun i => K i (tz.1 i))
        (jetKernelOneStepOccurrences tz.2 α x) *
          renormalizedVertexCumulant a (jetKernelOneStepCovariance g tz.2)‖)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreeContraction_map_tsum_of_complete_majorant`

```lean
theorem jetKernelTreeContraction_map_tsum_of_complete_majorant
    {L X H : Type*} [Zero X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ) (A B : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ l, ‖B l‖ ≤ R)
    (I : Fin r → Type*)
    (K : (i : Fin r) → I i →
      (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ) (pin : Fin n)
    (hfull : Summable (fun ty : ((i : Fin r) → I i) ×
        {y : Fin (q + q + n) → L × X // (y (Fin.natAdd (q + q) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g (fun i => K i (ty.1 i)) R weight ty.2.val))
    (α : Fin n → L) (x : Fin n → X) (hx : x pin = 0) (hw : 0 < weight α x)
    (hchild : ∀ (z : Fin (q + q) → L × X) (i : Fin r),
      Summable (fun t => ‖K i t
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((a.words i).get j)).2)‖)) :
    jetKernelOneStepContraction a g (fun i β y => ∑' t, K i t β y) α x =
      ∑' t : (i : Fin r) → I i,
        jetKernelOneStepContraction a g (fun i => K i (t i)) α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
