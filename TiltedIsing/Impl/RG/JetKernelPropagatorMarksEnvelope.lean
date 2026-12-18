-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorNorm
import Mathlib.Tactic

/-!
# A common datum majorant for a propagator pencil

The proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. The envelope uses only the
input masses and the doubled Gram and line constants. In particular,
it does not depend on theta or on a chosen Gram representation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The actual BBF assignment count and field costs, with the complete
factorial normalization, before summing any selections or colors. -/
@[expose] noncomputable def jetPropagatorMarkDatumEnvelope {s : ℕ}
    (f e : Fin s → ℕ) (mass : Fin s → ℝ) (a τ lam : ℝ) : ℝ :=
  (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
    (∏ i, a ^ (e i) * τ ^ (f i - e i)) * ∏ i, mass i

/-- Every primitive datum obeys the same envelope, independently of
its Gram realization. For a propagator pencil the inputs stay fixed. -/
theorem jetPropagatorMarkDatumEnvelope_bound
    {L X H : Type*} [AddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : ℕ} [Nonempty (Fin s)] (f e : Fin s → ℕ) (mass : Fin s → ℝ)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (D : JetKernelOneStepNormData L X H f e mass lam) :
    D.norm a τ ≤ jetPropagatorMarkDatumEnvelope f e mass a τ lam :=
  D.norm_le a τ ha hτ hlam

/-- Sum the common envelope over the disjoint color sectors and all
retained selections in a fixed complete degree. -/
theorem jetPropagatorMarkDatumEnvelope_degree_sum_le {s : ℕ} [Nonempty (Fin s)]
    (f : Fin s → ℕ) (E : Finset (Fin s → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (mass : Fin s → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
    [hB : ∀ e S, Fintype (B e S)]
    (sectorMass : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin s → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sectorMass e S b i) ≤ ∏ i, mass i) :
    (∑ e, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope f e.val (sectorMass e S b) a τ lam) ≤
      jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i := by
  have hcolor (e : {e // e ∈ E}) (S : JetKernelOneStepSelections f e.val) :
      (∑ b, jetPropagatorMarkDatumEnvelope f e.val (sectorMass e S b) a τ lam) ≤
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, a ^ (e.val i) * τ ^ (f i - e.val i)) * ∏ i, mass i := by
    unfold jetPropagatorMarkDatumEnvelope
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hpartition e S) (by positivity)

  have hsel (e : {e // e ∈ E}) :
      (∑ S, ∑ b, jetPropagatorMarkDatumEnvelope f e.val (sectorMass e S b) a τ lam) ≤
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := by
    apply (Finset.sum_le_sum (fun S _ => hcolor e S)).trans_eq
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      jetKernelOneStepSelections_card, Nat.cast_prod, Finset.prod_mul_distrib]
    ring
  calc
    _ ≤ ∑ e : {e // e ∈ E},
        (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e.val i)) : ℝ) *
          (∏ i, ((f i).choose (e.val i) : ℝ) * a ^ (e.val i) * τ ^ (f i - e.val i)) *
          ∏ i, mass i := Finset.sum_le_sum (fun e _ => hsel e)
    _ = (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
        (∑ e ∈ E,
          (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
            ∏ i, ((f i).choose (e i) : ℝ) * a ^ (e i) * τ ^ (f i - e i)) *
          ∏ i, mass i := by
      rw [← Finset.sum_coe_sort E]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ ≤ _ := by
      unfold jetKernelOneStepCountedBranching
      apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg (fun i _ => hmass i))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun e _ _ => by positivity)

/-- The common, theta-independent envelope is summable over every
complete input degree as well as all finite selections and colors.
This supplies a normal majorant, rather than pointwise convergence. -/
theorem jetPropagatorMarkDatumEnvelope_summable {s : ℕ} [Nonempty (Fin s)]
    (hs : 2 ≤ s) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    (E : (Fin s → ℕ) → Finset (Fin s → ℕ))
    (hE : ∀ f, E f ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (B : (f : Fin s → ℕ) → (e : {e // e ∈ E f}) →
      JetKernelOneStepSelections f e.val → Type*)
    [hB : ∀ f e S, Fintype (B f e S)]
    (mass : (f : Fin s → ℕ) → (e : {e // e ∈ E f}) →
      (S : JetKernelOneStepSelections f e.val) → B f e S → Fin s → ℝ)
    (hmass : ∀ f e S b i, 0 ≤ mass f e S b i)
    (hpartition : ∀ f e S, (∑ b, ∏ i, mass f e S b i) ≤ ∏ i, A i (f i)) :
    Summable (fun f => ∑ e, ∑ S, ∑ b,
      jetPropagatorMarkDatumEnvelope f e.val (mass f e S b) a τ lam) ∧
    (∑' f, ∑ e, ∑ S, ∑ b,
      jetPropagatorMarkDatumEnvelope f e.val (mass f e S b) a τ lam) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ∑' f, A i f := by
  have hc := jetKernelOneStep_counted_branching_norm hs a τ lam ha hτ hlam hreserve A hA hAs
  have hp f := jetPropagatorMarkDatumEnvelope_degree_sum_le f (E f) (hE f)
    (fun i => A i (f i)) (fun i => hA i _) a τ lam ha hτ hlam
    (B f) (mass f) (hpartition f)
  have hn f : 0 ≤ ∑ e, ∑ S, ∑ b,
      jetPropagatorMarkDatumEnvelope f e.val (mass f e S b) a τ lam := by
    apply Finset.sum_nonneg
    intro e _
    apply Finset.sum_nonneg
    intro S _
    apply Finset.sum_nonneg
    intro b _
    unfold jetPropagatorMarkDatumEnvelope
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hmass f e S b i))
  have hout := hc.1.of_nonneg_of_le hn hp
  exact ⟨hout, (hout.tsum_le_tsum hp hc.1).trans hc.2⟩

/-- The common envelope with the concrete norm's shifted degree index.
All degree and color sums are taken before specializing to a shell. -/
theorem jetPropagatorMarkDatumEnvelope_shifted_summable {s : ℕ} [Nonempty (Fin s)]
    (hs : 2 ≤ s) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i d, 0 ≤ A i d) (hAs : ∀ i, Summable (A i))
    (E : (Fin s → ℕ) → Finset (Fin s → ℕ))
    (hE : ∀ d, E d ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)))
    (B : (d : Fin s → ℕ) → (e : {e // e ∈ E d}) →
      JetKernelOneStepSelections (fun i => d i + 2) e.val → Type*)
    [hB : ∀ d e S, Fintype (B d e S)]
    (mass : (d : Fin s → ℕ) → (e : {e // e ∈ E d}) →
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) → B d e S → Fin s → ℝ)
    (hmass : ∀ d e S b i, 0 ≤ mass d e S b i)
    (hpartition : ∀ d e S, (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, A i (d i)) :
    let u := fun d => ∑ e, ∑ S, ∑ b,
      jetPropagatorMarkDatumEnvelope (fun i => d i + 2) e.val (mass d e S b) a τ lam
    (∀ d, 0 ≤ u d) ∧ Summable u ∧ (∑' d, u d) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ∑' d, A i d := by
  dsimp only
  let C := 4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hprod := jetKernelOneStep_dependent_product_rows A (fun i => ∑' d, A i d)
    hA hAs (fun _ => le_rfl)
  let u := fun d => ∑ e, ∑ S, ∑ b,
    jetPropagatorMarkDatumEnvelope (fun i => d i + 2) e.val (mass d e S b) a τ lam
  have hn d : 0 ≤ u d := by
    apply Finset.sum_nonneg
    intro e _
    apply Finset.sum_nonneg
    intro S _
    apply Finset.sum_nonneg
    intro b _
    unfold jetPropagatorMarkDatumEnvelope
    exact mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hmass d e S b i))
  have hp d : u d ≤ C * ∏ i, A i (d i) := by
    apply (jetPropagatorMarkDatumEnvelope_degree_sum_le (fun i => d i + 2)
      (E d) (hE d) (fun i => A i (d i)) (fun i => hA i _) a τ lam ha hτ hlam
      (B d) (mass d) (hpartition d)).trans
    exact mul_le_mul_of_nonneg_right
      (jetKernelOneStep_counted_branching_reserve (fun i => d i + 2) hs a τ lam ha hτ hlam hreserve)
      (Finset.prod_nonneg (fun i _ => hA i _))
  have hmajor := hprod.1.mul_left C
  have hout := hmajor.of_nonneg_of_le hn hp
  refine ⟨hn, hout, (hout.tsum_le_tsum hp hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hprod.2 hC

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetPropagatorMarkDatumEnvelope_bound`

```lean
theorem jetPropagatorMarkDatumEnvelope_bound
    {L X H : Type*} [AddCommGroup X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : ℕ} [Nonempty (Fin s)] (f e : Fin s → ℕ) (mass : Fin s → ℝ)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (D : JetKernelOneStepNormData L X H f e mass lam) :
    D.norm a τ ≤ jetPropagatorMarkDatumEnvelope f e mass a τ lam
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkDatumEnvelope_degree_sum_le`

```lean
theorem jetPropagatorMarkDatumEnvelope_degree_sum_le {s : ℕ} [Nonempty (Fin s)]
    (f : Fin s → ℕ) (E : Finset (Fin s → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (mass : Fin s → ℝ) (hmass : ∀ i, 0 ≤ mass i)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (B : (e : {e // e ∈ E}) → JetKernelOneStepSelections f e.val → Type*)
    [hB : ∀ e S, Fintype (B e S)]
    (sectorMass : (e : {e // e ∈ E}) → (S : JetKernelOneStepSelections f e.val) →
      B e S → Fin s → ℝ)
    (hpartition : ∀ e S, (∑ b, ∏ i, sectorMass e S b i) ≤ ∏ i, mass i) :
    (∑ e, ∑ S, ∑ b, jetPropagatorMarkDatumEnvelope f e.val (sectorMass e S b) a τ lam) ≤
      jetKernelOneStepCountedBranching f a τ lam * ∏ i, mass i
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetPropagatorMarkDatumEnvelope_summable`

```lean
theorem jetPropagatorMarkDatumEnvelope_summable {s : ℕ} [Nonempty (Fin s)]
    (hs : 2 ≤ s) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1)
    (A : Fin s → ℕ → ℝ) (hA : ∀ i f, 0 ≤ A i f) (hAs : ∀ i, Summable (A i))
    (E : (Fin s → ℕ) → Finset (Fin s → ℕ))
    (hE : ∀ f, E f ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (B : (f : Fin s → ℕ) → (e : {e // e ∈ E f}) →
      JetKernelOneStepSelections f e.val → Type*)
    [hB : ∀ f e S, Fintype (B f e S)]
    (mass : (f : Fin s → ℕ) → (e : {e // e ∈ E f}) →
      (S : JetKernelOneStepSelections f e.val) → B f e S → Fin s → ℝ)
    (hmass : ∀ f e S b i, 0 ≤ mass f e S b i)
    (hpartition : ∀ f e S, (∑ b, ∏ i, mass f e S b i) ≤ ∏ i, A i (f i)) :
    Summable (fun f => ∑ e, ∑ S, ∑ b,
      jetPropagatorMarkDatumEnvelope f e.val (mass f e S b) a τ lam) ∧
    (∑' f, ∑ e, ∑ S, ∑ b,
      jetPropagatorMarkDatumEnvelope f e.val (mass f e S b) a τ lam) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        ∏ i, ∑' f, A i f
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/

/-!
## Verbatim helper statements

### `jetPropagatorMarkDatumEnvelope_shifted_summable`

```lean
theorem jetPropagatorMarkDatumEnvelope_shifted_summable {s: ℕ} [Nonempty (Fin s)]
 (hs: 2 ≤ s) (a τ lam: ℝ) (ha: 0 ≤ a) (hτ : 0 ≤ τ) (hlam: 0 ≤ lam)
 (hreserve: a + 4 * τ ≤ 1)
 (A: Fin s → ℕ → ℝ) (hA: ∀ i d, 0 ≤ A i d) (hAs: ∀ i, Summable (A i))
 (E: (Fin s → ℕ) → Finset (Fin s → ℕ))
 (hE: ∀ d, E d ⊆ Fintype.piFinset (fun i => Finset.range (d i + 2 + 1)))
 (B: (d: Fin s → ℕ) → (e: {e // e ∈ E d}) →
 JetKernelOneStepSelections (fun i => d i + 2) e.val → Type*)
 [hB: ∀ d e S, Fintype (B d e S)]
 (mass: (d: Fin s → ℕ) → (e: {e // e ∈ E d}) →
 (S: JetKernelOneStepSelections (fun i => d i + 2) e.val) → B d e S → Fin s → ℝ)
 (hmass: ∀ d e S b i, 0 ≤ mass d e S b i)
 (hpartition: ∀ d e S, (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, A i (d i)):
 let u := fun d => ∑ e, ∑ S, ∑ b,
 jetPropagatorMarkDatumEnvelope (fun i => d i + 2) e.val (mass d e S b) a τ lam
 (∀ d, 0 ≤ u d) ∧ Summable u ∧ (∑' d, u d) ≤
 (4 / ((s: ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
 ∏ i, ∑' d, A i d
```

Quantifiers: the displayed type, instance, data and scale binders, in order.
Hypotheses: exactly the displayed proposition binders, including numerical domains.
Conclusion: the entire proposition after the final binder, including displayed lets.
Source mapping and constant scope: the declaration docstring and module source reference.
-/
