-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgRawKernelEnvelope
public import TiltedIsing.Impl.RG.JetKernelOneStepMaskedContraction

/-!
# The raw one-step bound composed with the spatial bound; the actual jet carrier

`CoefficientRgRawKernelEnvelope.lean` bounds the UNPINNED total of the complete one-step
majorant of a contraction with one raw (source-localized, not translation-invariant) input by the
PINNED sum of the majorant of the envelope inputs, which is what the 
`jetKernelOneStep_complete_spatial_bound` bounds. This file

* states the gluing premise through the local abbreviation `JetKernelOneStepGlueBound` and
 proves the bridge (`jetKernelOneStepGlueBound_iff`, by unfolding both), so that the raw bound
 consumes the theorem directly (`jetKernelOneStep_raw_total_le_of_spatial`): the hypotheses
 are exactly the for the envelope inputs `K'`, plus the raw hypotheses;
* instantiates it on the actual jet carrier (`JetLeg × ℤ²`): the covariance is the value of a
 `JetKernelOneStepPairingData` (exact translation invariance is its field `translate`), the inputs
 other than the raw slot are the masked jet kernels (`jetKernelOneStepMaskedInput`), whose norm is
 translation invariant (unit-modulus character), and the raw slot carries an arbitrary
 source-localized kernel `δ` with summable translates and finite unpinned weighted total norm
 (`jetKernelOneStep_rawSource_total_le`). The envelope's input mass premises are discharged from
 the unpinned total of `δ` (`translationEnvelope_pinnedMass`).

Not in this file: the source kernels `δ_j` of the physical flow as defined objects, the
multi-scale source-tree estimate GMT20 (6.132)–(6.133), `prop:source-flow-bound`,
`lem:marked-source-comparison`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/- The `JetKernelOneStepDatumSpatial.lean` elaborates its gluing premise with this local
`DecidableEq (Fin s)` instance (it enters `forestEdgeSetGraph` and the Wick spanning trees); the
abbreviation below must be elaborated with the same instance to be definitionally the premise. -/
attribute [local instance] classicalFinDecidableEq

/-! ### The gluing premise, through a local abbreviation -/

/-- The pointwise (W1)–(W2) gluing premise `hglue` of `jetKernelOneStep_complete_spatial_bound`
(`JetKernelOneStepDatumSpatial.lean`), stated as a named `Prop`. It involves only the covariance,
the output weight, the input weights and the tree-line rows, never the inputs `K`. -/
def JetKernelOneStepGlueBound {L X : Type*} [AddCommGroup X] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (W : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → ℝ)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot →
        {i : Fin s // i ≠ root} → X → ℝ) :
    Prop :=
  ∀ h y (x : {x : Fin s → X // x root = 0}),
    weight (fun i => ((((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm
          (y, x)).val) (Fin.natAdd (q + q) i)).1)
        (fun i => ((((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm
          (y, x)).val) (Fin.natAdd (q + q) i)).2) *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun i =>
          (((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm
            (y, x)).val) (Fin.castAdd n i))) h.2.val‖ ≤
    (∏ i, W i (y i)) * ∏ i, row h y i
      (x.val i.val - x.val (renormalizedAnchorParent
        (forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1) (fun e => e.val.2) h.1.val)
        (wickSpanningTrees_isTree h.1.property).connected root i))

/-- **The bridge** `hglue`-for-`hglue`: the named gluing bound is the `let`-form premise (both
sides unfold to the same inequality after `zeta`-reduction of the two `let`s). -/
theorem jetKernelOneStepGlueBound_iff {L X : Type*} [AddCommGroup X] {s q n : ℕ}
    [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (W : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → ℝ)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot →
        {i : Fin s // i ≠ root} → X → ℝ) :
    JetKernelOneStepGlueBound a g weight root pivot W row ↔
      ∀ h y (x : {x : Fin s → X // x root = 0}),
        let z := ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm (y,x)).val
        let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
          (fun e => e.val.2) h.1.val
        weight (fun i => (z (Fin.natAdd (q + q) i)).1)
            (fun i => (z (Fin.natAdd (q + q) i)).2) *
          ‖contractionCovarianceProduct
            (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ ≤
        (∏ i, W i (y i)) * ∏ i, row h y i
          (x.val i.val - x.val (renormalizedAnchorParent G
            (wickSpanningTrees_isTree h.1.property).connected root i)) := by
  unfold JetKernelOneStepGlueBound
  exact Iff.rfl

/-- **The raw one-step bound, consuming the theorem directly** (core (A)). Hypotheses: those of
`jetKernelOneStep_complete_spatial_bound` for the envelope inputs `K'` (norm translation invariance
`hK'`, weights `W` with input masses `hAs, hN`, rows `row` with (G1) bounds, the gluing bound
`hglue` in its named form), and the raw hypotheses of `jetKernelOneStep_raw_total_le_of_pinned_bound`
(exact translation invariance of `g` and of the output weight, `K' i₀` the envelope of the raw
input `K i₀` with summable translates, domination of the other raw inputs). Conclusion: the
complete one-step majorant of the RAW inputs is summable over ALL configurations, with total at
most the bound for `K'`. -/
theorem jetKernelOneStep_raw_total_le_of_spatial
    {L X : Type*} [AddCommGroup X] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (hg : ∀ (z z' : L × X) (t : X), g (z.1, z.2 + t) (z'.1, z'.2 + t) = g z z')
    (K K' : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK' : ∀ i α x t, ‖K' i α (fun j => x j + t)‖ = ‖K' i α x‖)
    (R : ℝ) (hR : 0 ≤ R)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x) (hwt : ∀ α x t, weight α (fun i => x i + t) = weight α x)
    (pin : Fin n) (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (W : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → ℝ) (N : Fin s → ℝ)
    (hW : ∀ i y, 0 ≤ W i y)
    (hAs : ∀ i, Summable (fun y => W i y *
      ‖K' i (fun j => (y.val j).1) (fun j => (y.val j).2)‖))
    (hN : ∀ i, (∑' y, W i y *
      ‖K' i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot →
        {i : Fin s // i ≠ root} → X → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ h y i x, 0 ≤ row h y i x)
    (hrs : ∀ h y i, Summable (row h y i))
    (hrB : ∀ h y i, ∑' x, row h y i x ≤ B)
    (hglue : JetKernelOneStepGlueBound a g weight root pivot W row)
    (i₀ : Fin s) (hKenv : K' i₀ = translationEnvelope (K i₀))
    (hdom : ∀ i, i ≠ i₀ → ∀ α x t, ‖K i α (fun j => x j + t)‖ ≤ ‖K' i α x‖)
    (hsum : ∀ (α : Fin (a.words i₀).length → L) (x : Fin (a.words i₀).length → X),
      Summable fun t : X => ‖K i₀ α (fun j => x j + t)‖) :
    Summable (fun z : Fin (q + q + n) → L × X =>
        jetKernelOneStepCompleteMajorant a g K R weight z) ∧
      ∑' z : Fin (q + q + n) → L × X, jetKernelOneStepCompleteMajorant a g K R weight z ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          (R ^ (2 * (q - (s - 1))) * (∏ i, N i) * B ^ (s - 1)) :=
  jetKernelOneStep_raw_total_le_of_pinned_bound a g hg K K' R hR weight hw hwt i₀ hKenv hdom hsum
    (Fin.natAdd (q + q) pin) _
    (jetKernelOneStep_complete_spatial_bound a g K' hK' R hR weight hw pin root pivot hpin W N hW
      hAs hN row B hB hrow hrs hrB ((jetKernelOneStepGlueBound_iff a g weight root pivot W row).1
        hglue))

/-! ### The actual jet carrier with one raw input -/

/-- The input family of a contraction of jet kernels in which the slot `i₀` carries a raw
(source-localized) kernel `δ` and every other slot the masked jet kernel. -/
noncomputable def jetKernelOneStepRawSlotInput
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (mask : (i : Fin s) → (Fin (a.words i).length → JetLeg) → Prop)
    (Kj : Fin s → JetKernel p) (i₀ : Fin s)
    (δ : (Fin (a.words i₀).length → JetLeg) → (Fin (a.words i₀).length → ℤ × ℤ) → ℂ) :
    (i : Fin s) → (Fin (a.words i).length → JetLeg) → (Fin (a.words i).length → ℤ × ℤ) → ℂ :=
  Function.update (jetKernelOneStepMaskedInput a mask Kj) i₀ δ

/-- The norm of a masked jet input is translation invariant (the translation character has unit
modulus). -/
theorem jetKernelOneStepMaskedInput_norm_translate
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (i : Fin r)
    (α : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ)
    (t : ℤ × ℤ) :
    ‖jetKernelOneStepMaskedInput a mask K i α (fun j => x j + t)‖ =
      ‖jetKernelOneStepMaskedInput a mask K i α x‖ := by
  rw [jetKernelOneStepMaskedInput_translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]

/-- An output weight that depends on the positions only through their differences from one of
them is exactly translation invariant (the premise `hwt`). -/
theorem weight_translate_of_relative {L X : Type*} [AddCommGroup X] {n : ℕ} (i₁ : Fin n)
    (w : (Fin n → L) → (Fin n → X) → ℝ) (α : Fin n → L) (x : Fin n → X) (t : X) :
    w α (fun i => (x i + t) - (x i₁ + t)) = w α (fun i => x i - x i₁) := by
  simp only [add_sub_add_right_eq_sub]

/-- **The raw one-step bound on the actual jet carrier** (core (A)). The covariance is the value of
a `JetKernelOneStepPairingData` (its field `translate` is the exact translation invariance), every
slot `i ≠ i₀` carries the masked jet kernel and the slot `i₀` a raw kernel `δ` with summable
translates. Weights `W i` are unpinned, nonnegative and translation invariant; the masses of the
jet slots are the pinned masses (`hAs, hN` for `i ≠ i₀`), the mass of the raw slot is its
UNPINNED total weighted norm (`hδ, hδN`). The gluing bound and the rows are proved in other modules. Conclusion: the
complete one-step majorant of the raw contraction is summable over all configurations, with total
at most `#(assigned Wick trees) · R^{2(q-(s-1))} (∏ N) B^{s-1}`. -/
theorem jetKernelOneStep_rawSource_total_le
    {p : Fin 2 → ℝ × ℝ} {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (G : JetKernelOneStepPairingData p)
    (mask : (i : Fin s) → (Fin (a.words i).length → JetLeg) → Prop)
    (Kj : Fin s → JetKernel p) (i₀ : Fin s)
    (δ : (Fin (a.words i₀).length → JetLeg) → (Fin (a.words i₀).length → ℤ × ℤ) → ℂ)
    (hsum : ∀ (α : Fin (a.words i₀).length → JetLeg) (x : Fin (a.words i₀).length → ℤ × ℤ),
      Summable fun t : ℤ × ℤ => ‖δ α (fun j => x j + t)‖)
    (R : ℝ) (hR : 0 ≤ R)
    (weight : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x) (hwt : ∀ α x t, weight α (fun i => x i + t) = weight α x)
    (pin : Fin n) (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (W : (i : Fin s) → (Fin (a.words i).length → JetLeg × (ℤ × ℤ)) → ℝ) (N : Fin s → ℝ)
    (hW : ∀ i y, 0 ≤ W i y) (hWt : ∀ i y t, W i (configTranslate y t) = W i y)
    (hAs : ∀ i, i ≠ i₀ → Summable (fun y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0} => W i y.val *
        ‖jetKernelOneStepMaskedInput a mask Kj i (fun j => (y.val j).1)
          (fun j => (y.val j).2)‖))
    (hN : ∀ i, i ≠ i₀ → (∑' y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}, W i y.val *
        ‖jetKernelOneStepMaskedInput a mask Kj i (fun j => (y.val j).1)
          (fun j => (y.val j).2)‖) ≤ N i)
    (hδ : Summable fun z : Fin (a.words i₀).length → JetLeg × (ℤ × ℤ) =>
      W i₀ z * ‖δ (fun j => (z j).1) (fun j => (z j).2)‖)
    (hδN : ∑' z : Fin (a.words i₀).length → JetLeg × (ℤ × ℤ),
      W i₀ z * ‖δ (fun j => (z j).1) (fun j => (z j).2)‖ ≤ N i₀)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot →
        {i : Fin s // i ≠ root} →
        ℤ × ℤ → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ h y i x, 0 ≤ row h y i x)
    (hrs : ∀ h y i, Summable (row h y i))
    (hrB : ∀ h y i, ∑' x, row h y i x ≤ B)
    (hglue : JetKernelOneStepGlueBound a G.value weight root pivot (fun i y => W i y.val) row) :
    Summable (fun z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) =>
        jetKernelOneStepCompleteMajorant a G.value
          (jetKernelOneStepRawSlotInput a mask Kj i₀ δ) R weight z) ∧
      ∑' z : Fin (q + q + n) → JetLeg × (ℤ × ℤ), jetKernelOneStepCompleteMajorant a G.value
          (jetKernelOneStepRawSlotInput a mask Kj i₀ δ) R weight z ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          (R ^ (2 * (q - (s - 1))) * (∏ i, N i) * B ^ (s - 1)) := by
  classical
  set K := jetKernelOneStepRawSlotInput a mask Kj i₀ δ with hKdef
  set K' := jetKernelOneStepRawSlotInput a mask Kj i₀ (translationEnvelope δ) with hK'def
  have hKi₀ : K i₀ = δ := by simp [hKdef, jetKernelOneStepRawSlotInput]
  have hK'i₀ : K' i₀ = translationEnvelope δ := by simp [hK'def, jetKernelOneStepRawSlotInput]
  have hKne : ∀ i, i ≠ i₀ → K i = jetKernelOneStepMaskedInput a mask Kj i := fun i hi => by
    simp [hKdef, jetKernelOneStepRawSlotInput, Function.update_of_ne hi]
  have hK'ne : ∀ i, i ≠ i₀ → K' i = jetKernelOneStepMaskedInput a mask Kj i := fun i hi => by
    simp [hK'def, jetKernelOneStepRawSlotInput, Function.update_of_ne hi]
  -- the envelope's pinned mass is the raw total norm
  have henv := translationEnvelope_pinnedMass δ (pivot i₀) (W i₀) (hW i₀) (hWt i₀) hδ
  refine jetKernelOneStep_raw_total_le_of_spatial a G.value (fun z z' t => G.translate t z z')
    K K' ?_ R hR weight hw hwt pin root pivot hpin (fun i y => W i y.val) N (fun i y => hW i _)
    ?_ ?_ row B hB hrow hrs hrB hglue i₀ ?_ ?_ ?_
  · intro i α x t
    by_cases hi : i = i₀
    · subst hi
      rw [hK'i₀]
      exact translationEnvelope_translate δ α x t
    · rw [hK'ne i hi]
      exact jetKernelOneStepMaskedInput_norm_translate a mask Kj i α x t
  · intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hK'i₀]
      exact henv.1
    · rw [hK'ne i hi]
      exact hAs i hi
  · intro i
    by_cases hi : i = i₀
    · subst hi
      rw [hK'i₀, henv.2]
      exact hδN
    · rw [hK'ne i hi]
      exact hN i hi
  · rw [hKi₀, hK'i₀]
  · intro i hi α x t
    rw [hKne i hi, hK'ne i hi, jetKernelOneStepMaskedInput_norm_translate]
  · intro α x
    rw [hKi₀]
    exact hsum α x

end TiltedIsing.Impl.RG

end

/-!
## Statements

* `jetKernelOneStepGlueBound_iff`: the named premise `JetKernelOneStepGlueBound` is the `let`-form
 `hglue` of `jetKernelOneStep_complete_spatial_bound` (`Iff.rfl` after unfolding). The earlier
 unification failure was a hidden instance: elaborates `hglue` under
 `attribute [local instance] classicalFinDecidableEq`; this file uses the same local instance.
* `jetKernelOneStep_raw_total_le_of_spatial`: not a source statement; a proof step of core (A)
 (the one-step bound for a contraction with one source-localized input, behind
 the proof of Proposition 5.31 [`prop:source-flow-bound`], and the proof of Lemma 5.33 [`lem:source-shell-summability`]).
 Hypotheses: all of the for the envelope inputs `K'`, plus exact translation invariance of `g`
 and of the output weight, `K' i₀ = Env (K i₀)` with summable translates, and domination of the
 other inputs. Conclusion: unpinned summability and total ≤ the bound
 `#(assigned Wick trees) · R^{2(q-(s-1))} (∏ N) B^{s-1}`. Constants: those of the bound, no
 new constant.
* `jetKernelOneStep_rawSource_total_le`: the same on the actual jet carrier `JetLeg × ℤ²`. Premises
 discharged here: `hg` (from `JetKernelOneStepPairingData.translate`), norm translation invariance
 of every envelope input (masked jet kernels: unit-modulus character; the raw slot:
 `translationEnvelope_translate`), the domination `hdom` (equality of norms), and the raw slot's
 input mass `hAs i₀, hN i₀` (from the unpinned total of `δ`, `translationEnvelope_pinnedMass`).
 Premises that remain hypotheses: translation-invariant nonnegative weights `W`, `weight`; the
 pinned masses of the jet slots; the unpinned total of `δ`; the rows and gluing bound.
-/
