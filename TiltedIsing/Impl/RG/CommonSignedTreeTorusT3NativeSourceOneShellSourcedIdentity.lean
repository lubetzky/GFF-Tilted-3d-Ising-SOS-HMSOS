-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedOutput
public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
import Mathlib.Tactic

/-! # One-shell periodization, part 3: the exact sourced torus-vs-plane identity

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The sourced (unpinned) analogue of
`JetKernelFiniteVolumeBBFLiftedOutput.lean`, `JetKernelFiniteVolumeBBFLiftedWord.lean` and
`JetKernelFiniteVolumeBBFLiftedDatumTransport.lean`.

A sourced torus input is the periodization of a planar input over ALL its
legs (`planarSourcedPeriodization`): its value at a quotient tuple is the
absolutely convergent sum of the planar input over all lifts of that tuple
(hypothesis `hK` below, phases included in the planar input). Hence the
input product at a complete quotient word is the sum of the planar input
product over ALL lifts of the word (`sourcedInputProduct_hasSum_of_lift`);
no pin is used.

The torus tree lines are the image sums of the twisted planar lines. On a
lift `v` the image vectors of the tree lines are the child translations
`η` with `η root = 0` (`sourceRGShellBounds_selectedTree_hasSum`). Unlike the
pinned case, a sourced child's lift is already absolute, so the child
translations do not reduce to the choice of the anchors: reindexing the lift
by `v ↦ v + η ∘ owner` (`sourced_treeShift_hasSum`) leaves the input product
evaluated at the TRANSLATED children. The exact score on a lift `v` of one
BBF history is

  `coeff · tree_G(v) · ((Σ_η F(v − η ∘ owner)) · I(C_torus) − F(v) · I(C_plane(v)))`,

which splits (`sourcedWordScore_eq_split`) into the residual defect
`F(v) · tree_G(v) · (I(C_torus) − I(C_plane(v)))` (bounded in
`CommonSignedTreeTorusT3NativeSourceOneShellLiftedDatum.lean`) and the child-shift term
`(Σ_{η ≠ 0} F(v − η ∘ owner)) · tree_G(v) · I(C_torus)`, in which some child
sits at a nonzero period from its planar sources.

Contents:
* `SourcedWordFiber`, `sourcedOccurrenceLiftEquiv`, `sourced_sum_wordFibers`,
  `sourcedLiftedWordBulk_sum_eq_periodizedContraction`,
  `sourcedNormalizedContraction_sub_periodized_of_wordDefect` (no pin);
* `sourcedInputProduct_hasSum_of_lift`;
* `sourcedChildShift`, `sourcedFiberShift`, `sourced_treeShift_hasSum`;
* `sourcedHistoryCoeff`, `sourcedResidualIntegral`,
  `sourced_cumulant_eq_histories`, `sourcedWordScore`,
  `sourcedWordScore_eq_split`;
* `sourcedWord_sub_eq_scoreSum_of_tree` (one complete quotient word) and
  `sourcedNormalizedContraction_sub_periodized_eq_scoreSum_of_tree` (the
  datum: torus sourced datum minus the sum over all lifts of the planar
  datum equals the normalized sum over lifts of the score).

The tree hypothesis `htree` is the conclusion of
`sourceRGShellBounds_selectedTree_hasSum` for the concrete shell pairing;
`hI` is the unit Gram bound of the planar residual integral.
-/

public section
open Classical MeasureTheory
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-! ### Unpinned complete-word fibers -/

/-- All lifts of a complete quotient word; no position is pinned. -/
abbrev SourcedWordFiber (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {N : ℕ}
    (w : Fin N → L × Q[Γ]) :=
  {v : Fin N → L × (ℤ × ℤ) // (fun l : L × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))) ∘ v = w}

/-- In a fiber over a complete quotient word, the contracted occurrences
and the retained positions are lifted independently. -/
@[expose] def sourcedOccurrenceLiftEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {m n : ℕ}
    (z : Fin m → L × Q[Γ]) (α : Fin n → L) (x : Fin n → Q[Γ]) :
    let P := fun v : L × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))
    let Y := {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i}
    let U := {u : Fin m → L × (ℤ × ℤ) // P ∘ u = z}
    U × Y ≃ SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) := by
  intro P Y U
  refine
    { toFun := fun t => ⟨Fin.append t.1.val (fun i => (α i, t.2.val i)), ?_⟩
      invFun := fun v => (⟨fun j => v.val (Fin.castAdd n j), ?_⟩,
        ⟨fun i => (v.val (Fin.natAdd m i)).2, ?_⟩)
      left_inv := ?_
      right_inv := ?_ }
  · funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Function.comp_apply, Fin.append_left] using congrFun t.1.property j
    · simp only [Function.comp_apply, Fin.append_right, P, t.2.property j]
  · funext i
    simpa only [Function.comp_apply, Fin.append_left] using congrFun v.property (Fin.castAdd n i)
  · intro i
    have h := congrArg (fun p : L × Q[Γ] => p.2) (congrFun v.property (Fin.natAdd m i))
    simpa only [Function.comp_apply, Fin.append_right, P] using h
  · intro t
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp only [Fin.append_left]
    · apply Subtype.ext
      funext i
      simp only [Fin.append_right]
  · intro v
    apply Subtype.ext
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left]
    · simp only [Fin.append_right]
      have h := congrFun v.property (Fin.natAdd m j)
      rw [Function.comp_apply, Fin.append_right] at h
      exact Prod.ext (congrArg Prod.fst h).symm rfl

/-- Sum first over the finite quotient internal tuples, then over all
complete-word lifts; equivalently sum the retained lifts outside the
internal planar positions. -/
theorem sourced_sum_wordFibers
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {m n : ℕ}
    (α : Fin n → L) (x : Fin n → Q[Γ]) (F : (Fin (m + n) → L × (ℤ × ℤ)) → ℂ)
    (hF : ∀ z : Fin m → L × Q[Γ],
      Summable (fun v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) =>
        ‖F v.val‖)) :
    (∑ z : Fin m → L × Q[Γ],
        ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))), F v.val) =
      ∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        ∑' u : Fin m → L × (ℤ × ℤ), F (Fin.append u (fun i => (α i, y.val i))) := by
  let Y := {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i}
  let U := Fin m → L × (ℤ × ℤ)
  let Q := Fin m → L × Q[Γ]
  let pr (u : U) : Q := (fun v : L × (ℤ × ℤ) => (v.1, (v.2 : Q[Γ]))) ∘ u
  let f (v : U × Y) : ℂ := F (Fin.append v.1 (fun i => (α i, v.2.val i)))
  let E (z : Q) : (pr ⁻¹' {z} : Set U) × Y ≃
      SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) :=
    sourcedOccurrenceLiftEquiv Γ z α x
  have hs (z : Q) : Summable (fun v : (pr ⁻¹' {z} : Set U) × Y => ‖f (v.1.val, v.2)‖) :=
    (E z).summable_iff.mpr (hF z)
  have he (z : Q) :
      (∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))), F v.val) =
        ∑' v : (pr ⁻¹' {z} : Set U) × Y, f (v.1.val, v.2) :=
    ((E z).tsum_eq (fun v => F v.val)).symm
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset Q)) rfl (fun z _ => he z)
  exact h.trans (finiteVolumeBBF_sum_fibers_eq_outgoing_tsum pr f hs)

/-- The planar contraction summed over ALL lifts of the retained quotient
positions, regrouped by complete-word fibers. -/
theorem sourcedLiftedWordBulk_sum_eq_periodizedContraction
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (α : Fin n → L) (x : Fin n → Q[Γ])
    (hF : ∀ z : Fin (q + q) → L × Q[Γ],
      Summable (fun v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) =>
        ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖)) :
    jetKernelOneStepDatumNormalization a *
      (∑ z : Fin (q + q) → L × Q[Γ],
        ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
          finiteVolumeBBFLiftedWordBulk a K G v.val) =
      ∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val := by
  rw [sourced_sum_wordFibers Γ α x _ hF, ← tsum_mul_left]
  simp only [finiteVolumeBBFLiftedWordBulk, Fin.append_left,
    jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction,
    jetKernelOneStepOccurrences]

/-- Sum the per-word signed difference over the contracted quotient tuples;
the planar term becomes the sum over ALL lifts of the planar datum. -/
theorem sourcedNormalizedContraction_sub_periodized_of_wordDefect
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (J : L × Q[Γ] → L × Q[Γ] → ℂ)
    (α : Fin n → L) (x : Fin n → Q[Γ])
    (W : (Fin (q + q + n) → L × (ℤ × ℤ)) → ℂ)
    (hbulk : ∀ z : Fin (q + q) → L × Q[Γ],
      Summable (fun v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))) =>
        ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖))
    (hword : ∀ z : Fin (q + q) → L × Q[Γ],
      finiteVolumeBBFLiftedWordBulk a Kq J (jetKernelOneStepOccurrences z α x) -
        (∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
          finiteVolumeBBFLiftedWordBulk a K G v.val) =
      ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))), W v.val) :
    jetKernelOneStepNormalizedContraction a J Kq α x -
      (∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val) =
      jetKernelOneStepDatumNormalization a *
        (∑ z : Fin (q + q) → L × Q[Γ],
          ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))), W v.val) := by
  let bulk (z : Fin (q + q) → L × Q[Γ]) :=
    ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
      finiteVolumeBBFLiftedWordBulk a K G v.val
  let wind (z : Fin (q + q) → L × Q[Γ]) :=
    ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))), W v.val
  have hbulkSum : jetKernelOneStepDatumNormalization a * (∑ z, bulk z) =
      ∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val :=
    sourcedLiftedWordBulk_sum_eq_periodizedContraction Γ a K G α x hbulk
  rw [← hbulkSum]
  have h (z : Fin (q + q) → L × Q[Γ]) :
      jetKernelOneStepInputProduct a Kq (jetKernelOneStepOccurrences z α x) *
        renormalizedVertexCumulant a (jetKernelOneStepCovariance J z) - bulk z = wind z := by
    simpa only [bulk, wind, finiteVolumeBBFLiftedWordBulk,
      jetKernelOneStepOccurrences, Fin.append_left] using hword z
  exact jetKernelOneStepNormalizedContraction_sub_sum_of_wordDefect a J Kq α x bulk wind h

/-! ### The input product over all lifts of a complete word -/

/-- The lifts of a complete quotient word are the independent lifts of the
children's position tuples (labels are fixed by the word). -/
@[expose] noncomputable def sourcedWordFiberChildEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (w : Fin N → L × Q[Γ]) :
    SourcedWordFiber Γ w ≃ ((i : Fin s) →
      {y : Fin (a.words i).length → ℤ × ℤ //
        ∀ j, (y j : Q[Γ]) = (w ((a.words i).get j)).2}) := by
  let E1 : SourcedWordFiber Γ w ≃ {p : Fin N → ℤ × ℤ // ∀ j, (p j : Q[Γ]) = (w j).2} :=
    { toFun := fun v => ⟨fun j => (v.val j).2, fun j => congrArg Prod.snd (congrFun v.property j)⟩
      invFun := fun p => ⟨fun j => ((w j).1, p.val j), funext fun j => Prod.ext rfl (p.property j)⟩
      left_inv := by
        intro v
        apply Subtype.ext
        funext j
        exact Prod.ext (congrArg Prod.fst (congrFun v.property j)).symm rfl
      right_inv := fun _ => rfl }
  let E2 : {p : Fin N → ℤ × ℤ // ∀ j, (p j : Q[Γ]) = (w j).2} ≃
      {y : (i : Fin s) → Fin (a.words i).length → ℤ × ℤ //
        ∀ i j, (y i j : Q[Γ]) = (w ((a.words i).get j)).2} :=
    (jetKernelOneStepWordEquiv a (ℤ × ℤ)).subtypeEquiv (fun p => by
      constructor
      · intro hp i j
        exact hp _
      · intro hp j
        have h := hp (a.owner j) (a.wordSlot j)
        change (p ((a.words (a.owner j)).get (a.wordSlot j)) : Q[Γ]) =
          (w ((a.words (a.owner j)).get (a.wordSlot j))).2 at h
        rw [a.get_wordSlot] at h
        exact h)
  exact E1.trans (E2.trans (Equiv.subtypePiEquivPi
    (p := fun i (y : Fin (a.words i).length → ℤ × ℤ) =>
      ∀ j, (y j : Q[Γ]) = (w ((a.words i).get j)).2)))

/-- Reconstructed occurrence positions read the child lifts exactly. -/
theorem sourcedWordFiberChildEquiv_symm_apply
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (w : Fin N → L × Q[Γ])
    (y : (i : Fin s) → {y : Fin (a.words i).length → ℤ × ℤ //
        ∀ j, (y j : Q[Γ]) = (w ((a.words i).get j)).2})
    (i : Fin s) (j : Fin (a.words i).length) :
    ((sourcedWordFiberChildEquiv Γ a w).symm y).val ((a.words i).get j) =
      ((w ((a.words i).get j)).1, (y i).val j) := by
  have h := congrFun (congrFun ((jetKernelOneStepWordEquiv a (ℤ × ℤ)).apply_symm_apply
    (fun i => (y i).val)) i) j
  change ((w ((a.words i).get j)).1, (jetKernelOneStepWordEquiv a (ℤ × ℤ)).symm
    (fun i => (y i).val) ((a.words i).get j)) = _
  exact Prod.ext rfl h

/-- If every torus input is the absolutely convergent sum
of a planar input over all lifts of its position tuple, then the torus
input product at a complete quotient word is the absolutely convergent sum
of the planar input product over all lifts of the word. -/
theorem sourcedInputProduct_hasSum_of_lift
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i β (u : Fin (a.words i).length → Q[Γ]),
      Summable (fun y : {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j} =>
        ‖K i β y.val‖) ∧
      HasSum (fun y : {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j} =>
        K i β y.val) (Kq i β u))
    (w : Fin N → L × Q[Γ]) :
    Summable (fun v : SourcedWordFiber Γ w => ‖jetKernelOneStepInputProduct a K v.val‖) ∧
      HasSum (fun v : SourcedWordFiber Γ w => jetKernelOneStepInputProduct a K v.val)
        (jetKernelOneStepInputProduct a Kq w) := by
  let E := sourcedWordFiberChildEquiv Γ a w
  let β (i : Fin s) := fun j : Fin (a.words i).length => (w ((a.words i).get j)).1
  let u (i : Fin s) := fun j : Fin (a.words i).length => (w ((a.words i).get j)).2
  let T (i : Fin s) (y : {y : Fin (a.words i).length → ℤ × ℤ //
      ∀ j, (y j : Q[Γ]) = (w ((a.words i).get j)).2}) := K i (β i) y.val
  have hE (y) : jetKernelOneStepInputProduct a K (E.symm y).val = ∏ i, T i (y i) := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro i _
    have hy (j : Fin (a.words i).length) := sourcedWordFiberChildEquiv_symm_apply Γ a w y i j
    simp only [T, β]
    congr 1
    · funext j
      rw [hy j]
  have hsum := jetWick_split_product_hasSum T (fun i => Kq i (β i) (u i))
    (fun i => (hK i (β i) (u i)).1) (fun i => (hK i (β i) (u i)).2)
  have hnorm := jetKernelOneStep_fintype_product_rows (fun i y => ‖T i y‖)
    (fun i => ∑' y, ‖T i y‖) (fun _ _ => norm_nonneg _) (fun i => (hK i (β i) (u i)).1)
    (fun _ => le_rfl)
  constructor
  · rw [← E.symm.summable_iff]
    refine hnorm.1.congr (fun y => ?_)
    simp only [Function.comp_apply, hE, norm_prod]
  · rw [← E.symm.hasSum_iff]
    refine hsum.congr_fun (fun y => ?_)
    simp only [Function.comp_apply, hE]

/-! ### Child translations and the tree reindexing -/

/-- Translate every occurrence by the period of its owner child. -/
@[expose] def sourcedChildShift (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (η : Fin s → Γ)
    (v : Fin N → L × (ℤ × ℤ)) : Fin N → L × (ℤ × ℤ) :=
  fun j => ((v j).1, (v j).2 + (η (a.owner j)).val)

theorem sourcedChildShift_neg_cancel (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (η : Fin s → Γ)
    (v : Fin N → L × (ℤ × ℤ)) :
    sourcedChildShift Γ a (-η) (sourcedChildShift Γ a η v) = v := by
  funext j
  simp only [sourcedChildShift, Pi.neg_apply, AddSubgroup.coe_neg, add_neg_cancel_right]

theorem sourcedChildShift_cancel_neg (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (η : Fin s → Γ)
    (v : Fin N → L × (ℤ × ℤ)) :
    sourcedChildShift Γ a η (sourcedChildShift Γ a (-η) v) = v := by
  funext j
  simp only [sourcedChildShift, Pi.neg_apply, AddSubgroup.coe_neg, neg_add_cancel_right]

theorem sourcedChildShift_mem (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (η : Fin s → Γ) {w : Fin N → L × Q[Γ]}
    (v : SourcedWordFiber Γ w) :
    (fun l : L × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))) ∘ sourcedChildShift Γ a η v.val = w := by
  funext j
  rw [← congrFun v.property j]
  simp only [Function.comp_apply, sourcedChildShift, QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff _).mpr (η (a.owner j)).property, add_zero]

/-- Translation of the children by periods permutes the lifts of a word. -/
@[expose] def sourcedFiberShift (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N) (w : Fin N → L × Q[Γ]) (η : Fin s → Γ) :
    SourcedWordFiber Γ w ≃ SourcedWordFiber Γ w where
  toFun v := ⟨sourcedChildShift Γ a η v.val, sourcedChildShift_mem Γ a η v⟩
  invFun v := ⟨sourcedChildShift Γ a (-η) v.val, sourcedChildShift_mem Γ a (-η) v⟩
  left_inv v := Subtype.ext (sourcedChildShift_neg_cancel Γ a η v.val)
  right_inv v := Subtype.ext (sourcedChildShift_cancel_neg Γ a η v.val)

/-- Generic tree reindexing. If `F` sums absolutely to `U` and, at every
point `v`, the translates `T (shift η v)` sum absolutely to `TJ` with a mass
bound `B` uniform in `v`, then the joint family is absolutely summable and
`(Σ_η F (shift η)⁻¹ v) · T v` sums to `U · TJ`. -/
theorem sourced_treeShift_hasSum {X H : Type*}
    (shift : H → X ≃ X) (F T : X → ℂ) (U TJ : ℂ) (B : ℝ)
    (hF : Summable (fun v => ‖F v‖)) (hFU : HasSum F U)
    (hT : ∀ v, Summable (fun η => ‖T (shift η v)‖) ∧ HasSum (fun η => T (shift η v)) TJ ∧
      (∑' η, ‖T (shift η v)‖) ≤ B) :
    Summable (fun p : X × H => ‖F ((shift p.2).symm p.1) * T p.1‖) ∧
      HasSum (fun v => (∑' η, F ((shift η).symm v)) * T v) (U * TJ) := by
  let g (p : X × H) := F p.1 * T (shift p.2 p.1)
  have hg : Summable (fun p => ‖g p‖) := by
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr ⟨fun v => ?_, ?_⟩
    · simpa only [g, norm_mul] using (hT v).1.mul_left ‖F v‖
    · refine (hF.mul_right B).of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _)
        (fun v => ?_)
      simp only [g, norm_mul]
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hT v).2.2 (norm_nonneg _)
  have hgU : HasSum g (U * TJ) := by
    have hfib (v : X) : HasSum (fun η => g (v, η)) (F v * TJ) :=
      ((hT v).2.1).mul_left (F v)
    have h1 : HasSum (fun v => F v * TJ) (U * TJ) := hFU.mul_right TJ
    have hs := hg.of_norm
    rw [← h1.tsum_eq, ← tsum_congr (fun v => (hfib v).tsum_eq)]
    rw [← hs.tsum_prod' (fun v => (hfib v).summable)]
    exact hs.hasSum
  let Φ : X × H ≃ X × H :=
    { toFun := fun p => ((shift p.2).symm p.1, p.2)
      invFun := fun p => (shift p.2 p.1, p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hΦ (p : X × H) : g (Φ p) = F ((shift p.2).symm p.1) * T p.1 := by
    simp [g, Φ]
  have hgΦ : Summable (fun p => ‖g (Φ p)‖) := (Φ.summable_iff.mpr hg)
  refine ⟨hgΦ.congr (fun p => by rw [hΦ]), ?_⟩
  have hU' : HasSum (g ∘ Φ) (U * TJ) := Φ.hasSum_iff.mpr hgU
  refine hU'.prod_fiberwise (fun v => ?_)
  have hsv : Summable (fun η => (g ∘ Φ) (v, η)) := hgΦ.of_norm.prod_factor v
  have := hsv.hasSum
  simp only [Function.comp_apply, hΦ] at this ⊢
  rwa [tsum_mul_right] at this

/-! ### The BBF history expansion and the sourced score -/

/-- The BBF coefficient of one history: Wick sign, history sign and the
external monomial coordinate. -/
@[expose] noncomputable def sourcedHistoryCoeff {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) : ℂ :=
  (a.wickSign * (contractionHistorySign h.2.val : ℂ)) *
    (monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))

/-- The interpolated residual determinant integral of one history. -/
@[expose] noncomputable def sourcedResidualIntegral {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (M : Matrix (Fin q) (Fin q) ℂ) : ℂ :=
  ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det

/-- The vertex cumulant as the finite sum over BBF histories. -/
theorem sourced_cumulant_eq_histories {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length) (C : Matrix (Fin q) (Fin q) ℂ) :
    renormalizedVertexCumulant a C =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        sourcedHistoryCoeff a h *
          (contractionCovarianceProduct C h.2.val * sourcedResidualIntegral a h C) := by
  rw [renormalizedVertexCumulant_eq_bbf a heven]
  rw [Fintype.sum_sigma]
  apply (Finset.sum_coe_sort _ _).symm.trans
  apply Finset.sum_congr rfl
  intro S _
  apply (Finset.sum_coe_sort _ _).symm.trans
  apply Finset.sum_congr rfl
  intro h _
  unfold renormalizedVertexBBFChannel sourcedHistoryCoeff sourcedResidualIntegral
  ring

/-- The exact sourced score of a lift `v` of a complete quotient word:
over all BBF histories, the planar tree lines on `v` times the shifted input
sum against the torus residual integral, minus the planar input against the
planar residual integral. `MJ` is the torus covariance of the word. -/
@[expose] noncomputable def sourcedWordScore (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*}
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ) (root : Fin (r + 1))
    (MJ : Matrix (Fin q) (Fin q) ℂ) (v : Fin (q + q + n) → L × (ℤ × ℤ)) : ℂ :=
  let F := jetKernelOneStepInputProduct a K
  let C := jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i))
  let S := ∑' η : {η : Fin (r + 1) → Γ // η root = 0}, F (sourcedChildShift Γ a (-η.val) v)
  ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
    sourcedHistoryCoeff a h * contractionCovarianceProduct C h.2.val *
      (S * sourcedResidualIntegral a h MJ - F v * sourcedResidualIntegral a h C)

/-- The score splits into the residual defect on the unshifted lift and the
child-shift term (some child at a nonzero period), provided the shifted
input sum converges. -/
theorem sourcedWordScore_eq_split (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*}
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ) (root : Fin (r + 1))
    (MJ : Matrix (Fin q) (Fin q) ℂ) (v : Fin (q + q + n) → L × (ℤ × ℤ))
    (hS : Summable (fun η : {η : Fin (r + 1) → Γ // η root = 0} =>
      jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-η.val) v))) :
    let F := jetKernelOneStepInputProduct a K
    let C := jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i))
    sourcedWordScore Γ a K G root MJ v =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        sourcedHistoryCoeff a h * contractionCovarianceProduct C h.2.val *
          (F v * (sourcedResidualIntegral a h MJ - sourcedResidualIntegral a h C) +
            (∑' η : {η : Fin (r + 1) → Γ // η root = 0},
              if η.val = 0 then 0 else F (sourcedChildShift Γ a (-η.val) v)) *
              sourcedResidualIntegral a h MJ) := by
  intro F C
  let Hη := {η : Fin (r + 1) → Γ // η root = 0}
  let η₀ : Hη := ⟨0, rfl⟩
  let f := fun η : Hη => F (sourcedChildShift Γ a (-η.val) v)
  have h0 : f η₀ = F v := by
    simp only [f, η₀]
    congr 1
    funext j
    simp [sourcedChildShift]
  have hsplit : (∑' η, f η) = F v + ∑' η : Hη, (if η.val = 0 then 0 else f η) := by
    have hs : HasSum (fun η : Hη => if η.val = 0 then 0 else f η) ((∑' η, f η) - f η₀) := by
      have := hS.hasSum.sub (hasSum_ite_eq η₀ (f η₀))
      refine this.congr_fun (fun η => ?_)
      by_cases hη : η.val = 0
      · have he : η = η₀ := Subtype.ext hη
        subst he
        simp only [hη, ↓reduceIte]
        exact (sub_self _).symm
      · have he : η ≠ η₀ := fun he => hη (congrArg Subtype.val he)
        simp only [hη, he, ↓reduceIte, sub_zero]
        rfl
    rw [hs.tsum_eq, h0]
    ring
  unfold sourcedWordScore
  apply Finset.sum_congr rfl
  intro h _
  change _ * ((∑' η, f η) * _ - _) = _
  rw [hsplit]
  ring

/-! ### The exact identity on one complete quotient word -/

/-- The planar tree lines of history `h` on a configuration. -/
@[expose] noncomputable def sourcedTreeLines {L : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (v : Fin (q + q + n) → L × (ℤ × ℤ)) : ℂ :=
  contractionCovarianceProduct (jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i)))
    h.2.val

/-- On one complete quotient word `w` with torus covariance
`MJ`, the torus term (torus input product times the vertex cumulant of `MJ`)
minus the sum over ALL lifts of the planar term equals the sum over all lifts
of the sourced score. Hypotheses: the input product lifts absolutely
(`hF`, `hFU`; from `sourcedInputProduct_hasSum_of_lift`), the planar tree
lines translated by the child periods `η` (`η root = 0`) sum absolutely to
the torus tree lines with a mass bound uniform on the fiber (`htree`; the
conclusion of `sourceRGShellBounds_selectedTree_hasSum`), and the planar
residual integrals are at most one (`hI`). -/
theorem sourcedWord_sub_eq_scoreSum_of_tree
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ) (root : Fin (r + 1))
    (w : Fin (q + q + n) → L × Q[Γ]) (MJ : Matrix (Fin q) (Fin q) ℂ)
    (B : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℝ)
    (hF : Summable (fun v : SourcedWordFiber Γ w => ‖jetKernelOneStepInputProduct a K v.val‖))
    (hFU : HasSum (fun v : SourcedWordFiber Γ w => jetKernelOneStepInputProduct a K v.val)
      (jetKernelOneStepInputProduct a Kq w))
    (htree : ∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (v : SourcedWordFiber Γ w),
      Summable (fun η : {η : Fin (r + 1) → Γ // η root = 0} =>
        ‖sourcedTreeLines a G h (sourcedChildShift Γ a η.val v.val)‖) ∧
      HasSum (fun η : {η : Fin (r + 1) → Γ // η root = 0} =>
        sourcedTreeLines a G h (sourcedChildShift Γ a η.val v.val))
        (contractionCovarianceProduct MJ h.2.val) ∧
      (∑' η : {η : Fin (r + 1) → Γ // η root = 0},
        ‖sourcedTreeLines a G h (sourcedChildShift Γ a η.val v.val)‖) ≤ B h)
    (hI : ∀ (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (v : SourcedWordFiber Γ w), ‖sourcedResidualIntegral a h
        (jetKernelOneStepCovariance G (fun i => v.val (Fin.castAdd n i)))‖ ≤ 1) :
    Summable (fun v : SourcedWordFiber Γ w => ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖) ∧
      Summable (fun v : SourcedWordFiber Γ w => ‖sourcedWordScore Γ a K G root MJ v.val‖) ∧
      jetKernelOneStepInputProduct a Kq w * renormalizedVertexCumulant a MJ -
          (∑' v : SourcedWordFiber Γ w, finiteVolumeBBFLiftedWordBulk a K G v.val) =
        ∑' v : SourcedWordFiber Γ w, sourcedWordScore Γ a K G root MJ v.val := by
  let X := SourcedWordFiber Γ w
  let Hη := {η : Fin (r + 1) → Γ // η root = 0}
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let η₀ : Hη := ⟨0, rfl⟩
  let shift (η : Hη) : X ≃ X := sourcedFiberShift Γ a w η.val
  let F (v : X) := jetKernelOneStepInputProduct a K v.val
  let U := jetKernelOneStepInputProduct a Kq w
  let C (v : X) := jetKernelOneStepCovariance G (fun i => v.val (Fin.castAdd n i))
  let T (h : H) (v : X) := sourcedTreeLines a G h v.val
  let S (v : X) := ∑' η : Hη, F ((shift η).symm v)
  let I := sourcedResidualIntegral a
  let cf := sourcedHistoryCoeff a
  have hshift0 (v : X) : (shift η₀).symm v = v := by
    apply Subtype.ext
    funext j
    simp [shift, η₀, sourcedFiberShift, sourcedChildShift]
  have key (h : H) := sourced_treeShift_hasSum shift F (T h) U
    (contractionCovarianceProduct MJ h.2.val) (B h) hF hFU (fun v => htree h v)
  -- Summability of the unshifted product and of the shifted product.
  have hFT (h : H) : Summable (fun v : X => ‖F v‖ * ‖T h v‖) := by
    have hinj : Function.Injective (fun v : X => (v, η₀)) := fun _ _ he => congrArg Prod.fst he
    refine ((key h).1.comp_injective hinj).congr (fun v => ?_)
    simp only [Function.comp_apply, hshift0, norm_mul]
  have hSTn (h : H) (v : X) : ‖S v * T h v‖ ≤
      ∑' η : Hη, ‖F ((shift η).symm v) * T h v‖ := by
    have hs : Summable (fun η : Hη => ‖F ((shift η).symm v) * T h v‖) :=
      (key h).1.prod_factor v
    rw [show S v * T h v = ∑' η : Hη, F ((shift η).symm v) * T h v from
      (tsum_mul_right).symm]
    exact norm_tsum_le_tsum_norm hs
  have hST (h : H) : Summable (fun v : X => ‖S v * T h v‖) :=
    ((key h).1.prod).of_nonneg_of_le (fun _ => norm_nonneg _) (hSTn h)
  let bulk (h : H) (v : X) := cf h * (F v * T h v * I h (C v))
  let wind (h : H) (v : X) := cf h * T h v * (S v * I h MJ - F v * I h (C v))
  have hbulk (h : H) : Summable (fun v => ‖bulk h v‖) := by
    refine ((hFT h).mul_left ‖cf h‖).of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_)
    simp only [bulk, norm_mul]
    have := hI h v
    have h1 : ‖F v‖ * ‖T h v‖ * ‖I h (C v)‖ ≤ ‖F v‖ * ‖T h v‖ :=
      mul_le_of_le_one_right (by positivity) this
    exact mul_le_mul_of_nonneg_left (by simpa only [mul_assoc] using h1) (norm_nonneg _)
  have hwe (h : H) (v : X) : wind h v = (cf h * I h MJ) * (S v * T h v) - bulk h v := by
    simp only [wind, bulk]
    ring
  have hwind (h : H) : Summable (fun v => ‖wind h v‖) := by
    refine (((hST h).mul_left ‖cf h * I h MJ‖).add (hbulk h)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun v => ?_)
    rw [hwe]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
  have hper (h : H) : cf h * (U * (contractionCovarianceProduct MJ h.2.val * I h MJ)) -
      (∑' v, bulk h v) = ∑' v, wind h v := by
    have hS' : (∑' v : X, S v * T h v) = U * contractionCovarianceProduct MJ h.2.val :=
      (key h).2.tsum_eq
    rw [tsum_congr (hwe h), Summable.tsum_sub ((hST h).of_norm.mul_left _) (hbulk h).of_norm,
      tsum_mul_left (a := cf h * I h MJ) (f := fun v : X => S v * T h v), hS']
    ring
  have hc (M : Matrix (Fin q) (Fin q) ℂ) :=
    sourced_cumulant_eq_histories a heven M
  have hB (v : X) : finiteVolumeBBFLiftedWordBulk a K G v.val = ∑ h : H, bulk h v := by
    rw [finiteVolumeBBFLiftedWordBulk, hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [bulk, F, T, C, I, cf, sourcedTreeLines]
    ring
  have hW (v : X) : sourcedWordScore Γ a K G root MJ v.val = ∑ h : H, wind h v := rfl
  have hsB := summable_sum (s := (Finset.univ : Finset H)) (fun h _ => hbulk h)
  have hsW := summable_sum (s := (Finset.univ : Finset H)) (fun h _ => hwind h)
  refine ⟨hsB.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => (congrArg norm (hB v)).le.trans
    (norm_sum_le _ _)), hsW.of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => by
      rw [hW]; exact norm_sum_le _ _), ?_⟩
  simp_rw [hB, hW]
  rw [Summable.tsum_finsetSum (fun h _ => (hbulk h).of_norm),
    Summable.tsum_finsetSum (fun h _ => (hwind h).of_norm), hc, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [← hper h]
  ring

/-! ### The exact identity for the sourced datum -/

/-- Statement (the sourced torus-vs-plane identity, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]):
the torus sourced datum (torus inputs `Kq`, torus pairing `J`) at quotient
retained positions `x`, minus the sum over ALL planar lifts `y` of `x` of the
planar datum (planar inputs `K`, planar pairing `G`), equals the normalized
sum, over the quotient contracted tuples `z` and all lifts `v` of the
complete word, of the sourced score with the torus covariance at the
projection of `v`. Hypotheses: `hK` (each torus input is the absolutely
convergent sum of its planar input over all lifts), `htree` (tree-line
image sums, see `sourcedWord_sub_eq_scoreSum_of_tree`), `hI` (unit Gram bound
of the planar residual integrals). -/
theorem sourcedNormalizedContraction_sub_periodized_eq_scoreSum_of_tree
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ) (J : L × Q[Γ] → L × Q[Γ] → ℂ)
    (root : Fin (r + 1)) (α : Fin n → L) (x : Fin n → Q[Γ])
    (B : (Fin (q + q) → L × Q[Γ]) →
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℝ)
    (hK : ∀ i β (u : Fin (a.words i).length → Q[Γ]),
      Summable (fun y : {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j} =>
        ‖K i β y.val‖) ∧
      HasSum (fun y : {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j} =>
        K i β y.val) (Kq i β u))
    (htree : ∀ (z : Fin (q + q) → L × Q[Γ])
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i)))),
      Summable (fun η : {η : Fin (r + 1) → Γ // η root = 0} =>
        ‖sourcedTreeLines a G h (sourcedChildShift Γ a η.val v.val)‖) ∧
      HasSum (fun η : {η : Fin (r + 1) → Γ // η root = 0} =>
        sourcedTreeLines a G h (sourcedChildShift Γ a η.val v.val))
        (contractionCovarianceProduct (jetKernelOneStepCovariance J z) h.2.val) ∧
      (∑' η : {η : Fin (r + 1) → Γ // η root = 0},
        ‖sourcedTreeLines a G h (sourcedChildShift Γ a η.val v.val)‖) ≤ B z h)
    (hI : ∀ (z : Fin (q + q) → L × Q[Γ])
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i)))),
      ‖sourcedResidualIntegral a h
        (jetKernelOneStepCovariance G (fun i => v.val (Fin.castAdd n i)))‖ ≤ 1) :
    let P := fun l : L × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
    jetKernelOneStepNormalizedContraction a J Kq α x -
      (∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val) =
      jetKernelOneStepDatumNormalization a *
        (∑ z : Fin (q + q) → L × Q[Γ],
          ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
            sourcedWordScore Γ a K G root
              (jetKernelOneStepCovariance J (fun i => P (v.val (Fin.castAdd n i)))) v.val) := by
  intro P
  let W (v : Fin (q + q + n) → L × (ℤ × ℤ)) := sourcedWordScore Γ a K G root
    (jetKernelOneStepCovariance J (fun i => P (v (Fin.castAdd n i)))) v
  have hw (z : Fin (q + q) → L × Q[Γ]) := sourcedWord_sub_eq_scoreSum_of_tree Γ a heven K Kq G
    root (Fin.append z (fun i => (α i, x i))) (jetKernelOneStepCovariance J z) (B z)
    (sourcedInputProduct_hasSum_of_lift Γ a K Kq hK _).1
    (sourcedInputProduct_hasSum_of_lift Γ a K Kq hK _).2 (htree z) (hI z)
  have hWz (z : Fin (q + q) → L × Q[Γ])
      (v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i)))) :
      W v.val = sourcedWordScore Γ a K G root (jetKernelOneStepCovariance J z) v.val := by
    have hz : (fun i => P (v.val (Fin.castAdd n i))) = z := by
      funext i
      have := congrFun v.property (Fin.castAdd n i)
      simpa only [Function.comp_apply, Fin.append_left] using this
    simp only [W, hz]
  refine sourcedNormalizedContraction_sub_periodized_of_wordDefect Γ a K G Kq J α x W
    (fun z => (hw z).1) (fun z => ?_)
  rw [tsum_congr (hWz z)]
  have h3 := (hw z).2.2
  simpa only [finiteVolumeBBFLiftedWordBulk, jetKernelOneStepOccurrences, Fin.append_left]
    using h3

/-! ### The concrete shell pairing -/

/-- The planar residual integrals of the gauged shell pairing are at most
one (unit Gram representation). -/
theorem sourceRGShellBounds_sourcedResidualIntegral_le_one
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) (hg : SourceRGShellBounds D k κ c₁ cΓ g) (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let s := infraredScale D.shell k
    let F := fun l m : JetLeg => fun x : ℤ × ℤ => τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    ‖sourcedResidualIntegral a h (jetKernelOneStepCovariance (fun l m : JetLeg × (ℤ × ℤ) =>
      F l.1 m.1 (l.2 - m.2)) (fun i => v (Fin.castAdd n i)))‖ ≤ 1 := by
  intro s F
  obtain ⟨H, hn, hi, A, B, hAB, hA, hB⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  let := hn
  let := hi
  have hG (l m : JetLeg × (ℤ × ℤ)) : F l.1 m.1 (l.2 - m.2) = ⟪A l, B m⟫_ℂ := by
    rw [← hAB]
    simp only [F, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
      sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing,
      sub_zero, s]
  let p (i : Fin q) := v (Fin.castAdd n (Fin.castAdd q i))
  let u (j : Fin q) := v (Fin.castAdd n (Fin.natAdd q j))
  have hm : jetKernelOneStepCovariance (fun l m : JetLeg × (ℤ × ℤ) => F l.1 m.1 (l.2 - m.2))
      (fun i => v (Fin.castAdd n i)) = fun i j => ⟪A (p i), B (u j)⟫_ℂ :=
    Matrix.ext fun i j => hG _ _
  unfold sourcedResidualIntegral
  rw [hm]
  exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
    (A ∘ p) (B ∘ u) (fun i => hA (p i)) (fun j => hB (u j))

/-- Statement (the exact sourced torus-vs-plane identity for the
gauged shell pairing, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). Torus pairing `J` = the finite-volume
unit pairing, planar pairing `G` = the twisted planar unit pairing. If every
torus input is the absolutely convergent sum of its planar input over all
lifts (`hK`), then the torus sourced datum minus the sum over all lifts of
the planar datum is the normalized sum over all lifts of the sourced score.
No pin and no translation covariance of the inputs is used. -/
theorem sourceRGShellBounds_sourcedDatum_sub_periodized_eq_scoreSum
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (root : Fin (r + 1)) (α : Fin n → JetLeg) (x : Fin n → Q[Γ])
    (hK : ∀ i β (u : Fin (a.words i).length → Q[Γ]),
      Summable (fun y : {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j} =>
        ‖K i β y.val‖) ∧
      HasSum (fun y : {y : Fin (a.words i).length → ℤ × ℤ // ∀ j, (y j : Q[Γ]) = u j} =>
        K i β y.val) (Kq i β u)) :
    let s := infraredScale D.shell k
    let F := fun l m : JetLeg => fun x : ℤ × ℤ => τ (infraredLabelFlavor l.1) x *
      jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l, x) (m, 0)
    let G := fun l m : JetLeg × (ℤ × ℤ) => F l.1 m.1 (l.2 - m.2)
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    let P := fun l : JetLeg × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))
    jetKernelOneStepNormalizedContraction a J Kq α x -
      (∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val) =
      jetKernelOneStepDatumNormalization a *
        (∑ z : Fin (q + q) → JetLeg × Q[Γ],
          ∑' v : SourcedWordFiber Γ (Fin.append z (fun i => (α i, x i))),
            sourcedWordScore Γ a K G root
              (jetKernelOneStepCovariance J (fun i => P (v.val (Fin.castAdd n i)))) v.val) := by
  intro s F G J P
  let B (z : Fin (q + q) → JetLeg × Q[Γ])
      (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) : ℝ :=
    ∏ i : Fin h.1.val.toList.length,
      ∑' y : ℤ × ℤ, ‖F (z (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i))).1
        (z (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i))).1 y‖
  refine sourcedNormalizedContraction_sub_periodized_eq_scoreSum_of_tree Γ a heven K Kq G J
    root α x B hK (fun z h v => ?_) (fun z h v =>
      sourceRGShellBounds_sourcedResidualIntegral_le_one τ hτ D k κ c₁ cΓ cGram g hg hcost
        a h v.val)
  obtain ⟨h1, h2, h3⟩ :=
    sourceRGShellBounds_selectedTree_hasSum Γ τ hτ D k κ c₁ cΓ cGram g hm hg a h root v.val
  have hlab (j : Fin (q + q)) : (v.val (Fin.castAdd n j)).1 = (z j).1 := by
    have := congrArg Prod.fst (congrFun v.property (Fin.castAdd n j))
    simpa only [Function.comp_apply, Fin.append_left] using this
  have hz : (fun i => ((v.val (Fin.castAdd n i)).1, ((v.val (Fin.castAdd n i)).2 : Q[Γ]))) =
      z := by
    funext i
    simpa only [Function.comp_apply, Fin.append_left] using
      congrFun v.property (Fin.castAdd n i)
  refine ⟨h1, ?_, ?_⟩
  · have e : contractionCovarianceProduct (jetKernelOneStepCovariance J z) h.2.val =
        contractionCovarianceProduct (jetKernelOneStepCovariance J
          (fun i => ((v.val (Fin.castAdd n i)).1, ((v.val (Fin.castAdd n i)).2 : Q[Γ]))))
          h.2.val := by
      rw [hz]
    rw [e]
    exact h2
  · refine h3.trans (le_of_eq ?_)
    simp only [B, hlab, F, s]

end TiltedIsing.Impl.RG
