-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedInput

/-! # Summing the mixed comparison over the histories of a word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed score of a lifted word with a sourced root. The bulk pivots
determine the bulk periods, so the remaining shifts in the torus term are
only those of sourced children. Both residual integrals keep their own
covariance. -/
@[expose] noncomputable def sourcedMixedWordScore
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (MJ : Matrix (Fin q) (Fin q) ℂ)
    (v : Fin (q + q + n) → L × (ℤ × ℤ)) : ℂ :=
  let C := jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i))
  let S := ∑' ξ : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i,
    jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v)
  ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
    sourcedHistoryCoeff a h *
      (S * sourcedTreeLines a G h v * sourcedResidualIntegral a h MJ -
        jetKernelOneStepInputProduct a K v * sourcedTreeLines a G h v *
          sourcedResidualIntegral a h C)

/-- Sum the per-history mixed identity with the signed BBF coefficient of
each history. Absolute summability of the planar product suffices, with no
absolute image sum of an unpinned bulk child. -/
theorem sourcedMixedWord_sub_hasSum_of_rows_of_tree
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (hroot : m root ≠ 0)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (htranslate : ∀ i, m i = 0 → ∀ β y t, K i β (fun j => y j + t) = K i β y)
    (w : Fin (q + q + n) → L × Q[Γ]) (MJ : Matrix (Fin q) (Fin q) ℂ)
    (B : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℝ) :
    let X := SourcedWordFiber Γ w
    let base i := infraredTorusImageEquiv Γ ((w ((a.words i).get (pivot i))).2, 0)
    let K₀ i β x := if m i = 0 ∧ x (pivot i) ≠ base i then 0 else K i β x
    let F (v : X) := jetKernelOneStepInputProduct a K₀ v.val
    let U := jetKernelOneStepInputProduct a Kq w
    let T h (v : X) := sourcedTreeLines a G h v.val
    Summable (fun v => ‖F v‖) → HasSum F U →
    (∀ h (v : X),
      let t (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
        T h (sourcedFiberShift Γ a w η.val v)
      Summable (fun η => ‖t η‖) ∧
        HasSum t (contractionCovarianceProduct MJ h.2.val) ∧ (∑' η, ‖t η‖) ≤ B h) →
    (∀ h, Summable (fun v : X => ‖jetKernelOneStepInputProduct a K v.val * T h v‖)) →
    (∀ h (v : X), ‖sourcedResidualIntegral a h
      (jetKernelOneStepCovariance G (fun i => v.val (Fin.castAdd n i)))‖ ≤ 1) →
    Summable (fun v : X => ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖) ∧
      HasSum (fun v : X => sourcedMixedWordScore Γ a K G root m MJ v.val)
        (U * renormalizedVertexCumulant a MJ -
          ∑' v : X, finiteVolumeBBFLiftedWordBulk a K G v.val) := by
  intro X base K₀ F U T hF hU htree hproduct hI
  let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let I (h : H) (v : X) := sourcedResidualIntegral a h
    (jetKernelOneStepCovariance G (fun i => v.val (Fin.castAdd n i)))
  let P (h : H) (v : X) := jetKernelOneStepInputProduct a K v.val * T h v * I h v
  let c := sourcedHistoryCoeff a
  have hP (h : H) : Summable (fun v => ‖P h v‖) :=
    (hproduct h).of_nonneg_of_le (fun v => norm_nonneg _) (fun v => by
      rw [show P h v = (jetKernelOneStepInputProduct a K v.val * T h v) * I h v from rfl,
        norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hI h v))
  have hcase (h : H) := sourcedMixedTree_sub_hasSum_of_input_of_tree Γ a K root m hroot
    htranslate pivot w (T h) (I h) U (contractionCovarianceProduct MJ h.2.val)
    (sourcedResidualIntegral a h MJ) (B h) hF hU (htree h) (hP h)
  have hbulk (v : X) : finiteVolumeBBFLiftedWordBulk a K G v.val = ∑ h : H, c h * P h v := by
    rw [finiteVolumeBBFLiftedWordBulk, sourced_cumulant_eq_histories a heven, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun h _ => ?_)
    simp only [P, I, T, c, sourcedTreeLines]
    ring
  have hnorm (h : H) := (hP h).mul_left ‖c h‖
  have hbulkSummable : Summable (fun v : X => ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖) := by
    refine (summable_sum (s := (Finset.univ : Finset H)) (fun h _ => hnorm h)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun v => ?_)
    rw [hbulk]
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun h : H => c h * P h v)
  refine ⟨hbulkSummable, ?_⟩
  rw [sourced_cumulant_eq_histories a heven, Finset.mul_sum, tsum_congr hbulk,
    Summable.tsum_finsetSum (fun h _ => (hP h).of_norm.mul_left (c h)),
    ← Finset.sum_sub_distrib]
  have htotal := hasSum_sum (s := (Finset.univ : Finset H))
    (fun h _ => (hcase h).mul_left (c h))
  convert htotal using 1
  · ext v
    rfl
  · refine Finset.sum_congr rfl (fun h _ => ?_)
    rw [tsum_mul_left]
    ring

/-- Regroup the mixed word scores over the finite internal quotient tuples
and the unrestricted planar fibre of the retained fields. -/
theorem sourcedMixedContraction_sub_periodized_eq_scoreSum_of_tree
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (Kq : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ) (J : L × Q[Γ] → L × Q[Γ] → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (hroot : m root ≠ 0)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (htranslate : ∀ i, m i = 0 → ∀ β y t, K i β (fun j => y j + t) = K i β y)
    (α : Fin n → L) (x : Fin n → Q[Γ])
    (B : (Fin (q + q) → L × Q[Γ]) →
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex → ℝ) :
    let w (z : Fin (q + q) → L × Q[Γ]) := Fin.append z (fun i => (α i, x i))
    let X z := SourcedWordFiber Γ (w z)
    let base z i := infraredTorusImageEquiv Γ (((w z) ((a.words i).get (pivot i))).2, 0)
    let K₀ z i β y := if m i = 0 ∧ y (pivot i) ≠ base z i then 0 else K i β y
    let F z (v : X z) := jetKernelOneStepInputProduct a (K₀ z) v.val
    let MJ z := jetKernelOneStepCovariance J z
    (∀ z, Summable (fun v => ‖F z v‖) ∧ HasSum (F z) (jetKernelOneStepInputProduct a Kq (w z))) →
    (∀ z h (v : X z),
      let t (η : {η : Fin (r + 1) → Γ // η root = 0}) :=
        sourcedTreeLines a G h (sourcedFiberShift Γ a (w z) η.val v).val
      Summable (fun η => ‖t η‖) ∧
        HasSum t (contractionCovarianceProduct (MJ z) h.2.val) ∧ (∑' η, ‖t η‖) ≤ B z h) →
    (∀ z h, Summable (fun v : X z =>
      ‖jetKernelOneStepInputProduct a K v.val * sourcedTreeLines a G h v.val‖)) →
    (∀ z h (v : X z), ‖sourcedResidualIntegral a h
      (jetKernelOneStepCovariance G (fun i => v.val (Fin.castAdd n i)))‖ ≤ 1) →
    jetKernelOneStepNormalizedContraction a J Kq α x -
      (∑' y : {y : Fin n → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i},
        jetKernelOneStepNormalizedContraction a G K α y.val) =
      jetKernelOneStepDatumNormalization a * (∑ z, ∑' v : X z,
        sourcedMixedWordScore Γ a K G root m (MJ z) v.val) := by
  intro w X base K₀ F MJ hF htree hproduct hI
  let W (v : Fin (q + q + n) → L × (ℤ × ℤ)) :=
    sourcedMixedWordScore Γ a K G root m
      (jetKernelOneStepCovariance J (fun i => ((v (Fin.castAdd n i)).1,
        ((v (Fin.castAdd n i)).2 : Q[Γ])))) v
  have hw z := sourcedMixedWord_sub_hasSum_of_rows_of_tree Γ a heven K Kq G root m hroot
    pivot htranslate (w z) (MJ z) (B z) (hF z).1 (hF z).2 (htree z) (hproduct z) (hI z)
  have hW z (v : X z) : W v.val = sourcedMixedWordScore Γ a K G root m (MJ z) v.val := by
    have hz : (fun i => ((v.val (Fin.castAdd n i)).1,
        ((v.val (Fin.castAdd n i)).2 : Q[Γ]))) = z := by
      funext i
      have hi := congrFun v.property (Fin.castAdd n i)
      simpa only [w, jetKernelOneStepOccurrences, Function.comp_apply, Fin.append_left] using hi
    simp only [W, hz, MJ]
  have hbulk z : Summable (fun v : X z => ‖finiteVolumeBBFLiftedWordBulk a K G v.val‖) :=
    (hw z).1
  have hword z : finiteVolumeBBFLiftedWordBulk a Kq J (jetKernelOneStepOccurrences z α x) -
      (∑' v : X z, finiteVolumeBBFLiftedWordBulk a K G v.val) =
      ∑' v : X z, W v.val := by
    rw [tsum_congr (hW z)]
    have htorus : finiteVolumeBBFLiftedWordBulk a Kq J (jetKernelOneStepOccurrences z α x) =
        jetKernelOneStepInputProduct a Kq (w z) * renormalizedVertexCumulant a (MJ z) := by
      simp only [finiteVolumeBBFLiftedWordBulk, w, MJ, jetKernelOneStepOccurrences, Fin.append_left]
    rw [htorus]
    exact (hw z).2.tsum_eq.symm
  have h := sourcedNormalizedContraction_sub_periodized_of_wordDefect Γ a K G Kq J α x W hbulk hword
  refine h.trans (congrArg (jetKernelOneStepDatumNormalization a * ·) ?_)
  exact Finset.sum_congr rfl (fun z _ => tsum_congr (hW z))

/-- Split the score into the unshifted residual difference and the sourced
child shifts with at least one nonzero period. -/
theorem sourcedMixedWordScore_eq_split_of_summable
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (MJ : Matrix (Fin q) (Fin q) ℂ)
    (v : Fin (q + q + n) → L × (ℤ × ℤ)) :
    let C := jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i))
    let Z := (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i
    let f (ξ : Z) :=
      jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v)
    Summable f →
    sourcedMixedWordScore Γ a K G root m MJ v =
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        sourcedHistoryCoeff a h * sourcedTreeLines a G h v *
          (jetKernelOneStepInputProduct a K v *
            (sourcedResidualIntegral a h MJ - sourcedResidualIntegral a h C) +
            (∑' ξ : Z, if ∃ i, (ξ i).val ≠ 0 then f ξ else 0) *
              sourcedResidualIntegral a h MJ) := by
  intro C Z f hf
  let zeroShift : Z := fun _ => ⟨0, fun _ => rfl⟩
  have hzero : f zeroShift = jetKernelOneStepInputProduct a K v := by
    unfold f
    congr 1
    funext j
    simp [sourcedChildShift, zeroShift]
  have hsum : HasSum (fun ξ : Z => if ∃ i, (ξ i).val ≠ 0 then f ξ else 0)
      ((∑' ξ, f ξ) - f zeroShift) := by
    refine (hf.hasSum.sub (hasSum_ite_eq zeroShift (f zeroShift))).congr_fun (fun ξ => ?_)
    by_cases h : ∃ i, (ξ i).val ≠ 0
    · have hne : ξ ≠ zeroShift := fun he => by
        obtain ⟨i, hi⟩ := h
        exact hi (congrArg (fun ξ : Z => (ξ i).val) he)
      simp [h, hne]
    · have he : ξ = zeroShift := funext (fun i => Subtype.ext
        (by
          change (ξ i).val = 0
          by_contra hne
          exact h ⟨i, hne⟩))
      subst ξ
      simp [h]
  have hf' : (∑' ξ, f ξ) = jetKernelOneStepInputProduct a K v +
      (∑' ξ : Z, if ∃ i, (ξ i).val ≠ 0 then f ξ else 0) := by
    rw [hsum.tsum_eq, hzero]
    ring
  unfold sourcedMixedWordScore
  refine Finset.sum_congr rfl (fun h _ => ?_)
  change sourcedHistoryCoeff a h *
      ((∑' ξ, f ξ) * sourcedTreeLines a G h v * sourcedResidualIntegral a h MJ -
        jetKernelOneStepInputProduct a K v * sourcedTreeLines a G h v *
          sourcedResidualIntegral a h C) = _
  rw [hf']
  ring

end TiltedIsing.Impl.RG
