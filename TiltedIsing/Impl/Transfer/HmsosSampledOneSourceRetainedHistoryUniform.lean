-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedHistoryPhysicalMass
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCutoffUniform
import Mathlib.Tactic

/-! # Uniform retained sampling mass on the adapted charts -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators

/-- For a fixed actual Wick configuration, the retained cutoff difference
has an absolutely summable output position bounded by the union weight
of the same child sites. The anchor is the source site in the marked
child. The result uses the true retained slot and keeps the source
coordinate in the output norm (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGMarkedChildSites_retainedDifference_sum_uniform {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ κ, 0 ≤ κ → κ ≤ κ₀ → ∀ (j : ℕ) {r q n : ℕ}
      (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
      (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ))
      (root : Fin (r + 1)) (source : ℤ × ℤ) (i : Fin n),
      a.owner (Fin.natAdd (q + q) i) = root →
      let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
      let s := infraredScale D.shell j
      let S := ⋃ v, sourceRGMarkedChildSites a z root source v
      let K (x : ℤ × ℤ) :=
        shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
      let F (x : ℤ × ℤ) :=
        jetPositionWeight κ s (Fin.cons source (Function.update y i x)) *
          ‖K (y i - x) - K (source - x)‖
      Summable F ∧ ∑' x, F x ≤
        Real.exp (κ * Real.sqrt (s * Metric.diam S)) *
          (C * (s * ‖rgIntegerDisplacement (y i - source)‖)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hcutoff⟩ := jetAdaptedExternalCutoff_retainedDifference_sum_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff κ hκ hκle j r q n a z root source i hi y s S K F
  have hB : Bornology.IsBounded S := by
    apply ((Set.finite_range (fun l => rgIntegerDisplacement (z l).2)).union
      (Set.finite_singleton (rgIntegerDisplacement source))).isBounded.subset
    intro u hu
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hu
    rcases hl with ⟨v, _, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl (Set.mem_range_self v)
    · exact Or.inr rfl
  have hSource : rgIntegerDisplacement source ∈ S :=
    Set.mem_iUnion.mpr ⟨root, Or.inr ⟨rfl, rfl⟩⟩
  have hY (l : Fin n) : rgIntegerDisplacement (y l) ∈ S :=
    Set.mem_iUnion.mpr ⟨a.owner (Fin.natAdd (q + q) l), Or.inl ⟨_, rfl, rfl⟩⟩
  let d := y i - source
  have hd : source + d = y i := by dsimp only [d]; abel
  have hother (l : Fin (n + 1)) (_ : l ≠ i.succ) :
      rgIntegerDisplacement ((Fin.cons source y : Fin (n + 1) → ℤ × ℤ) l) ∈ S :=
    Fin.cases hSource hY l
  have hmark : rgIntegerDisplacement (source + d) ∈ S := by
    rw [hd]
    exact Set.mem_iUnion.mpr ⟨root, Or.inl ⟨Fin.natAdd (q + q) i, hi, rfl⟩⟩
  have h := hcutoff D hDM hDJ hCutoff κ hκ hκle j (Fin.cons source y) i.succ source d S hB hSource hmark hother
  have he (x : ℤ × ℤ) :
      Function.update (Fin.cons source y : Fin (n + 1) → ℤ × ℤ) i.succ x =
        Fin.cons source (Function.update y i x : Fin n → ℤ × ℤ) := by
    funext l
    refine Fin.cases ?_ (fun k => ?_) l
    · rw [Function.update_of_ne ((Fin.succ_ne_zero i).symm)]
      rfl
    · by_cases hk : k = i
      · subst k
        rw [Function.update_self, Fin.cons_succ, Function.update_self]
      · rw [Function.update_of_ne (fun he => hk (Fin.succ_injective _ he)),
          Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hk]
  dsimp only at h
  simpa only [hd, he, F, K, s, d] using h

/-- At a fixed Wick history, sum the sampled output site together with the
child configurations and their anchors. The retained difference charges
only the marked child's first moment. In the term where a contracted
leg has already moved on a selected line, its row is translated before
taking the anchor sum (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGRetainedHistory_spatialSum_of_moment_uniform {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ (j : ℕ) {κ c₁ : ℝ} {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ → κ ≤ κ₀ →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (moved : Option {i : Fin (r + 1) // i ≠ root}) (source : ℤ × ℤ) (slot : Fin n),
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root) →
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let b i := jetKernelOneStepParentBlackSlot a h root i
        let w i := jetKernelOneStepParentWhiteSlot a h root i
        let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
          (fun e : ForestPair (Fin (r + 1)) => e.1.2) h.1.val
        let P := renormalizedAnchorParent G (wickSpanningTrees_isTree h.1.property).connected root
        let childBlack i := a.owner (b i) = i.val
        let K (z : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement z)
        (∀ i, moved = some i → P i = root) →
        ∀ (M : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (Fin.natAdd (q + q) slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (M i y * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else M i y * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i y, 0 ≤ M i y) →
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1).val
            let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
            let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
            let m i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
            (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
              ‖K (y slot - u.2) - K (source - u.2)‖) *
              (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) * ∏ i, M i (u.1.1 i)
          Summable F ∧ (∑' u, F u) ≤ C * (∏ i, N i) *
            ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hcutoff⟩ := sourceRGMarkedChildSites_retainedDifference_sum_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ g s S hκ r q n a h root pivot moved source slot hslot Y X b w G P childBlack K
    hm M N charge A hM hMass F
  let parent i := if childBlack i then w i else b i
  let shift (y : (i : Fin (r + 1)) → Y i) (i : {i : Fin (r + 1) // i ≠ root}) :=
    if moved = some i then source - (jetKernelOneStepRelativeOccurrence a pivot y (parent i)).2 else 0
  have hc (y : Y root) : 0 ≤ charge y := mul_nonneg S.scale_pos.le (norm_nonneg _)
  have hA (i : Fin (r + 1)) (y : Y i) : 0 ≤ A i y := by
    unfold A
    split
    · exact mul_nonneg (mul_nonneg (hM i y) (Real.exp_nonneg _)) (hc _)
    · exact mul_nonneg (hM i y) (Real.exp_nonneg _)
  have hF (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) : 0 ≤ F u := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hM i (u.1.1 i))
  let B (v : ((i : Fin (r + 1)) → Y i) × X) := ∑' t, F (v, t)
  have hB (v) : 0 ≤ B v := tsum_nonneg fun t => hF (v, t)
  have hfiber (y : (i : Fin (r + 1)) → Y i) (x : X) :
      Summable (fun t => F ((y, x), t)) ∧
        B (y, x) ≤ C * (∏ i, A i (y i)) *
          ∏ i, jetKernelOneStepParentRow a g.value κ s root pivot h y i
            (x.val i.val - x.val (P i) - shift y i) := by
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm (y, x)).val
    let U := Real.exp (κ * Real.sqrt (s * Metric.diam
      (⋃ i, sourceRGMarkedChildSites a z root source i)))
    let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
    let v i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
    let L := ∏ i, s ^ 2 * ‖g.value (l i) (v i)‖
    let m := ∏ i, M i (y i)
    have hL : 0 ≤ L := Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hm₀ : 0 ≤ m := Finset.prod_nonneg fun i _ => hM i (y i)
    have hcut := hcutoff D hDM hDJ hCutoff κ S.kappa_nonneg hκ j a z root source slot hslot
    have hcharge : s * ‖rgIntegerDisplacement ((z (Fin.natAdd (q + q) slot)).2 - source)‖ =
        charge (y root) := by
      rw [sourceRGRetainedDisplacement_eq_markedChild a root pivot y x source slot hslot]
      unfold charge jetKernelOneStepRelativeOccurrence
      have transport (k l : Fin (r + 1)) (hkl : k = l) (i : Fin (a.words k).length) :
          (y k).val i = (y l).val (Fin.cast (congrArg (fun v => (a.words v).length) hkl) i) := by
        cases hkl
        rfl
      rw [transport _ _ hslot]
    dsimp only at hcut
    rw [hcharge] at hcut
    refine ⟨(hcut.1.mul_right L).mul_right m, ?_⟩
    change (∑' t, _ * L * m) ≤ _
    rw [tsum_mul_right, tsum_mul_right]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcut.2 hL) hm₀).trans ?_
    have hrow := sourceRGOrdinaryHistory_afterSelectedMove_unionWeight_le
      g a h root pivot y x moved source κ s S.kappa_nonneg S.scale_pos.le hm
    let W (i : Fin (r + 1)) := if i = root then jetPositionWeight κ s
      (Fin.cons source (fun k => ((y i).val k).2)) else jetPositionWeight κ s (fun k => ((y i).val k).2)
    have hchild (i : Fin (r + 1)) :
        A i (y i) = (M i (y i) * W i) * (if i = root then charge (y root) else 1) := by
      by_cases hi : i = root
      · subst i
        simp [A, W]
      · simp [A, W, hi]
    have hprod : (∏ i, A i (y i)) = m * (∏ i, W i) * charge (y root) := by
      simp only [hchild, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ite_true, m]
    change U * (C * charge (y root)) * L * m ≤ _
    calc
      _ = (C * charge (y root) * m) * (U * L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrow (mul_nonneg (mul_nonneg hC.le (hc _)) hm₀)
      _ = _ := by rw [hprod]; dsimp only [W, shift]; ring
  obtain ⟨hBs, hBsum⟩ := sourceRGOrdinaryHistory_spatialSum_of_markedMass
    S a h root pivot shift A N B C hC.le hA hMass hB (fun y x => (hfiber y x).2)
  have hFs : Summable F := (summable_prod_of_nonneg hF).mpr
    ⟨fun v => (hfiber v.1 v.2).1, hBs⟩
  exact ⟨hFs, hFs.tsum_prod.trans_le hBsum⟩

/-- The signed centered contraction times the retained sampling difference
is summable in both the sampled and integrated positions. The residual
Gram factor multiplies the product of ordinary endpoint masses and the
single marked first moment. The parent rows and the residual Gram
vectors can use distinct numerical scales (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGRetainedHistory_centeredSpatialSum_of_rows_and_moment_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (_hcontracted : a.owner contracted = root)
        (source : ℤ × ℤ) (slot : Fin n)
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root),
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let K (z : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement z)
        ∀ (M : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (Fin.natAdd (q + q) slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (M i y * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else M i y * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i y, 0 ≤ M i y) →
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1).val
            let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
            let z' := Function.update z contracted ((z contracted).1, source)
            let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
              g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
            (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
              ‖K (y slot - u.2) - K (source - u.2)‖) *
              ((s ^ 2) ^ r *
                ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V‖) *
              ∏ i, M i (u.1.1 i)
          Summable F ∧ (∑' u, F u) ≤
            (cΓ * sGram) ^ (q - h.1.val.toList.length) *
              (C * (∏ i, N i) * ∏ _i : {i : Fin (r + 1) // i ≠ root}, (c₁ * s)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsum⟩ := sourceRGRetainedHistory_spatialSum_of_moment_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ κGram sGram cGram cΓ g s T S hκ hs r q n a h root pivot contracted hcontracted source slot hslot
    Y X K M N charge A hM hMass F
  obtain ⟨moved, hm⟩ := sourceRGRetainedHistory_exists_selectedMove a h root contracted
  have hmove := fun z => sourceRGRetainedHistory_centeredValue_le_of_gram
    (s := s) S a h root contracted hcontracted z source moved hm
  have hsample := hsum D hDM hDJ hCutoff j T hκ a h root pivot moved source slot hslot
    (hmove (fun _ => ((0, JetMultiIndex.zero), 0))).1 M N hM hMass
  obtain ⟨hB, hBsum⟩ := hsample
  let G := (cΓ * sGram) ^ (q - h.1.val.toList.length)
  have hG : 0 ≤ G := pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _
  have hpoint (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :
      0 ≤ F u := by
    dsimp only [F]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
      (mul_nonneg (pow_nonneg (sq_nonneg _) _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hM i (u.1.1 i))
  let B (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm u.1).val
    let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
    let b i := jetKernelOneStepParentBlackSlot a h root i
    let w i := jetKernelOneStepParentWhiteSlot a h root i
    let childBlack i := a.owner (b i) = i.val
    let l i := ((z (b i)).1, if moved = some i ∧ ¬ childBlack i then source else (z (b i)).2)
    let m i := ((z (w i)).1, if moved = some i ∧ childBlack i then source else (z (w i)).2)
    (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
      ‖K (y slot - u.2) - K (source - u.2)‖) *
      (∏ i, s ^ 2 * ‖g.value (l i) (m i)‖) * ∏ i, M i (u.1.1 i)
  change Summable B at hB
  change (∑' u, B u) ≤ _ at hBsum
  have hmajor := hB.mul_left G
  have hle (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) : F u ≤ G * B u := by
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
      a root pivot).symm u.1).val
    have hgram : sourceShellHistoryGramBudget sGram cΓ (z ∘ sourceBlackBlock q n)
        (z ∘ sourceWhiteBlock q n) h.2.val ≤ G := by
      unfold sourceShellHistoryGramBudget
      exact mul_le_of_le_one_right hG (pow_le_one₀ S.scale_pos.le hs)
    have hbound := (hmove z).2
    have h := hbound.trans (mul_le_mul_of_nonneg_left hgram
      (Finset.prod_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (norm_nonneg _)))
    dsimp only [F, B]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)))
      (Finset.prod_nonneg fun i _ => hM i (u.1.1 i))).trans_eq ?_
    simp only [jetPositionWeight, z]
    ring
  have hF : Summable F := hmajor.of_nonneg_of_le hpoint hle
  refine ⟨hF, (hF.tsum_le_tsum hle hmajor).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hBsum hG

/-- The retained sampling part is absolutely summable over all rooted
positions and Wick histories. The same endpoint masses and shell
constants apply to every history, so the bound has the actual Wick
assignment count. The Gram scale can differ from the spatial scale (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGRetainedHistories_centeredSpatialSum_of_rows_and_moment_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (source : ℤ × ℤ) (slot : Fin n),
        a.owner contracted = root →
        (hslot : a.owner (Fin.natAdd (q + q) slot) = root) →
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let K (z : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement z)
        ∀ (M : (i : Fin (r + 1)) → Y i → ℝ) (N : Fin (r + 1) → ℝ),
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (Fin.natAdd (q + q) slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (M i y * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else M i y * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i y, 0 ≤ M i y) →
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
              (u : (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1).val
            let y (l : Fin n) := (z (Fin.natAdd (q + q) l)).2
            let z' := Function.update z contracted ((z contracted).1, source)
            let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
              g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
            (jetPositionWeight κ s (Fin.cons source (Function.update y slot u.2)) *
              ‖K (y slot - u.2) - K (source - u.2)‖) *
              ((s ^ 2) ^ r *
                ‖sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V‖) *
              ∏ i, M i (u.1.1 i)
          Summable (fun u => ∑ h, F h u) ∧
            (∑' u, ∑ h, F h u) ≤
              (Nat.card (JetKernelOneStepAssignedWickTrees
                (fun v => Nat.card {j : Fin q ⊕ Fin q //
                  Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((cΓ * sGram) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsum⟩ := sourceRGRetainedHistory_centeredSpatialSum_of_rows_and_moment_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ κGram sGram cGram cΓ g s T S hκ hs r q n a root pivot contracted source slot hcontracted hslot
    Y X K M N charge A hM hMass F
  have hN (i : Fin (r + 1)) : 0 ≤ N i := by
    refine (tsum_nonneg (g := A i) ?_).trans (hMass i).2
    intro y
    unfold A
    split
    · exact mul_nonneg (mul_nonneg (hM i y) (Real.exp_nonneg _))
        (mul_nonneg T.scale_pos.le (norm_nonneg _))
    · exact mul_nonneg (hM i y) (Real.exp_nonneg _)
  apply jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex F
  · exact mul_nonneg (pow_nonneg (mul_nonneg S.gram_pos.le S.scale_pos.le) _)
      (mul_nonneg (mul_nonneg hC.le (Finset.prod_nonneg fun i _ => hN i))
        (pow_nonneg (mul_nonneg T.line_pos.le T.scale_pos.le) _))
  · intro h
    exact (hsum D hDM hDJ hCutoff j T S hκ hs a h root pivot contracted hcontracted source slot hslot M N hM hMass).1
  · intro h
    have hlen : h.1.val.toList.length = r := by
      have hc := wickSpanningTrees_card h.1.property
      simp only [Fintype.card_fin] at hc
      rw [Finset.length_toList]
      omega
    have hh := (hsum D hDM hDJ hCutoff j T S hκ hs a h root pivot contracted hcontracted source slot hslot M N hM hMass).2
    simpa only [hlen, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel] using hh

/-- The positive counted history estimate bounds the signed sampling
coefficients before grouping them by output sites. Thus the sampled
mass required by the low-field representative can use the actual
endpoint multipliers and an arbitrary unit Wick sign, also with distinct
Gram and spatial scales
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
private theorem sourceRGRetainedHistories_signedSampleMass_of_rows_and_moment_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (source : ℤ × ℤ) (slot : Fin n),
        a.owner contracted = root →
        (hslot : a.owner (sourceRetainedBlock q n slot) = root) →
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
        let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
        let U := (((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)
        let K (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        ∀ (E : (i : Fin (r + 1)) → Y i → ℂ) (N : Fin (r + 1) → ℝ)
          (sign : H → ℂ), (∀ h, ‖sign h‖ = 1) →
          let charge (y : Y root) := s *
            ‖rgIntegerDisplacement ((y.val (Fin.cast (congrArg (fun i => (a.words i).length) hslot)
              (a.wordSlot (sourceRetainedBlock q n slot)))).2 - source)‖
          let A (i : Fin (r + 1)) (y : Y i) :=
            if hi : i = root then
              (‖E i y‖ * jetPositionWeight κ s (Fin.cons source (fun l => (y.val l).2))) *
                charge (hi ▸ y)
            else ‖E i y‖ * jetPositionWeight κ s (fun l => (y.val l).2)
          (∀ i, Summable (A i) ∧ (∑' y, A i y) ≤ N i) →
          let F (u : U × H) :=
            let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
              a root pivot).symm u.1.1).val
            let y (l : Fin n) := (z (sourceRetainedBlock q n l)).2
            let z' := Function.update z contracted ((z contracted).1, source)
            let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
              g.value (z' (sourceBlackBlock q n k)) (z' (sourceWhiteBlock q n v))
            let h := u.2
            let coef := sign h * (K (y slot - u.1.2) - K (source - u.1.2)) *
              (((s ^ 2) ^ r : ℝ) : ℂ) *
              sourceShellHistoryValue h.1.val a.blackVertex a.whiteVertex h.2.val V *
              ∏ i, E i (u.1.1.1 i)
            jetPositionWeight κ s (Fin.cons source (Function.update y slot u.1.2)) * ‖coef‖
          Summable F ∧
            (∑' u, F u) ≤
              (Nat.card (JetKernelOneStepAssignedWickTrees
                (fun v => Nat.card {j : Fin q ⊕ Fin q //
                  Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
                ((cΓ * sGram) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hcount⟩ := sourceRGRetainedHistories_centeredSpatialSum_of_rows_and_moment_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ κGram sGram cGram cΓ g s T S hκ hs r q n a root pivot contracted source slot hcontracted hslot
    Y X H U K E N sign hsign charge A hA F
  have bound := hcount D hDM hDJ hCutoff j T S hκ hs a root pivot contracted source slot hcontracted hslot
    (fun i y => ‖E i y‖) N (fun _ _ => norm_nonneg _) hA
  let _ : Fintype H := inferInstance
  have hF (u : U × H) : 0 ≤ F u := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have huv : Summable (fun u : U => ∑ h : H, F (u,h)) ∧
      (∑' u : U, ∑ h : H, F (u,h)) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((cΓ * sGram) ^ (q - r) * (C * (∏ i, N i) * (c₁ * s) ^ r)) := by
    simpa only [F, s, K, sourceRetainedBlock, Fin.natAddEmb_apply, norm_mul, norm_prod, hsign, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sq_nonneg s) r), mul_assoc] using bound
  have hg : Summable F :=
    (summable_prod_of_nonneg hF).mpr ⟨fun _ => (hasSum_fintype _).summable,
      by simpa only [tsum_fintype] using huv.1⟩
  refine ⟨hg, ?_⟩
  rw [hg.tsum_prod]
  simpa only [tsum_fintype] using huv.2

/-- The one-retained sampling term at source zero is summable over the
full occurrence positions, the sampling site and the Wick histories. The
marked input pays the displacement by its spatial reserve. Ordinary inputs
use pinned masses and the physical output has precisely one inverse-area
factor (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistories_physicalSampleMass_of_rows_uniform
    {M J : ℝ} (hM : 0 ≤ M) (hJ : 0 ≤ J) :
    ∃ C κ₀ : ℝ, 0 < C ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData), ‖D.A.toContinuousLinearMap‖ ≤ M →
      ‖D.A.symm.toContinuousLinearMap‖ ≤ J → (D.shell.dStar : ℝ) ≤ 1 →
      ∀ (j : ℕ) {κ c₁ κGram sGram cGram cΓ : ℝ}
        {g : JetKernelOneStepPairingData D.shell.p},
        let s := infraredScale D.shell j
        SourceRGTreeRowControl g κ s c₁ →
        JetKernelTreeShellControl g κGram sGram cGram cΓ →
        κ ≤ κ₀ → sGram ≤ 1 →
        ∀ {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
        (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
        (contracted : Fin (q + q + n)) (slot : Fin n),
        a.owner contracted = root → a.owner (sourceRetainedBlock q n slot) = root →
        ∀ {b : ℝ}, 0 < b →
        ∀ (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
          (Fin (a.words i).length → ℤ × ℤ) → ℂ),
        (∀ i, i ≠ root → ∀ α x t, ‖K i α (fun f => x f + t)‖ = ‖K i α x‖) →
        ∀ (N : Fin (r + 1) → ℝ),
        let coeff (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :=
          (((s ^ 2)⁻¹ : ℝ) : ℂ) * K i (fun f => (y f).1) (fun f => (y f).2)
        let Y (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
          (y (pivot i)).2 = 0}
        let ordinary (i : Fin (r + 1)) (y : Y i) :=
          ‖coeff i y.val‖ * jetPositionWeight κ s (fun f => (y.val f).2)
        (∀ i, i ≠ root → Summable (ordinary i) ∧ (∑' y, ordinary i y) ≤ N i) →
        let κ' := κ + b * Real.sqrt (Real.sqrt 2)
        let marked (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
          ‖coeff root y‖ * jetPositionWeight κ' s (Fin.cons (0 : ℤ × ℤ) (fun f => (y f).2))
        Summable marked →
        let H := JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
        let cutoff (x : ℤ × ℤ) :=
          shellInverseFourierInterpolation (jetAdaptedExternalCutoff D j) (rgIntegerDisplacement x)
        let F (u : (((Fin (q + q + n) → JetLeg × (ℤ × ℤ)) × (ℤ × ℤ)) × H)) :=
          let sample := sourceRGRetainedHistorySample g a u.2 cutoff κ s
            u.1.1 contracted slot 0 u.1.2
          (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ * ‖jetKernelOneStepInputProduct a K u.1.1‖
        Summable F ∧
          (∑' u, F u) ≤
            ((Nat.card (JetKernelOneStepAssignedWickTrees
              (fun v => Nat.card {f : Fin q ⊕ Fin q //
                Sum.elim a.blackVertex a.whiteVertex f = v})) : ℝ) *
              ((cΓ * sGram) ^ (q - r) *
                (C * (2 / b ^ 2) * (∏ i ∈ Finset.univ.erase root, N i) * (c₁ * s) ^ r))) *
            ∑' y, marked y := by
  classical
  obtain ⟨C, κ₀, hC, hκ₀, hsample⟩ := sourceRGRetainedHistories_signedSampleMass_of_rows_and_moment_uniform hM hJ
  refine ⟨C, κ₀, hC, hκ₀, ?_⟩
  intro D hDM hDJ hCutoff j κ c₁ κGram sGram cGram cΓ g s T S hκ hsGram r q n a root pivot contracted slot
    hcontracted hslot b hb K hK N coeff Y ordinary hOrd κ' marked hMarked H cutoff F
  let X := {x : Fin (r + 1) → ℤ × ℤ // x root = 0}
  let U := ((((i : Fin (r + 1)) → Y i) × X) × (ℤ × ℤ)) × H
  let e := sourceRGMarkedPivotSiteEquiv (H := H) a root pivot
  let count : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun v => Nat.card {f : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex f = v}))
  let B := count * ((cΓ * sGram) ^ (q - r) *
    (C * (2 / b ^ 2) * (∏ i ∈ Finset.univ.erase root, N i) * (c₁ * s) ^ r))
  let massAt (t : ℤ × ℤ) (y : Y root) :=
    ‖coeff root (configTranslate y.val t)‖ *
      jetPositionWeight κ' s (Fin.cons (-t) (fun f => (y.val f).2))
  have hnorm (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × (ℤ × ℤ)) :
      ‖coeff i y‖ = (s ^ 2)⁻¹ * ‖K i (fun f => (y f).1) (fun f => (y f).2)‖ := by
    simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (sq_nonneg s))]
  let kernel (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
    ‖K root (fun f => (y f).1) (fun f => (y f).2)‖
  have hMass : Summable (fun y => (s ^ 2)⁻¹ * kernel y *
      jetPositionWeight κ' s (Fin.cons (0 : ℤ × ℤ) (fun f => (y f).2))) := by
    simpa only [marked, hnorm] using hMarked
  obtain ⟨hAt, _, _⟩ := sourceRGCenteredPivotMass_of_markedMass (pivot root) κ' s
    (fun y => (s ^ 2)⁻¹ * kernel y) (by simpa only [mul_comm] using hMass)
  have hfiber (t : ℤ × ℤ) :
      Summable (fun u : U => F (e (t, u))) ∧
        (∑' u : U, F (e (t, u))) ≤ B * ∑' y, massAt t y := by
    let E (i : Fin (r + 1)) (y : Y i) :=
      coeff i (configTranslate y.val (if i = root then t else 0))
    let Nt (i : Fin (r + 1)) := if i = root then (2 / b ^ 2) * ∑' y, massAt t y else N i
    let picked := Fin.cast (congrArg (fun i => (a.words i).length) hslot)
      (a.wordSlot (sourceRetainedBlock q n slot))
    let charge (y : Y root) := s * ‖rgIntegerDisplacement ((y.val picked).2 - (-t))‖
    have ht : Summable (massAt t) := by
      simpa only [massAt, hnorm, kernel, configTranslate, mul_comm] using hAt t
    have hmom := sourceRGRetainedHistory_sampleMoment_of_rootMass
      (fun y : Y root => fun f => (y.val f).2) picked (-t) κ T.scale_pos hb (M := ∑' y, massAt t y) (E root)
    have hAtEq (y : Y root) : ‖E root y‖ * jetPositionWeight κ' s
        (Fin.cons (-t) (fun f => (y.val f).2)) = massAt t y := by
      simp [E, massAt]
    have hroot := hmom
      (ht.congr fun y => (hAtEq y).symm)
      (le_of_eq (tsum_congr hAtEq))
    have hInputs (i : Fin (r + 1)) :
        let A (y : Y i) := if hi : i = root then
          (‖E i y‖ * jetPositionWeight κ s (Fin.cons (-t) (fun f => (y.val f).2))) *
            charge (hi ▸ y)
          else ‖E i y‖ * jetPositionWeight κ s (fun f => (y.val f).2)
        Summable A ∧ (∑' y, A y) ≤ Nt i := by
      by_cases hi : i = root
      · subst i
        simpa only [charge, Nt, dite_eq_left rfl, dite_true, ite_true] using hroot
      · have hzero (y : Y i) : configTranslate y.val (0 : ℤ × ℤ) = y.val := by
          funext f
          simp [configTranslate]
        simpa only [dite_eq_right hi, Nt, ite_eq_right hi, E, hzero, ordinary] using hOrd i hi
    have hLocal := hsample D hDM hDJ hCutoff j T S hκ hsGram a root pivot contracted (-t) slot hcontracted hslot
      E Nt (fun _ => 1) (fun _ => norm_one) hInputs
    let Q (u : U) :=
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm u.1.1).val
      let sites (l : Fin n) := (z (sourceRetainedBlock q n l)).2
      let moved := Function.update z contracted ((z contracted).1, -t)
      let V : Matrix (Fin q) (Fin q) ℂ := fun k v =>
        g.value (moved (sourceBlackBlock q n k)) (moved (sourceWhiteBlock q n v))
      jetPositionWeight κ s (Fin.cons (-t) (Function.update sites slot u.1.2)) *
        ‖(1 : ℂ) * (cutoff (sites slot - u.1.2) - cutoff (-t - u.1.2)) *
          ((((s ^ 2) ^ r : ℝ) : ℂ)) *
          sourceShellHistoryValue u.2.1.val a.blackVertex a.whiteVertex u.2.2.val V *
          ∏ i, E i (u.1.1.1 i)‖
    have hQ : Summable Q ∧ (∑' u : U, Q u) ≤ count *
        ((cΓ * sGram) ^ (q - r) * (C * (∏ i, Nt i) * (c₁ * s) ^ r)) := hLocal
    have hEq (u : U) : F (e (t, u)) = Q u := by
      rcases u with ⟨⟨⟨y, x⟩, site⟩, h⟩
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := ℤ × ℤ)
        a root pivot).symm (y, x)).val
      let sample := sourceRGRetainedHistorySample g a h cutoff κ s (configTranslate z t)
        contracted slot 0 (site + t)
      change (s ^ 2)⁻¹ * sample.1 * ‖sample.2‖ *
        ‖jetKernelOneStepInputProduct a K (configTranslate z t)‖ = _
      rw [sourceRGRetainedHistory_sample_reindexPivot g a h root pivot contracted slot cutoff
        κ T.scale_pos K hK t site y x]
      dsimp only [Q, sourceRGRetainedHistorySample]
      simp only [norm_mul, norm_prod, hnorm, E, configTranslate, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (sq_nonneg s) r), one_mul]
      ac_rfl
    have hprod : (∏ i, Nt i) =
        (∏ i ∈ Finset.univ.erase root, N i) * ((2 / b ^ 2) * ∑' y, massAt t y) := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
      congr 1
      · exact Finset.prod_congr rfl fun i hi => ite_eq_right (Finset.ne_of_mem_erase hi)
      · exact ite_eq_left rfl
    simp_rw [hEq]
    exact ⟨hQ.1, hQ.2.trans_eq (by rw [hprod]; dsimp [B]; ring)⟩
  have hF (u : _) : 0 ≤ F u := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.mpr (sq_nonneg s))
      (Real.exp_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨hSummable, hBound⟩ := sourceRGCenteredPivotSum_of_markedMass (pivot root) κ' s kernel
    (F ∘ e) (fun u => hF (e u)) B hMass (by
      simpa only [Function.comp_apply, massAt, hnorm, kernel, configTranslate] using hfiber)
  refine ⟨e.summable_iff.mp hSummable, ?_⟩
  rw [← e.tsum_eq F]
  simpa only [Function.comp_apply, marked, hnorm, kernel] using hBound

end TiltedIsing.Impl.RG
