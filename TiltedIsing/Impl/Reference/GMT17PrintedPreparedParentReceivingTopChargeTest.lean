-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChildLowForm
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopChargeBalance
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPreparedResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
import Mathlib.Tactic

/-! # Charge cancellation on the full incoming plateau of the top child -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

open Classical in
private theorem word_response_eq_sum_points (d : ℕ)
    (T : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (M : WeightedWord) (h : M.1 = d) :
    M.2.weight * T (h ▸ M.2.field) =
      ∑ u : ∀ i, {v : Leg // v ∈ (M.2.field i).support},
        (M.2.weight * ∏ i, M.2.field i (u i).val) *
          T (fun i => planeFieldAt
            (u (Fin.cast (congrArg (fun k => 2 * (k + 1)) h.symm) i)).val) := by
  obtain ⟨m, M⟩ := M
  change m = d at h
  subst m
  let W (u : ∀ i, {v : Leg // v ∈ (M.field i).support}) :=
    M.weight * (∏ i, M.field i (u i).val) * T (fun i => planeFieldAt (u i).val)
  change M.weight * T M.field = ∑ u, W u
  have hf (i) : M.field i = ∑ b : {v : Leg // v ∈ (M.field i).support},
      M.field i b.val • planeFieldAt b.val := by
    calc
      M.field i = ∑ b ∈ (M.field i).support, M.field i b • planeFieldAt b := by
        simpa only [Finsupp.sum, planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using
          (Finsupp.sum_single (M.field i)).symm
      _ = _ := Finset.sum_subtype (M.field i).support (fun _ => Iff.rfl) _
  conv_lhs => rw [show M.field = _ from funext hf]
  rw [T.map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by
    simp only [T.map_smul_univ, smul_eq_mul, W, mul_assoc]

private theorem TreeWords.response_eq_sum_pointSector (F : TreeWords) (d : ℕ)
    (T : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    let I := {v : TreeWordPointIndex F // (F.get v.1).1 = d}
    F.response d T = ∑ v : I, v.val.coefficient * T (fun i =>
      planeFieldAt (v.val.2 (Fin.cast (congrArg (fun k => 2 * (k + 1)) v.property.symm) i)).val) := by
  classical
  intro I
  let Q (k : Fin F.length) := ∀ i, {v : Leg // v ∈ ((F.get k).2.field i).support}
  let J := {k : Fin F.length // (F.get k).1 = d}
  let e : I ≃ Σ k : J, Q k.val := Equiv.subtypeSigmaEquiv Q (fun k => (F.get k).1 = d)
  rw [← e.symm.sum_comp, Fintype.sum_sigma]
  change F.sumWords (fun M => if h : M.1 = d then M.2.weight * T (h ▸ M.2.field) else 0) = _
  rw [F.sumWords_eq_sum_get]
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  let eJ : {k : Fin F.length // k ∈ Finset.univ.filter (fun k => (F.get k).1 = d)} ≃ J :=
    Equiv.subtypeEquivRight fun k => by simp
  rw [← eJ.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [TreeWordPointIndex.coefficient]
  exact word_response_eq_sum_points d T (F.get k.val) k.property

private theorem cellCharge_linear_test_eq_at {R : ℝ} {α : Fin 4} (φ : JetLowFunction R α)
    (t : Position) (v : Leg) :
    let L : PlaneField →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ fun b : Leg =>
      let y := chartChargeCoordinate α b.1
      φ.value ⟨y.1, y.2⟩
    L (printedColorMap (printedChargeRow α) (printedFieldTranslate t (planeFieldAt v))) =
      preparedParentCellPointTest φ v t := by
  intro L
  have hc (b : Leg) :
      printedColorMap (printedChargeRow α) (planeFieldAt b) =
        chartMajoranaInverseEntry b.2 α • planeFieldAt (b.1, 0) := by
    classical
    rw [printedColorMap_at, Finset.sum_eq_single 0]
    · simp [printedChargeRow]
    · intro γ _ hγ
      simp [printedChargeRow, hγ]
    · simp
  rw [printedFieldTranslate_at, (printedColorMap (printedChargeRow α)).map_smul, hc,
    L.map_smul, L.map_smul]
  simp only [smul_eq_mul, L, planeFieldAt, Finsupp.linearCombination_single, one_mul,
    preparedParentCellPointTest, mul_assoc]

/-- At each placement and each physical anchor, the finite original
prepared point sum of a top child vanishes on an unbalanced packet.
The packet values can range over the entire incoming plateau, and the
claim holds separately at every retained permutation. -/
theorem printedPreparedTopChild_pointSector_eq_zero_of_unbalanced
    (D : InfraredShellData) (a w z : ℝ) (τ : ShellTree 0) (p : τ.Positions 0) (t : Position)
    (d : ℕ) (α : Fin (2 * (d + 1)) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (φ : JetLowFamily (chartCellSamplingRadius D 1) (2 * (d + 1)))
    (π : Equiv.Perm (Fin (2 * (d + 1)))) :
    let F := (τ.words a 0 (fun _ => (w, 0)) 0 p).flatMap (prepareWord z)
    let I := {v : TreeWordPointIndex F // (F.get v.1).1 = d}
    let leg (v : I) (i : Fin (2 * (d + 1))) :=
      (v.val.2 (Fin.cast (congrArg (fun k => 2 * (k + 1)) v.property.symm) i)).val
    (∑ v : I, v.val.coefficient * ∏ i,
      preparedParentCellPointTest (φ i (α i)) (leg v (π.symm i)) t) = 0 := by
  classical
  intro F I leg
  let β := α ∘ π
  let L (i : Fin (2 * (d + 1))) : PlaneField →ₗ[ℂ] ℂ :=
    Finsupp.linearCombination ℂ fun b : Leg =>
      let y := chartChargeCoordinate (β i) b.1
      (φ (π i) (β i)).value ⟨y.1, y.2⟩
  let T := (MultilinearMap.mkPiAlgebra ℂ (Fin (2 * (d + 1))) ℂ).compLinearMap L
  let A (i : Fin (2 * (d + 1))) := printedColorMap (printedChargeRow (β i))
  let H := T.compLinearMap A
  let G := H.compLinearMap (fun _ => printedFieldTranslate t)
  have hβ : ¬ InfraredBalancedLabels β := by
    intro hb
    apply hα
    have hcount (b : ℕ) :
        (Finset.univ.filter fun i => (β i).val % 2 = b).card =
          (Finset.univ.filter fun i => (α i).val % 2 = b).card := by
      apply Finset.card_bij (fun i _ => π i)
      · simp [β]
      · intro i _ j _ hij
        exact π.injective hij
      · intro i hi
        exact ⟨π.symm i, by simpa [β] using hi, π.apply_symm_apply _⟩
    unfold InfraredBalancedLabels at hb ⊢
    simpa only [hcount] using hb
  have hzero : TreeWords.response F d G = 0 := by
    have h := printedPreparedTopChild_translate_response a w z τ p t d H
    change TreeWords.response ((τ.words a 0 (fun _ => (w, 0)) t p).flatMap (prepareWord z)) d H =
      TreeWords.response (F.map (translatePrintedWord t)) d H at h
    rw [response_map_translatePrintedWord] at h
    rw [← h]
    exact printedPreparedTopChild_response_eq_zero_of_unbalanced a w z τ p t d β hβ T
  rw [TreeWords.response_eq_sum_pointSector] at hzero
  refine (Finset.sum_congr rfl fun v _ => congrArg (v.val.coefficient * ·) ?_).trans hzero
  let B (i : Fin (2 * (d + 1))) :=
    preparedParentCellPointTest (φ i (α i)) (leg v (π.symm i)) t
  calc
    _ = ∏ i, B (π i) := (Equiv.prod_comp π B).symm
    _ = _ := by
      simp only [B, G, H, T, A, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply, Equiv.symm_apply_apply]
      exact Finset.prod_congr rfl fun i _ =>
        (cellCharge_linear_test_eq_at (φ (π i) (α (π i))) t (leg v i)).symm

/-- The full original incoming top-child point series has sum zero in
each unbalanced charge sector on the whole sampling plateau. Fixed-tree
mass and summability of the first packet justify grouping by the
physical anchor and the original placements. -/
theorem printedPreparedTopChild_ordered_hasSum_zero_of_unbalanced
    (D : InfraredShellData) (a w z : ℝ) (τ : ShellTree 0)
    (d : ℕ) (α : Fin (2 * (d + 1)) → Fin 4) (hα : ¬ InfraredBalancedLabels α)
    (φ : JetLowFamily (chartCellSamplingRadius D 1) (2 * (d + 1))) (hφ : φ.SummableFirst)
    (π : Equiv.Perm (Fin (2 * (d + 1)))) :
    let P := PrintedPreparedChildSector a 0 (fun _ => (w, 0)) w z (.inr τ) (2 * d + 1)
    let leg (p : P) (i : Fin (2 * (d + 1))) :=
      branchPointLeg p.val (Fin.cast p.property.symm i)
    HasSum (fun p : P × Position => p.1.val.2.coefficient * ∏ i,
      preparedParentCellPointTest (φ i (α i)) (leg p.1 (π.symm i)) p.2) 0 := by
  classical
  intro P leg
  let s : ShellHistory 0 := fun _ => (w, 0)
  let F (p : τ.Positions 0) := (τ.words a 0 s 0 p).flatMap (prepareWord z)
  let I (p : τ.Positions 0) := {v : TreeWordPointIndex (F p) // ((F p).get v.1).1 = d}
  let Q := Σ pt : Position × τ.Positions 0, I pt.2
  let e : Q ≃ P × Position :=
    { toFun := fun ⟨⟨t, p⟩, v⟩ => (⟨⟨p, v.val⟩, by
        change 2 * (((F p).get v.val.1).1 + 1) = (2 * d + 1) + 1
        rw [v.property]
        rfl⟩, t)
      invFun := fun ⟨⟨⟨p, v⟩, h⟩, t⟩ => ⟨(t, p), ⟨v, by
        change 2 * (((F p).get v.1).1 + 1) = (2 * d + 1) + 1 at h
        change ((F p).get v.1).1 = d
        omega⟩⟩
      left_inv := by rintro ⟨⟨t,p⟩, v⟩; rfl
      right_inv := by rintro ⟨⟨⟨p,v⟩, h⟩, t⟩; rfl }
  let g (p : P × Position) := p.1.val.2.coefficient * ∏ i,
    preparedParentCellPointTest (φ i (α i)) (leg p.1 (π.symm i)) p.2
  have hZ (i : Fin 1) : 1 + (s i).2 ≠ 0 := by simp [s]
  have hD (i : Fin 1) : dressingDefined i.val (s i).2 := by
    simp [s, dressingDefined]
  have hg : Summable g :=
    (printedPreparedInheritedChild_ordered_hasSum D a 0 s hZ hD w z τ
      (2 * d + 1) α φ hφ π.symm).2.summable
  have hv (pt : Position × τ.Positions 0) : (∑ v : I pt.2, g (e ⟨pt, v⟩)) = 0 := by
    exact printedPreparedTopChild_pointSector_eq_zero_of_unbalanced
      D a w z τ pt.2 pt.1 d α hα φ π
  have H : (∑' p, g p) = 0 := by
    rw [← e.tsum_eq g]
    change (∑' p : Q, (g ∘ e) p) = 0
    rw [(hg.comp_injective e.injective).tsum_sigma]
    simp only [Function.comp_apply, tsum_fintype, hv, tsum_zero]
  exact H ▸ hg.hasSum

/-- The sampled shell-one child evaluates to the full signed original
shell-zero placement series on the common incoming plateau. The charge
sum is unrestricted because the original ordered point series is zero
in the unbalanced sectors. The external factorial occurs once. -/
theorem printedPreparedSampledTopChild_lowForm_eq_full_charge_sum
    (D : InfraredShellData) (a w z : ℝ) (τ : ShellTree 0) (d : ℕ)
    (φ : JetLowFamily (chartCellSamplingRadius D 1) (2 * (d + 1))) (hφ : φ.SummableFirst) :
    let s : ShellHistory 0 := fun _ => (w, 0)
    let P := PrintedPreparedChildSector a 0 s w z (.inr τ) (2 * d + 1) × Position
    let leg (p : P) (i : Fin (2 * (d + 1))) :=
      branchPointLeg p.1.val (Fin.cast p.1.property.symm i)
    (printedPreparedSampledChildKernel D a 0 s w z (.inr τ)).lowForm (2 * d) φ =
      ((2 * (d + 1)).factorial : ℂ)⁻¹ *
        ∑ α : Fin (2 * (d + 1)) → Fin 4,
          ∑ π : Equiv.Perm (Fin (2 * (d + 1))), (Equiv.Perm.sign π : ℂ) *
            ∑' p : P, p.1.val.2.coefficient * ∏ i,
              preparedParentCellPointTest (φ i (α i)) (leg p (π.symm i)) p.2 := by
  classical
  intro s P leg
  have hZ (i : Fin 1) : 1 + (s i).2 ≠ 0 := by simp [s]
  have hD (i : Fin 1) : dressingDefined i.val (s i).2 := by simp [s, dressingDefined]
  rw [printedPreparedSampledChildKernel_lowForm_inherited D a 0 s hZ hD w z τ (2 * d) φ hφ]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  by_cases hα : InfraredBalancedLabels α
  · rw [if_pos hα]
    rfl
  · rw [if_neg hα]
    symm
    apply Finset.sum_eq_zero
    intro π _
    rw [(printedPreparedTopChild_ordered_hasSum_zero_of_unbalanced D a w z τ d α hα φ hφ π).tsum_eq,
      mul_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
