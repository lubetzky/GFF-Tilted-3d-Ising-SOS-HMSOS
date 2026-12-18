-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerFixedAllocation
import TiltedIsing.Impl.RG.CoefficientRgSourceMergerWeight
import Mathlib.Tactic

/-! # Relative child configurations for a fixed physical Taylor allocation -/

public section

namespace TiltedIsing.Impl.RG

/-- For a fixed allocation of labelled sources to children, each complete
fermion configuration gives one relative configuration in each child
and one offset for each source. The remaining pivot tuple satisfies
every source equation. This reindexes the sum at fixed physical edges
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
@[expose] noncomputable def jetKernelOneStep_sourceAllocationEquiv
    {L X : Type*} [AddCommGroup X] {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin m → Fin r)
    (site : Fin m → X) :
    (Fin N → L × X) ≃
      (JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot ×
        Σ offset : Fin m → X, {x : Fin r → X // ∀ j, offset j + x (owner j) = site j}) :=
  (jetKernelOneStepWordEquiv a (L × X)).trans
    { toFun := fun z =>
        let x i := (z i (pivot i)).2
        (fun i => ⟨fun j => ((z i j).1, (z i j).2 - x i), sub_self _⟩,
          ⟨fun j => site j - x (owner j), ⟨x, fun j => sub_add_cancel _ _⟩⟩)
      invFun := fun u i j => (((u.1 i).val j).1, ((u.1 i).val j).2 + u.2.2.val i)
      left_inv := by
        intro z
        funext i j
        exact Prod.ext rfl (sub_add_cancel _ _)
      right_inv := by
        rintro ⟨y, offset, x⟩
        let w (i : Fin r) := ((y i).val (pivot i)).2 + x.val i
        have hw (i : Fin r) : w i = x.val i := by
          simp only [w, (y i).property, zero_add]
        apply Prod.ext
        · funext i
          apply Subtype.ext
          funext j
          refine Prod.ext rfl ?_
          change ((y i).val j).2 + x.val i - w i = ((y i).val j).2
          rw [hw, add_sub_cancel_right]
        · have he : (fun j => site j - w (owner j)) = offset := by
            funext j
            rw [hw, ← x.property j, add_sub_cancel_right]
          exact Sigma.subtype_ext he (funext hw) }

/-- The inverse allocation map returns the original word positions by
adding the child's absolute pivot, leaving all field labels unchanged. -/
theorem jetKernelOneStep_sourceAllocationEquiv_symm_word
    {L X : Type*} [AddCommGroup X] {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin m → Fin r)
    (site : Fin m → X)
    (y : JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot)
    (offset : Fin m → X) (x : {x : Fin r → X // ∀ j, offset j + x (owner j) = site j})
    (i : Fin r) (j : Fin (a.words i).length) :
    (jetKernelOneStep_sourceAllocationEquiv a pivot owner site).symm
      (y, ⟨offset, x⟩) ((a.words i).get j) =
      (((y i).val j).1, ((y i).val j).2 + x.val i) := by
  have he := (jetKernelOneStepWordEquiv a (L × X)).apply_symm_apply
    (fun k l => (((y k).val l).1, ((y k).val l).2 + x.val k))
  exact congrFun (congrFun he i) j

private theorem sourceMerger_fourierCoord_add (u v : ℤ × ℤ) :
    selectedPatchFourierCoord (u + v) =
      selectedPatchFourierCoord u + selectedPatchFourierCoord v := by
  ext <;> simp [selectedPatchFourierCoord, Prod.fst_add, Prod.snd_add, add_comm]

private theorem sourceMerger_fourierCoord_involutive (u : ℤ × ℤ) :
    selectedPatchFourierCoord (selectedPatchFourierCoord u) = u := by
  ext <;> simp [selectedPatchFourierCoord]

/-- For a fixed allocation, the norm of the physical Taylor input
product on the fibre is its relative child product. The edge type of
every source survives the change of coordinates, even if several
labelled sources coincide. The only input hypothesis is unit-modulus
covariance under simultaneous translation of the fields and sources
of a single child through the ordered kernel's Fourier chart
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem jetKernelOneStep_sourceAllocation_inputProduct_norm
    {r N m : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin m → Fin r) (e : Fin m → CoefficientRgEdge)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : ℤ × ℤ),
      ‖K i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ =
        ‖K i α x v‖)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (offset : Fin m → ℤ × ℤ)
    (x : {x : Fin r → ℤ × ℤ //
      ∀ j, offset j + x (owner j) = selectedPatchFourierCoord (e j).1}) :
    let z := (jetKernelOneStep_sourceAllocationEquiv a pivot owner
      (fun j => selectedPatchFourierCoord (e j).1)).symm (y, ⟨offset, x⟩)
    ‖jetKernelOneStepInputProduct a (fun i α u => K i α u (fun j => e j.val)) z‖ =
      ∏ i, ‖K i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2)
        (fun j => (selectedPatchFourierCoord (offset j.val), (e j.val).2))‖ := by
  intro z
  rw [jetKernelOneStepInputProduct, norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [z]
  simp_rw [jetKernelOneStep_sourceAllocationEquiv_symm_word]
  have hsite (j : {j : Fin m // owner j = i}) :
      ((selectedPatchFourierCoord (offset j.val) + selectedPatchFourierCoord (x.val i),
        (e j.val).2) : CoefficientRgEdge) = e j.val := by
    refine Prod.ext ?_ rfl
    change selectedPatchFourierCoord (offset j.val) + selectedPatchFourierCoord (x.val i) = (e j.val).1
    have hx := x.property j.val
    rw [congrArg x.val j.property] at hx
    rw [← sourceMerger_fourierCoord_add, hx, sourceMerger_fourierCoord_involutive]
  have ht := hK i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2)
    (fun j => (selectedPatchFourierCoord (offset j.val), (e j.val).2)) (x.val i)
  simpa only [hsite] using ht

/-- Every positive-degree physical source tuple has a pair of labels
realizing its Euclidean diameter. The lattice product norm in the Wick
rows pays the Euclidean weight after an absolute loss in its exponent
(the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
theorem jetKernelOneStep_sourceDiameterWeight_le_of_childMarks
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → ℤ × ℤ)
    (X : Fin (r + 1) → Set (ℝ × ℝ)) (hX : ∀ i, (X i).Finite)
    (hfields : ∀ j, rgIntegerDisplacement (z j) ∈ X (a.owner j))
    (e : Fin m → CoefficientRgEdge) (hm : m ≠ 0)
    (hmarks : ∀ j, rgIntegerDisplacement (selectedPatchFourierCoord (e j).1) ∈ ⋃ i, X i)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
            z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))) := by
  let f (ij : Fin m × Fin m) : ℝ :=
    momentumNorm (rgIntegerDisplacement ((e ij.1).1 - (e ij.2).1))
  have hf : (Finset.univ : Finset (Fin m × Fin m)).Nonempty :=
    ⟨(⟨0, Nat.pos_of_ne_zero hm⟩, ⟨0, Nat.pos_of_ne_zero hm⟩), Finset.mem_univ _⟩
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_mem_eq_sup' hf f
  have hij : coefficientRgEdgeTupleDiameter e =
      momentumNorm (rgIntegerDisplacement ((e i).1 - (e j).1)) := by
    rw [coefficientRgEdgeTupleDiameter, dite_eq_right hm]
    exact hmax
  let u := selectedPatchFourierCoord (e i).1
  let v := selectedPatchFourierCoord (e j).1
  let d := rgIntegerDisplacement (u - v)
  have hd : coefficientRgEdgeTupleDiameter e = momentumNorm d := by
    rw [hij]
    simp only [d, u, v, momentumNorm, rgIntegerDisplacement, selectedPatchFourierCoord,
      Prod.fst_sub, Prod.snd_sub, Int.cast_sub, Int.cast_neg]
    congr 1
    ring
  have hdle : s * coefficientRgEdgeTupleDiameter e ≤ 2 * (s * ‖d‖) := by
    rw [hd]
    have hnorm := momentumNorm_le_sqrt_two_mul_productNorm d
    have hroot : Real.sqrt 2 ≤ 2 := by
      rw [Real.sqrt_le_iff]
      norm_num
    exact (mul_le_mul_of_nonneg_left
      (hnorm.trans (mul_le_mul_of_nonneg_right hroot (norm_nonneg d))) hs).trans_eq (by ring)
  have hexp : Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) ≤
      jetKernelOneStepLineWeight κ s (u - v) := by
    unfold jetKernelOneStepLineWeight
    apply Real.exp_le_exp.mpr
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdle)
      (div_nonneg hκ (Real.sqrt_nonneg _))).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsqrt : Real.sqrt (2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    change κ / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (s * ‖d‖)) =
      κ * Real.sqrt (s * ‖d‖)
    field_simp [hsqrt]
  exact hexp.trans
    (jetKernelOneStep_sourceDistance_le_of_childMarks a h root z X hX hfields
      u v (hmarks i) (hmarks j) κ s hκ hs)

end TiltedIsing.Impl.RG
