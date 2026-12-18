-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredForest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import Mathlib.Tactic

/-! # The common cell packet at each translated printed occurrence -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Test a restored printed field at the real inverse cell coordinate
of each translated site, retaining its original Majorana coefficient.
The formula also applies off the charge's integral sublattice. -/
@[expose] noncomputable def preparedParentRestoredCellFieldTest (D : InfraredShellData)
    {j n : ℕ} (q : Probe j n) (t : Position) (i : Fin n) : PlaneField →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ fun v : Leg =>
    let y := v.1 + t - chartCellSite (q.color i) 0
    let z : ℂ := ⟨((y.1 : ℝ) + y.2) / 2, ((y.1 : ℝ) - y.2) / 2⟩
    fermiPhase v.2 t * (chartMajoranaInverseEntry v.2 (q.color i) *
      (preparedParentCellPacket D (q.packet i) (q.color i)).value z)

/-- Resolve the original Majorana choice in a single external
occurrence before taking the product of the retained tests. -/
theorem preparedParent_restoredCellFieldTest_eq (D : InfraredShellData)
    {j n : ℕ} (hj : 1 ≤ j) (q : Probe j n) (t : Position) (i : Fin n) (F : PlaneField) :
    (∑ γ : Fin 4, fieldTest (preparedParentChargeProbe q (fun _ => γ)) i
      (printedFieldTranslate t F)) = preparedParentRestoredCellFieldTest D q t i F := by
  classical
  let L : PlaneField →ₗ[ℂ] ℂ :=
    ∑ γ : Fin 4, (fieldTest (preparedParentChargeProbe q (fun _ => γ)) i).comp
      (printedFieldTranslate t)
  have he : L = preparedParentRestoredCellFieldTest D q t i := by
    apply (Finsupp.basisSingleOne (R := ℂ) (ι := Leg)).ext
    intro v
    change L (planeFieldAt v) = preparedParentRestoredCellFieldTest D q t i (planeFieldAt v)
    simp only [L, LinearMap.sum_apply, LinearMap.comp_apply]
    simp_rw [printedFieldTranslate_at, map_smul, smul_eq_mul]
    simp only [fieldTest, preparedParentRestoredCellFieldTest,
      preparedParentChargeProbe, planeFieldAt, Finsupp.linearCombination_single, one_smul]
    rw [← Finset.mul_sum, Finset.sum_eq_single v.2]
    · have ht := preparedParentChargePacket_at_real_cell D hj
        (q.packet i) v.2 (q.color i) (v.1 + t)
      simpa only [eq_self_iff_true, ite_true] using congrArg (fermiPhase v.2 t * ·) ht
    · intro γ _ hγ
      exact ite_eq_right (Ne.symm hγ)
    · exact fun h => (h (Finset.mem_univ _)).elim
  simpa only [L, LinearMap.sum_apply, LinearMap.comp_apply] using DFunLike.congr_fun he F

/-- The charge sum at any ordered retained word uses the displayed
common cell test at each of its original field factors. -/
theorem preparedParent_orderedAnchor_chargeSum (D : InfraredShellData)
    {j n : ℕ} (hj : 1 ≤ j) (q : Probe j n) (F : Fin n → PlaneField) (t : Position) :
    (∑ γ : Fin n → Fin 4, preparedParentOrderedAnchorTest
      (preparedParentChargeProbe q γ) F t) =
      ∏ i, preparedParentRestoredCellFieldTest D q t i (F i) := by
  classical
  let f (i : Fin n) (γ : Fin 4) :=
    fieldTest (preparedParentChargeProbe q (fun _ => γ)) i (printedFieldTranslate t (F i))
  change (∑ γ : Fin n → Fin 4, ∏ i, f i (γ i)) = _
  rw [← Fintype.prod_sum]
  exact Finset.prod_congr rfl fun i _ => preparedParent_restoredCellFieldTest_eq D hj q t i (F i)

/-- For the all-slow word the exterior permutation signs are preserved
when the finite Majorana tests are transported to cell values. -/
theorem preparedParent_wordTest_chargeSum (D : InfraredShellData)
    {j n : ℕ} (hj : 1 ≤ j) (q : Probe j n) (F : Fin n → PlaneField) (t : Position) :
    (∑ γ : Fin n → Fin 4, wordTest (preparedParentChargeProbe q γ)
      (fun i => printedFieldTranslate t (F i))) =
      (Matrix.of fun i k => preparedParentRestoredCellFieldTest D q t k (F i)).det := by
  classical
  simp only [wordTest, Matrix.det_apply', Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.mul_sum]
  apply congrArg ((Equiv.Perm.sign σ : ℂ) * ·)
  exact preparedParent_orderedAnchor_chargeSum D hj q (F ∘ σ) t

/-- In the full signed forest test at one joint placement, replace
only the retained test factors by their cell values. Every original
prepared child, fast weight and insertion factorial is shared. -/
theorem preparedParent_chargeSignedForestAnchor_eq_cell (D : InfraredShellData)
    {s d j : ℕ} (hj : 1 ≤ j) (k : ℕ) (z : ℝ) (P : Fin (s + 1) → TreeWords)
    (q : Probe j (2 * (d + 1))) (t : Position) :
    let M (u : ∀ i, Fin (P i).length) := fun i => (P i).get (u i)
    let degree (u : ∀ i, Fin (P i).length) := fun i => (M u i).1
    let field (u : ∀ i, Fin (P i).length) (b : PlaneSlot (degree u)) := (M u b.1).2.field b.2
    (∑ γ : Fin (2 * (d + 1)) → Fin 4,
      preparedParentSignedForestAnchor k z P (preparedParentChargeProbe q γ) t) =
      (if s = 0 then
        (P 0).read fun u => if h : u.1 = d then
          (Matrix.of fun i l => preparedParentRestoredCellFieldTest D q t l ((h ▸ u.2) i)).det
          else 0
        else 0) +
        ((s + 1).factorial : ℂ)⁻¹ * ∑ u : ∀ i, Fin (P i).length,
          (∏ i, (M u i).2.weight) *
          ∑ α : PlaneSlot (degree u) → Fin 4,
            ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (degree u),
              preparedParentChargeFastWeight ⟨degree u, e, fun _ => (0, 0)⟩ k z α (field u) *
                ∏ i, preparedParentRestoredCellFieldTest D q t i
                  (preparedParentChargeComponent (α (e i)) (field u (e i))) := by
  classical
  intro M degree field
  simp only [preparedParentSignedForestAnchor, Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 1
  · by_cases hs : s = 0
    · simp only [hs, ite_true, TreeWords.anchorTest, TreeWords.read_eq_sum_get]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum]
      congr 1
      split_ifs with hd
      · exact preparedParent_wordTest_chargeSum D hj q _ t
      · exact Finset.sum_const_zero
    · simp [hs]
  · apply congrArg (((s + 1).factorial : ℂ)⁻¹ * ·)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    rw [← Finset.mul_sum, Finset.sum_comm]
    apply congrArg ((∏ i, (M u i).2.weight) * ·)
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    rw [← Finset.mul_sum]
    exact congrArg (preparedParentChargeFastWeight ⟨degree u, e, fun _ => (0, 0)⟩ k z α
      (field u) * ·) (preparedParent_orderedAnchor_chargeSum D hj q _ t)

end TiltedIsing.Impl.Reference.GMT17Printed
