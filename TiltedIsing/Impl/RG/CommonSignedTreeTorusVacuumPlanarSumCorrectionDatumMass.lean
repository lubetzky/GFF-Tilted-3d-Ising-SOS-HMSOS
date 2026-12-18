-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedAssembly
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionDatumLimit
import Mathlib.Tactic

/-! # Sum the positive correction envelope on the retained-word carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Sum the absolute values before combining compatible histories or
retained permutations. In particular a unary correction contributes
every one of its original history rows to this envelope. -/
@[expose] noncomputable def vacuumPlanarCorrectionDatumEnvelope
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (E : (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) : ℝ :=
  ∑' j, ‖correctionAlternatingHistoryRow a g E α x j‖

private theorem vacuumPlanar_correctionPerm_norm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

/-- The rooted count also ensures absolute convergence of the inner
histories at a fixed retained word. This keeps the positive fiber mass
available before any signed contraction is evaluated. -/
theorem vacuumPlanarCorrectionDatum_histories_summable_of_rootedMass
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (E : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (κ : ℝ) {s : ℝ} (hs : 0 < s) (pin : Fin n) (z : CorrectionRetainedWord pin m)
    (σ : Equiv.Perm (Fin n))
    (h : Summable (correctionRootedHistoryMass a g E κ s (σ.symm pin))) :
    Summable (fun j => ‖correctionRetainedHistoryRow a g (E z.2)
      ((Prod.fst ∘ z.1.val) ∘ σ) ((Prod.snd ∘ z.1.val) ∘ σ) j‖) := by
  let k := σ.symm pin
  let w := correctionRetainedWordPerm pin m σ z
  let C := correctionCompleteWordEquiv q k m
  let J := (Fin (q+q) → JetLeg × Pt) × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let e (j : J) : CorrectionRootedHistories a k m := (C (w,j.1),j.2)
  have he : Function.Injective e := by
    intro j j' hj
    have hfirst := Prod.mk.inj (C.injective (congrArg Prod.fst hj))
    exact Prod.ext hfirst.2 (congrArg (fun u : CorrectionRootedHistories a k m => u.2) hj)
  have hw : 0 < correctionRetainedWordWeight κ s z := by
    unfold correctionRetainedWordWeight
    positivity
  apply (summable_mul_left_iff hw.ne').mp
  apply (h.comp_injective he).congr
  intro j
  have hC : C.symm (e j).1 = (w,j.1) := C.symm_apply_apply _
  change correctionRootedHistoryMass a g E κ s k (e j) = _
  unfold correctionRootedHistoryMass
  dsimp only
  rw [show (correctionCompleteWordEquiv q k m).symm (e j).1 = _ from hC,
    show (e j).2 = j.2 from rfl, correctionRetainedWordWeight_perm]
  rfl

/-- Rooted correction counts bound the envelope after summing over
the complete retained word and every source offset. The permutation
average keeps the same bound, with its original factorial. -/
theorem vacuumPlanarCorrectionDatumEnvelope_mass_le_of_rootedHistories
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (E : (Fin m → Pt) → (i : Fin (r+1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (κ : ℝ) {s : ℝ} (hs : 0 < s) (pin : Fin n) (B : ℝ)
    (h : ∀ j : Fin n, Summable (correctionRootedHistoryMass a g E κ s j) ∧
      (∑' u, correctionRootedHistoryMass a g E κ s j u) ≤ B) :
    let row (z : CorrectionRetainedWord pin m) :=
      correctionRetainedWordWeight κ s z * vacuumPlanarCorrectionDatumEnvelope a g (E z.2)
        (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
    Summable row ∧ (∑' z, row z) ≤ B := by
  intro row
  let Z := CorrectionRetainedWord pin m
  let J := (Fin (q+q) → JetLeg × Pt) × JetKernelOneStepWickHistories a.blackVertex a.whiteVertex
  let R (σ : Equiv.Perm (Fin n)) (z : Z) (j : J) :=
    correctionRetainedHistoryRow a g (E z.2) ((Prod.fst ∘ z.1.val) ∘ σ)
      ((Prod.snd ∘ z.1.val) ∘ σ) j
  let mass (σ : Equiv.Perm (Fin n)) (u : Z × J) :=
    correctionRetainedWordWeight κ s u.1 * ‖R σ u.1 u.2‖
  have hMass (σ : Equiv.Perm (Fin n)) : Summable (mass σ) ∧ (∑' u, mass σ u) ≤ B := by
    let k := σ.symm pin
    let e : Z × J ≃ CorrectionRootedHistories a k m :=
      (Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr
        ((Equiv.prodCongr (correctionRetainedWordPerm pin m σ) (Equiv.refl _)).trans
          (correctionCompleteWordEquiv q k m)) (Equiv.refl _))
    have hEq (u : Z × J) : mass σ u = correctionRootedHistoryMass a g E κ s k (e u) := by
      have he : (correctionCompleteWordEquiv q k m).symm (e u).1 =
          (correctionRetainedWordPerm pin m σ u.1, u.2.1) :=
        (correctionCompleteWordEquiv q k m).symm_apply_apply _
      have hj : (e u).2 = u.2.2 := rfl
      unfold correctionRootedHistoryMass
      dsimp only
      rw [he, hj, correctionRetainedWordWeight_perm]
      rfl
    rw [show mass σ = correctionRootedHistoryMass a g E κ s k ∘ e from funext hEq]
    exact ⟨e.summable_iff.mpr (h k).1, (e.tsum_eq _).le.trans (h k).2⟩
  have hweight (z : Z) : 0 < correctionRetainedWordWeight κ s z := by
    unfold correctionRetainedWordWeight
    positivity
  let M (σ : Equiv.Perm (Fin n)) (z : Z) := ∑' j : J, mass σ (z,j)
  have hM (σ : Equiv.Perm (Fin n)) := (summable_prod_of_nonneg
    (fun u : Z × J => mul_nonneg (hweight u.1).le (norm_nonneg (R σ u.1 u.2)))).mp (hMass σ).1
  let D (z : Z) := (n.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), M σ z
  have hD : Summable D :=
    (summable_sum (s := Finset.univ) (fun σ _ => (hM σ).2)).mul_left _
  have heq (z : Z) : row z = D z := by
    have hf (σ : Equiv.Perm (Fin n)) : Summable (fun j : J => ‖R σ z j‖) :=
      (summable_mul_left_iff (hweight z).ne').mp ((hM σ).1 z)
    have hrow (u : Equiv.Perm (Fin n) × J) :
        ‖correctionAlternatingHistoryRow a g (E z.2) (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val) u‖ =
          (n.factorial : ℝ)⁻¹ * ‖R u.1 z u.2‖ := by
      simp only [R, correctionAlternatingHistoryRow, norm_mul, norm_inv, Complex.norm_natCast,
        vacuumPlanar_correctionPerm_norm, mul_one]
    have hSeries : Summable (fun u : Equiv.Perm (Fin n) × J =>
        (n.factorial : ℝ)⁻¹ * ‖R u.1 z u.2‖) :=
      (summable_prod_of_nonneg (fun u : Equiv.Perm (Fin n) × J =>
        mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (norm_nonneg (R u.1 z u.2)))).mpr
        ⟨fun σ => (hf σ).mul_left _, Summable.of_finite⟩
    unfold row vacuumPlanarCorrectionDatumEnvelope D M
    simp_rw [hrow]
    rw [hSeries.tsum_prod, tsum_fintype]
    simp only [mass, tsum_mul_left, ← Finset.mul_sum]
    ring
  rw [show row = D from funext heq]
  refine ⟨hD, ?_⟩
  unfold D
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => (hM σ).2)]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * ∑ _σ : Equiv.Perm (Fin n), B := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro σ _
      rw [← (hMass σ).1.tsum_prod]
      exact (hMass σ).2
    _ = B := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
        ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

end TiltedIsing.Impl.RG.Packet3

