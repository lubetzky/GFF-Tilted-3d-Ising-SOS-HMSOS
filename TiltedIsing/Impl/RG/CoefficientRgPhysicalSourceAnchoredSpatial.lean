-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredGluing
public import TiltedIsing.Impl.RG.CoefficientRgRawKernelEnvelope
import Mathlib.Tactic

/-! # The unpinned spatial sum with one anchored source endpoint -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

attribute [local instance] classicalFinDecidableEq

/-- The position weight of a kernel whose source is at the fixed lattice
site `u`, in the area normalization of the one-step majorant. -/
@[expose] noncomputable def sourceAnchoredAreaWeight (κ s : ℝ) {n : ℕ}
    (u : ℤ × ℤ) (x : Fin n → ℤ × ℤ) : ℝ :=
  (s ^ 2)⁻¹ * jetPositionWeight κ s (Fin.cons u x)

private theorem sourceAnchoredAreaWeight_translate (κ s : ℝ) {n : ℕ}
    (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    sourceAnchoredAreaWeight κ s 0 (fun j => x j + t) =
      sourceAnchoredAreaWeight κ s (-t) x := by
  have he : Fin.cons (0 : ℤ × ℤ) (fun j => x j + t) =
      fun j => (Fin.cons (-t) x : Fin (n + 1) → ℤ × ℤ) j + t := by
    funext j
    exact Fin.cases (by simp) (fun k => by simp) j
  rw [sourceAnchoredAreaWeight, he, sourceAnchoredAreaWeight, jetPositionWeight,
    jetPositionDiameter_translate]
  rfl

/-- The complete unpinned majorant with the source at zero is bounded
by the anchored mass of the marked child and the ordinary pinned masses.
Slice by the pivot of the marked child, place the source at the negative
of that pivot in each slice, and sum the slices using the marked mass
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem jetKernelOneStep_sourceAnchored_spatial_bound
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetKernelOneStepPairingData p)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (κ s R B : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (N : Fin (r + 1) → ℝ) (hN0 : ∀ i, 0 ≤ N i)
    (hOrd : ∀ i, i ≠ root →
      let mass (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0}) :=
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
      Summable mass ∧ ∑' y, mass y ≤ N i)
    (hMark :
      let mass (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) : ℝ :=
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖
      Summable mass ∧ ∑' y, mass y ≤ N root)
    (hRows : ∀ h y i,
      let row := jetKernelOneStepParentRow a g.value κ s root pivot h y i
      Summable row ∧ ∑' t, row t ≤ B) :
    let P := jetKernelOneStepCompleteMajorant a g.value K R
      (fun _ x => sourceAnchoredAreaWeight κ s 0 x)
    Summable P ∧ (∑' z, P z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        (R ^ (2 * (q - r)) * (∏ i, N i) * B ^ r) := by
  classical
  intro P
  let X := ℤ × ℤ
  let σ (i : Fin (r + 1)) := {y : Fin (a.words i).length → JetLeg × X //
    (y (pivot i)).2 = 0}
  let w (t : X) {m : ℕ} (x : Fin m → X) := sourceAnchoredAreaWeight κ s (-t) x
  let W (t : X) (i : Fin (r + 1)) (y : σ i) :=
    if i = root then w t (fun j => (y.val j).2)
    else (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2)
  let Kt (t : X) (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → X) :=
    if i = root then K i α (fun j => x j - x (pivot i) + t) else K i α x
  let hM (z : Fin (a.words root).length → JetLeg × X) :=
    sourceAnchoredAreaWeight κ s 0 (fun j => (z j).2) *
      ‖K root (fun j => (z j).1) (fun j => (z j).2)‖
  let e := pinnedTranslationEquiv (L := JetLeg) (X := X) (pivot root)
  have hMprod : Summable (hM ∘ e) := e.summable_iff.mpr hMark.1
  let mass (t : X) := ∑' y : σ root, (hM ∘ e) (y, t)
  have hmassS : Summable mass := hMprod.prod_symm.prod
  have hmass : (∑' t, mass t) ≤ N root := calc
    _ = ∑' u : σ root × X, (hM ∘ e) u := by
      calc
        _ = ∑' u : X × σ root, (hM ∘ e) u.swap := hMprod.prod_symm.tsum_prod.symm
        _ = _ := (Equiv.prodComm X (σ root)).tsum_eq (hM ∘ e)
    _ = ∑' z, hM z := e.tsum_eq hM
    _ ≤ _ := hMark.2
  let Nt (t : X) (i : Fin (r + 1)) := if i = root then mass t else N i
  have hweight {m : ℕ} (u : X) (x : Fin m → X) :
      0 ≤ sourceAnchoredAreaWeight κ s u x := by
    unfold sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hW (t : X) (i : Fin (r + 1)) (y : σ i) : 0 ≤ W t i y := by
    dsimp [W]
    split_ifs
    · exact hweight _ _
    · unfold jetPositionWeight
      positivity
  have hKcov (t : X) (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → X) (u : X) :
      ‖Kt t i α (fun j => x j + u)‖ = ‖Kt t i α x‖ := by
    by_cases hi : i = root
    · simp only [Kt, if_pos hi]
      apply congrArg norm
      apply congrArg (K i α)
      funext j
      abel
    · simpa only [Kt, if_neg hi] using hK i hi α x u
  have hNt (t : X) (i : Fin (r + 1)) :
      let F (y : σ i) := W t i y * ‖Kt t i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
      Summable F ∧ (∑' y, F y) ≤ Nt t i := by
    by_cases hi : i = root
    · subst i
      have heq (y : σ root) :
          W t root y * ‖Kt t root (fun j => (y.val j).1) (fun j => (y.val j).2)‖ =
            (hM ∘ e) (y, t) := by
        simp only [W, Kt, if_pos rfl, y.property, sub_zero]
        change _ = sourceAnchoredAreaWeight κ s 0 (fun j => (y.val j).2 + t) *
          ‖K root (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
        rw [sourceAnchoredAreaWeight_translate]
      simp only [heq, Nt, if_pos rfl, mass]
      exact ⟨hMprod.prod_symm.prod_factor t, le_rfl⟩
    · simpa only [W, Kt, Nt, if_neg hi] using hOrd i hi
  let row := jetKernelOneStepParentRow a g.value κ s root pivot
  have hrow0 : ∀ h y i x, 0 ≤ row h y i x := by
    intro h y i x
    unfold row jetKernelOneStepParentRow jetKernelOneStepLineWeight
    positivity
  let v := ((a.words root).get (pivot root))
  let Pinned := {y : Fin (q + q + n) → JetLeg × X // (y v).2 = 0}
  let E := (Equiv.prodComm X Pinned).trans (pinnedTranslationEquiv (L := JetLeg) (X := X) v)
  let C := (Nat.card (JetKernelOneStepAssignedWickTrees
    (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ)
  let A := C * R ^ (2 * (q - r)) * (∏ i ∈ Finset.univ.erase root, N i) * B ^ r
  have hA : 0 ≤ A := by
    dsimp [A, C]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hR _))
      (Finset.prod_nonneg fun i _ => hN0 i)) (pow_nonneg hB _)
  have hSlice (t : X) :
      Summable (fun y : Pinned => (P ∘ E) (t, y)) ∧
      (∑' y : Pinned, (P ∘ E) (t, y)) ≤ A * mass t := by
    have heq (y : Pinned) : (P ∘ E) (t, y) =
        jetKernelOneStepCompleteMajorant a g.value (Kt t) R (fun _ x => w t x) y.val := by
      change jetKernelOneStepCompleteMajorant a g.value K R
        (fun _ x => sourceAnchoredAreaWeight κ s 0 x) (configTranslate y.val t) = _
      have hcov :
          jetKernelOneStepCovariance g.value (fun i => configTranslate y.val t (Fin.castAdd n i)) =
          jetKernelOneStepCovariance g.value (fun i => y.val (Fin.castAdd n i)) := by
        funext i j
        exact g.translate t _ _
      have hin :
          ‖jetKernelOneStepInputProduct a K (configTranslate y.val t)‖ =
            ‖jetKernelOneStepInputProduct a (Kt t) y.val‖ := by
        simp only [jetKernelOneStepInputProduct, norm_prod]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = root
        · subst i
          have hy : (y.val ((a.words root).get (pivot root))).2 = 0 := y.property
          simp only [Kt, if_pos rfl, configTranslate, hy, sub_zero]
        · simpa only [Kt, if_neg hi, configTranslate] using hK i hi
            (fun j => (y.val ((a.words i).get j)).1) (fun j => (y.val ((a.words i).get j)).2) t
      unfold jetKernelOneStepCompleteMajorant
      rw [hcov, hin]
      exact congrArg (fun z => z * _ * _)
        (sourceAnchoredAreaWeight_translate κ s (fun i => (y.val (Fin.natAdd (q + q) i)).2) t)
    have hg := jetKernelOneStep_complete_spatial_bound_at_anchor a g.value (Kt t)
      (hKcov t) R hR (fun _ x => w t x) (fun _ x => hweight _ x) root pivot (W t) (Nt t)
      (hW t) (fun i => (hNt t i).1) (fun i => (hNt t i).2)
      row B hB hrow0 (fun h y i => (hRows h y i).1) (fun h y i => (hRows h y i).2) ?_
    · simp_rw [heq]
      refine ⟨hg.1, hg.2.trans_eq ?_⟩
      change C * (R ^ (2 * (q - ((r + 1) - 1))) * (∏ i, Nt t i) * B ^ ((r + 1) - 1)) = _
      rw [Nat.add_sub_cancel, ← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
      simp only [Nt, if_pos rfl]
      have he : ∏ i ∈ Finset.univ.erase root, (if i = root then mass t else N i) =
          ∏ i ∈ Finset.univ.erase root, N i :=
        Finset.prod_congr rfl fun i hi => if_neg (Finset.ne_of_mem_erase hi)
      rw [he]
      dsimp [A]
      ring
    · intro h y x
      dsimp only [row]
      have hp := jetKernelOneStep_parent_rows_product a g.value (fun u l m => g.translate u l m)
        κ s root pivot h y x
      dsimp only at hp
      refine (mul_le_mul_of_nonneg_right
        (jetKernelOneStep_scaled_sourceAnchored_weight_gluing a κ s hκ hs root pivot h y x (-t))
        (norm_nonneg _)).trans_eq ?_
      rw [mul_assoc, mul_comm (jetKernelOneStepHistoryLineWeight _ _ _ _ _), hp]
      congr 1
      · apply Finset.prod_congr (by ext i; simp)
        intro i _
        by_cases hi : i = root <;> simp [W, w, sourceAnchoredAreaWeight, hi]
      · exact Finset.prod_congr (by ext i; simp) (fun i _ => rfl)
  have hnonneg : 0 ≤ P ∘ E := fun u => by
    unfold P jetKernelOneStepCompleteMajorant jetKernelOneStepWickMajorant
    exact mul_nonneg (mul_nonneg (hweight _ _) (norm_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
  have houter : Summable (fun t : X => ∑' y : Pinned, (P ∘ E) (t, y)) :=
    (hmassS.mul_left A).of_nonneg_of_le
      (fun t => tsum_nonneg fun y => hnonneg (t, y)) (fun t => (hSlice t).2)
  have hprod : Summable (P ∘ E) :=
    (summable_prod_of_nonneg hnonneg).mpr ⟨fun t => (hSlice t).1, houter⟩
  refine ⟨E.summable_iff.mp hprod, ?_⟩
  rw [← E.tsum_eq P]
  change (∑' u, (P ∘ E) u) ≤ _
  rw [hprod.tsum_prod]
  refine (houter.tsum_le_tsum (fun t => (hSlice t).2) (hmassS.mul_left A)).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hmass hA).trans_eq ?_
  dsimp [A]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  ring

end TiltedIsing.Impl.RG
