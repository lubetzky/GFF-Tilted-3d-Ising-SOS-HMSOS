-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletOutputPin
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Summation over the complete absolute output chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

/-- Varying the pinned quotient site lets its period shifts run through the
whole planar lattice. The tree differences and the other output legs still
sum independently, so the complete physical output mass costs one full
row for each exterior leg (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingLiftedLines_allOutputMass_le_of_rows
    {T : RGTorusShape} {m k : ℕ} {n : Fin (m + 1) → ℕ}
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (row col : Fin S.toList.length → Σ v, Fin (n v))
    (hends : ∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (l : Fin (k + 1) → FirstTreePatchLabel n) (o : Fin (k + 1) → Bool)
    (W : Fin S.toList.length → rgPeriodLattice T.basis → ℝ) (U : Fin (k + 1) → HexCoord → ℝ)
    (hW : ∀ j γ, 0 ≤ W j γ) (hU : ∀ j x, 0 ≤ U j x) :
    let Γ := rgPeriodLattice T.basis
    let Q := HexCoord ⧸ Γ
    let rep (q : Q) := infraredTorusImageEquiv Γ (q, 0)
    let tree (i : Fin S.toList.length) (γ : Γ) :=
      W i γ * ‖∑ j, K (col i).1 j (col i).2 *
        lastMode_movingFastPairImage T F z y (b (col i).1 j) (w (row i).1 (row i).2)
          (torusFirstStep_periodModeEquiv T γ)‖
    let leg (i : Fin (k + 1)) (x : HexCoord) :=
      U i x * ‖lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (o i) x 0 0‖
    ∀ (B : Fin S.toList.length → ℝ) (E : Fin k → ℝ) (E₀ : ℝ),
      (∀ i, Summable (tree i)) → (∀ i, (∑' γ, tree i γ) ≤ B i) →
      Summable (leg 0) → (∑' x, leg 0 x) ≤ E₀ →
      (∀ i : Fin k, Summable (leg i.succ)) → (∀ i : Fin k, (∑' x, leg i.succ x) ≤ E i) →
    let mass (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) :=
      (∏ i, W i (p.1.1 (row i).1 - p.1.1 (col i).1) *
        ‖∑ j, K (col i).1 j (col i).2 *
          lastMode_movingFastPairImage T F z y
            (b (col i).1 j + (p.1.1 (col i).1).val)
            (w (row i).1 (row i).2 + (p.1.1 (row i).1).val) 0‖) *
      (∏ i, U i (Fin.cons (α := fun _ => HexCoord) (rep p.1.2) p.2 i - (p.1.1 (l i).1.1).val) *
        ‖lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (o i)
          (Fin.cons (α := fun _ => HexCoord) (rep p.1.2) p.2 i) (p.1.1 (l i).1.1) 0‖)
    Summable mass ∧ (∑' p, mass p) ≤ ((∏ i, B i) * E₀) * ∏ i, E i := by
  intro Γ Q rep tree leg B E E₀ hsumT hboundT hsumP hboundP hsumE hboundE mass
  let lift : (Fin (m + 1) → Γ) ≃ (Fin S.toList.length → Γ) × Γ :=
    (Equiv.prodUnique _ (Fin 0 → Γ)).symm.trans
      ((torusFirstStep_treeLineLiftEquiv (G := Γ) (t := 0) S hS
        (fun i => (row i).1) (fun _ => (l 0).1.1) (fun _ => false)).trans
          ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) Γ)))
  have hlift (Z : Fin (m + 1) → Γ) :
      lift Z = (fun i => Z (row i).1 - Z (col i).1, -Z (l 0).1.1) := by
    have he := torusFirstStep_treeLineLiftEquiv_apply S hS (fun i => (row i).1)
      (fun i => (col i).1) hends (fun _ : Fin 1 => (l 0).1.1) (fun _ => false)
      Z (default : Fin 0 → Γ)
    change ((Equiv.refl _).prodCongr (Equiv.funUnique (Fin 1) Γ))
      (torusFirstStep_treeLineLiftEquiv S hS (fun i => (row i).1)
        (fun _ : Fin 1 => (l 0).1.1) (fun _ => false) (Z, default)) = _
    rw [he]
    simp [Equiv.funUnique, Equiv.piUnique, default]
  let rootImage : ((Fin (m + 1) → Γ) × Q) ≃ (Fin S.toList.length → Γ) × HexCoord :=
    (lift.prodCongr (Equiv.refl Q)).trans
      ((Equiv.prodAssoc _ _ _).trans
        ((Equiv.refl _).prodCongr ((Equiv.prodComm Γ Q).trans (infraredTorusImageEquiv Γ))))
  have hrootImage (Z : Fin (m + 1) → Γ) (q : Q) :
      rootImage (Z, q) = (fun i => Z (row i).1 - Z (col i).1,
        rep q - (Z (l 0).1.1).val) := by
    change ((lift Z).1, infraredTorusImageEquiv Γ (q, (lift Z).2)) = _
    rw [hlift, infraredTorusImageEquiv_add]
    rfl
  let shift (Zq : (Fin (m + 1) → Γ) × Q) : (Fin k → HexCoord) ≃ (Fin k → HexCoord) :=
    Equiv.piCongrRight (fun i => Equiv.subRight (Zq.1 (l i.succ).1.1).val)
  let e := (Equiv.prodCongrRight shift).trans (rootImage.prodCongr (Equiv.refl (Fin k → HexCoord)))
  let f (γ : Fin S.toList.length → Γ) := ∏ i, tree i (γ i)
  let g (x : Fin k → HexCoord) := ∏ i, leg i.succ (x i)
  let G (p : ((Fin S.toList.length → Γ) × HexCoord) × (Fin k → HexCoord)) :=
    (f p.1.1 * leg 0 p.1.2) * g p.2
  have hext (i : Fin (k + 1)) (x : HexCoord) (γ : Γ) :
      lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (o i) x γ 0 =
        lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (o i)
          (x - γ.val) 0 0 := by
    rw [lastMode_ultravioletLiftedExternalEntry_sub_period K D y cB cW b w (l i) (o i) x γ 0,
      zero_sub]
    simp only [lastModeUltravioletLiftedExternalEntry, AddSubgroup.coe_neg,
      ZeroMemClass.coe_zero, add_zero, sub_eq_add_neg]
  have hmass (p : ((Fin (m + 1) → Γ) × Q) × (Fin k → HexCoord)) : mass p = G (e p) := by
    rcases p with ⟨⟨Z, q⟩, x⟩
    change _ = (f (rootImage (Z, q)).1 * leg 0 (rootImage (Z, q)).2) * g (shift (Z, q) x)
    rw [hrootImage]
    dsimp only [mass, f, g]
    have ht : (∏ i, W i (Z (row i).1 - Z (col i).1) *
        ‖∑ j, K (col i).1 j (col i).2 *
          lastMode_movingFastPairImage T F z y
            (b (col i).1 j + (Z (col i).1).val)
            (w (row i).1 (row i).2 + (Z (row i).1).val) 0‖) =
        ∏ i, tree i (Z (row i).1 - Z (col i).1) := by
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [tree]
      apply congrArg (W i _ * ·)
      apply congrArg norm
      apply Finset.sum_congr rfl
      intro j _
      rw [lastMode_movingFastPairImage_eq_principal_at_lifts]
    rw [ht, Fin.prod_univ_succ, Fin.cons_zero, hext 0, ← mul_assoc]
    apply congrArg (((∏ i, tree i (Z (row i).1 - Z (col i).1)) *
      leg 0 (rep q - (Z (l 0).1.1).val)) * ·)
    apply Finset.prod_congr rfl
    intro i _
    rw [Fin.cons_succ, hext i.succ]
    rfl
  obtain ⟨hf, hB⟩ := jetKernelOneStep_fintype_product_rows tree B
    (fun i γ => mul_nonneg (hW i γ) (norm_nonneg _)) hsumT hboundT
  obtain ⟨hg, hE⟩ := jetKernelOneStep_fintype_product_rows (fun i : Fin k => leg i.succ) E
    (fun i x => mul_nonneg (hU i.succ x) (norm_nonneg _)) hsumE hboundE
  have hf₀ γ : 0 ≤ f γ := Finset.prod_nonneg fun i _ => mul_nonneg (hW i _) (norm_nonneg _)
  have hg₀ x : 0 ≤ g x := Finset.prod_nonneg fun i _ => mul_nonneg (hU i.succ _) (norm_nonneg _)
  have hP₀ (x : HexCoord) : 0 ≤ leg 0 x := mul_nonneg (hU 0 _) (norm_nonneg _)
  let pMass (p : (Fin S.toList.length → Γ) × HexCoord) := f p.1 * leg 0 p.2
  have hP : Summable pMass := by
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (hf₀ p.1) (hP₀ p.2))).2 ⟨?_, ?_⟩
    · exact fun γ => hsumP.mul_left (f γ)
    · simpa only [tsum_mul_left] using hf.mul_right (∑' x, leg 0 x)
  have hp₀ (p : (Fin S.toList.length → Γ) × HexCoord) : 0 ≤ pMass p :=
    mul_nonneg (hf₀ p.1) (hP₀ p.2)
  have hG : Summable G := by
    change Summable (fun p : ((Fin S.toList.length → Γ) × HexCoord) × (Fin k → HexCoord) =>
      pMass p.1 * g p.2)
    refine (summable_prod_of_nonneg (fun p => mul_nonneg (hp₀ p.1) (hg₀ p.2))).2 ⟨?_, ?_⟩
    · exact fun p => hg.mul_left (pMass p)
    · simpa only [tsum_mul_left] using hP.mul_right (∑' x, g x)
  refine ⟨(e.summable_iff.mpr hG).congr (fun p => (hmass p).symm), ?_⟩
  calc
    _ = ∑' p, G (e p) := tsum_congr hmass
    _ = ∑' p, G p := e.tsum_eq G
    _ = ((∑' γ, f γ) * (∑' x, leg 0 x)) * ∑' x, g x := by
      rw [hf.tsum_mul_tsum hsumP hP, hP.tsum_mul_tsum hg hG]
    _ ≤ _ := by
      have hB₀ : 0 ≤ ∏ i, B i := (tsum_nonneg hf₀).trans hB
      have hE₀ : 0 ≤ E₀ := (tsum_nonneg hP₀).trans hboundP
      exact mul_le_mul (mul_le_mul hB hboundP (tsum_nonneg hP₀) hB₀) hE
        (tsum_nonneg hg₀) (mul_nonneg hB₀ hE₀)

end TiltedIsing.Impl.Transfer
