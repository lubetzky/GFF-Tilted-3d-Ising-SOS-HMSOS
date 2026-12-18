-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletAllOutputMass
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSlotChart
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalPin
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletPhysicalWeightedMass
import Mathlib.Tactic

/-! # The all-position mass in the physical output pin -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- A translation-invariant history mass in the slot chart controls the
corresponding mass in the physical pin, including a weight that depends
on the lifted input positions. The compatible assignment determines its
support and permutation, so the all-output estimate pays no permutation
or torus-cardinality factor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPrincipalMass_le_of_slotChart
    (Γ : AddSubgroup HexCoord) {m k d : ℕ} [NeZero m]
    (out : Fin (2 * d) → QuotientHexVertex Γ) (hout : Function.Injective out)
    (colour : Fin (k + 1) → Bool) (pin : Fin (k + 1))
    (mass : (Fin m → Γ) → (Fin (k + 1) → HexCoord) → ℝ)
    (hpos : ∀ Z x, 0 ≤ mass Z x)
    (hshift : ∀ Z x (γ : Γ), mass (fun i => Z i - γ) (fun j => x j - γ.val) = mass Z x) :
    let Q := HexCoord ⧸ Γ
    let rep (q : Q) := infraredTorusImageEquiv Γ (q, 0)
    let full (p : ((Fin m → Γ) × Q) × (Fin k → HexCoord)) :=
      mass p.1.1 (Fin.cons (α := fun _ => HexCoord) (rep p.1.2) p.2)
    let I (pin : Fin (k + 1)) := (Fin m → Γ) × {δ : Fin (k + 1) → Γ // δ pin = 0}
    let support := {U : Finset (Fin (2 * d)) // U.card = k + 1}
    ∀ (v : support → Fin (k + 1) → Fin (2 * d)),
      (∀ u, Function.Injective (v u)) → (∀ u, Finset.univ.image (v u) = u.val) →
    let valid (u : support) (σ : Equiv.Perm (Fin (k + 1))) :=
      ∀ j, (out (v u (σ j))).2 = colour j
    let term (u : support) (σ : Equiv.Perm (Fin (k + 1))) (p : I pin) :=
      if valid u σ then mass p.1 (fun j => rep (out (v u (σ j))).1 + (p.2.val (σ j)).val)
      else 0
    Summable full →
      (∀ u, Summable (fun p => ∑ σ : Equiv.Perm (Fin (k + 1)), term u σ p)) ∧
      (∑ u, ∑' p, ∑ σ : Equiv.Perm (Fin (k + 1)), term u σ p) ≤ ∑' p, full p := by
  intro Q rep full I support v hv hU valid term hs
  let good (p : support × Equiv.Perm (Fin (k + 1))) := valid p.1 p.2
  let P := {p // good p}
  let A := {v : Fin (k + 1) → Fin (2 * d) // ∀ j, (out (v j)).2 = colour j}
  let assign (z : P) : A := ⟨v z.val.1 ∘ z.val.2, z.property⟩
  have hassign : Function.Injective assign := by
    intro z z' he
    have ht := congrArg Subtype.val he
    change v z.val.1 ∘ z.val.2 = v z'.val.1 ∘ z'.val.2 at ht
    have himage (u : support) (σ : Equiv.Perm (Fin (k + 1))) :
        Finset.univ.image (v u ∘ σ) = u.val := by
      rw [← hU u, ← Finset.image_image]
      congr 1
      simp only [Finset.image_univ_equiv]
    have hu : z.val.1 = z'.val.1 := Subtype.ext
      ((himage _ _).symm.trans ((congrArg (Finset.univ.image ·) ht).trans (himage _ _)))
    apply Subtype.ext
    refine Prod.ext hu (Equiv.ext fun j => hv z.val.1 ?_)
    exact (congrFun ht j).trans (congrArg (fun u => v u (z'.val.2 j)) hu.symm)
  let appSlot (a : A) (p : I 0) :=
    full ((p.1, (out (a.val 0)).1), fun i => rep (out (a.val i.succ)).1 + (p.2.val i.succ).val)
  have hnfull (p) : 0 ≤ full p := hpos _ _
  obtain ⟨hchart, hbound⟩ := lastMode_movingSlotChart_weightedMass_le Γ out hout colour
    (fun _ => 1) (fun _ => zero_le_one) (fun p => (full p : ℂ))
    (by simpa only [Complex.norm_real, Real.norm_of_nonneg (hnfull _), one_mul] using hs)
  have hchart' : Summable (fun p : A × I 0 => appSlot p.1 p.2) ∧
      (∑' p : A × I 0, appSlot p.1 p.2) ≤ ∑' p, full p := by
    simpa only [one_mul, Complex.norm_real, Real.norm_of_nonneg (hnfull _), appSlot, rep]
      using And.intro hchart hbound
  let slot (z : P) := appSlot (assign z)
  let emb (p : P × I 0) : A × I 0 := (assign p.1, p.2)
  have hemb : Function.Injective emb := fun _ _ h =>
    Prod.ext (hassign (congrArg Prod.fst h)) (congrArg (Prod.snd : A × I 0 → I 0) h)
  have hslot : Summable (fun p : P × I 0 => slot p.1 p.2) :=
    by
      change Summable ((fun p : A × I 0 => appSlot p.1 p.2) ∘ emb)
      exact hchart'.1.comp_injective hemb
  have hslotSum : (∑' p : P × I 0, slot p.1 p.2) ≤ ∑' p, full p := by
    change (∑' p : P × I 0, ((fun p : A × I 0 => appSlot p.1 p.2) ∘ emb) p) ≤ _
    exact (tsum_comp_le_tsum_of_inj hchart'.1 (fun _ => hnfull _) hemb).trans hchart'.2
  have heq (z : P) :
      (Summable (term z.val.1 z.val.2) ↔ Summable (slot z)) ∧
        (∑' p, term z.val.1 z.val.2 p) = ∑' p, slot z p := by
    let σ := z.val.2
    let e₁ : I pin ≃ I (σ.symm pin) :=
      (Equiv.refl _).prodCongr (lastMode_movingPermuteOutputPin (Γ := Γ) σ pin)
    let e₂ : I (σ.symm pin) ≃ I 0 :=
      (lastMode_reanchorUltravioletLifts (H := Γ) (0 : Fin m) (σ.symm pin) 0).symm.trans
        (lastMode_reanchorUltravioletLifts (H := Γ) (0 : Fin m) 0 0)
    let e := e₁.trans e₂
    have he (p : I pin) : slot z (e p) = term z.val.1 z.val.2 p := by
      have hZ (i : Fin m) : (e p).1 i = p.1 i - p.2.val (σ 0) := by
        change p.1 i + (0 - p.1 0) - (p.2.val (σ 0) + (0 - p.1 0)) = _
        abel
      have hδ (j : Fin (k + 1)) :
          (e p).2.val j = p.2.val (σ j) - p.2.val (σ 0) := by
        change p.2.val (σ j) + (0 - p.1 0) - (p.2.val (σ 0) + (0 - p.1 0)) = _
        abel
      have hx (j : Fin (k + 1)) :
          Fin.cons (α := fun _ => HexCoord) (rep (out (v z.val.1 (σ 0))).1)
            (fun i => rep (out (v z.val.1 (σ i.succ))).1 + ((e p).2.val i.succ).val) j =
          rep (out (v z.val.1 (σ j))).1 + (p.2.val (σ j)).val - (p.2.val (σ 0)).val := by
        refine Fin.cases (by simp) (fun j => ?_) j
        rw [Fin.cons_succ, hδ, AddSubgroup.coe_sub, add_sub_assoc]
      change mass (e p).1
          (Fin.cons (α := fun _ => HexCoord) (rep (out (v z.val.1 (σ 0))).1)
            (fun i => rep (out (v z.val.1 (σ i.succ))).1 + ((e p).2.val i.succ).val)) =
          term z.val.1 z.val.2 p
      rw [funext hZ, funext hx, show term z.val.1 z.val.2 p =
        mass p.1 (fun j => rep (out (v z.val.1 (σ j))).1 + (p.2.val (σ j)).val)
        from ite_eq_left z.property]
      exact hshift p.1
        (fun j => rep (out (v z.val.1 (σ j))).1 + (p.2.val (σ j)).val) (p.2.val (σ 0))
    change (Summable (term z.val.1 z.val.2) ↔ Summable (slot z)) ∧ _
    have hsEq : slot z ∘ e = term z.val.1 z.val.2 := funext he
    rw [← hsEq]
    exact ⟨e.summable_iff, e.tsum_eq _⟩
  have hsSlot (z : P) : Summable (slot z) := by
    let f (p : I 0) : P × I 0 := (z, p)
    have hf : Function.Injective f := fun _ _ h => congrArg (Prod.snd : P × I 0 → I 0) h
    change Summable ((fun p : P × I 0 => slot p.1 p.2) ∘ f)
    exact hslot.comp_injective hf
  have hzero (u : support) (σ : Equiv.Perm (Fin (k + 1))) (hz : ¬ good (u, σ)) (p : I pin) :
      term u σ p = 0 := ite_eq_right hz
  have hsum : (∑ z : P, ∑' p, slot z p) ≤ ∑' p, full p := calc
    _ = ∑' z : P, ∑' p, slot z p := (tsum_fintype (fun z : P => ∑' p, slot z p)).symm
    _ = ∑' p : P × I 0, slot p.1 p.2 := (hslot.tsum_prod' hsSlot).symm
    _ ≤ _ := hslotSum
  have hterm (u : support) (σ : Equiv.Perm (Fin (k + 1))) : Summable (term u σ) := by
    by_cases hg : good (u, σ)
    · let z : P := ⟨(u, σ), hg⟩
      exact (heq z).1.mpr (hsSlot z)
    · rw [show term u σ = fun _ => 0 from funext (hzero u σ hg)]
      exact summable_zero
  obtain ⟨htermSum, hgroup⟩ :=
    weightedMass_sum_over_good good (fun _ => 1) term hterm hzero
  refine ⟨htermSum, ?_⟩
  have hg : (∑ u, ∑' p, ∑ σ, term u σ p) =
      ∑ z : P, ∑' p, term z.val.1 z.val.2 p := by
    simpa only [one_mul] using hgroup
  rw [hg]
  exact (Finset.sum_congr rfl fun z _ => (heq z).2).le.trans hsum

set_option backward.isDefEq.respectTransparency false in
/-- Apply the all-position chart to the selected principal tree lines
and exterior legs of one actual BBF history. The input-period weights
charge source-path displacements, while each exterior factor can use its
own spatial reserve. Both weights depend on differences of lifted cells.
The estimate sums the same external positions that occur in the signed
principal expansion and has no torus-cardinality factor
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPrincipalLines_le_of_rowMass
    {T : RGTorusShape} {m k d : ℕ} {n : Fin (m + 1) → ℕ}
    (S : Finset (ForestPair (Fin (m + 1)))) (hS : S ∈ wickSpanningTrees)
    (row col : Fin S.toList.length → Σ v, Fin (n v))
    (hends : ∀ i, s((row i).1, (col i).1) = s((S.toList.get i).1.1, (S.toList.get i).1.2))
    (K : ∀ v, Matrix (Fin (n v)) (Fin (n v)) ℂ)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (cB cW : ℝ)
    (b w : (v : Fin (m + 1)) → Fin (n v) → HexCoord)
    (l : Fin (k + 1) → FirstTreePatchLabel n) (o : Fin (k + 1) → Bool)
    (W : Fin S.toList.length → rgPeriodLattice T.basis → ℝ)
    (U : Fin (k + 1) → HexCoord → ℝ)
    (hW : ∀ j γ, 0 ≤ W j γ) (hU : ∀ j x, 0 ≤ U j x)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (hout : Function.Injective out) (pin : Fin (k + 1)) :
    let Γ := rgPeriodLattice T.basis
    let rep (q : HexCoord ⧸ Γ) := infraredTorusImageEquiv Γ (q, 0)
    let tree (i : Fin S.toList.length) (γ : Γ) :=
      W i γ * ‖∑ j, K (col i).1 j (col i).2 *
        lastMode_movingFastPairImage T F z y (b (col i).1 j) (w (row i).1 (row i).2)
          (torusFirstStep_periodModeEquiv T γ)‖
    let leg (i : Fin (k + 1)) (x : HexCoord) :=
      U i x * ‖lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (o i) x 0 0‖
    ∀ (B : Fin S.toList.length → ℝ) (E : Fin (k + 1) → ℝ),
      (∀ i, Summable (tree i)) → (∀ i, (∑' γ, tree i γ) ≤ B i) →
      (∀ i, Summable (leg i)) → (∀ i, (∑' x, leg i x) ≤ E i) →
    let mass (Z : Fin (m + 1) → Γ) (x : Fin (k + 1) → HexCoord) :=
      (∏ i, W i (Z (row i).1 - Z (col i).1) *
        ‖∑ j, K (col i).1 j (col i).2 *
          lastMode_movingFastPairImage T F z y
            (b (col i).1 j + (Z (col i).1).val) (w (row i).1 (row i).2 + (Z (row i).1).val) 0‖) *
      (∏ i, U i (x i - (Z (l i).1.1).val) *
        ‖lastModeUltravioletLiftedExternalEntry (T := T) K D y cB cW b w (l i) (o i)
          (x i) (Z (l i).1.1) 0‖)
    let I := (Fin (m + 1) → Γ) × {δ : Fin (k + 1) → Γ // δ pin = 0}
    let support := {V : Finset (Fin (2 * d)) // V.card = k + 1}
    ∀ (v : support → Fin (k + 1) → Fin (2 * d)),
      (∀ V, Function.Injective (v V)) → (∀ V, Finset.univ.image (v V) = V.val) →
    let term (V : support) (σ : Equiv.Perm (Fin (k + 1))) (p : I) :=
      if ∀ j, (out (v V (σ j))).2 = o j then
        mass p.1 (fun j => rep (out (v V (σ j))).1 + (p.2.val (σ j)).val)
      else 0
    (∀ V, Summable (fun p => ∑ σ : Equiv.Perm (Fin (k + 1)), term V σ p)) ∧
      (∑ V, ∑' p, ∑ σ : Equiv.Perm (Fin (k + 1)), term V σ p) ≤
        (∏ i, B i) * ∏ i, E i := by
  intro Γ rep tree leg B E ht hBt hl hEl mass I support v hv himage term
  have hpos (Z : Fin (m + 1) → Γ) (x : Fin (k + 1) → HexCoord) : 0 ≤ mass Z x := by
    unfold mass
    exact mul_nonneg (Finset.prod_nonneg fun i _ => mul_nonneg (hW i _) (norm_nonneg _))
      (Finset.prod_nonneg fun i _ => mul_nonneg (hU i _) (norm_nonneg _))
  have hshift (Z : Fin (m + 1) → Γ) (x : Fin (k + 1) → HexCoord) (γ : Γ) :
      mass (fun i => Z i - γ) (fun j => x j - γ.val) = mass Z x := by
    unfold mass
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      rw [sub_sub_sub_cancel_right]
      congr 2
      apply Finset.sum_congr rfl
      intro j _
      apply congrArg (K (col i).1 j (col i).2 * ·)
      have h := lastMode_movingFastPairImage_eq_principal_at_lifts T F z y
        (b (col i).1 j + (Z (col i).1).val) (w (row i).1 (row i).2 + (Z (row i).1).val)
        (-γ) (-γ)
      have hs (d : HexCoord) (j : Fin (m + 1)) :
          d + (Z j - γ).val = (d + (Z j).val) + (-γ).val := by
        rw [AddSubgroup.coe_sub, AddSubgroup.coe_neg, ← sub_eq_add_neg, add_sub_assoc]
      simpa only [hs, sub_self, map_zero] using h.symm
    · apply Finset.prod_congr rfl
      intro i _
      simp only [AddSubgroup.coe_sub, sub_sub_sub_cancel_right]
      rw [lastMode_ultravioletLiftedExternalEntry_sub_period,
        lastMode_ultravioletLiftedExternalEntry_sub_period K D y cB cW b w _ _ _ (Z (l i).1.1)]
      have harg : (x i - γ.val) + (0 - (Z (l i).1.1 - γ)).val =
          x i + (0 - Z (l i).1.1).val := by
        simp only [AddSubgroup.coe_sub, ZeroMemClass.coe_zero]
        abel
      simp only [lastModeUltravioletLiftedExternalEntry, harg]
  obtain ⟨hfull, hsum⟩ := lastMode_movingLiftedLines_allOutputMass_le_of_rows S hS row col hends
    K F z D y cB cW b w l o W U hW hU B (fun i => E i.succ) (E 0)
    ht hBt (hl 0) (hEl 0) (fun i => hl i.succ) (fun i => hEl i.succ)
  obtain ⟨hs, hb⟩ := hmsosSampledUVPrincipalMass_le_of_slotChart Γ out hout o pin mass
    hpos hshift v hv himage hfull
  refine ⟨hs, hb.trans (hsum.trans_eq ?_)⟩
  rw [Fin.prod_univ_succ, ← mul_assoc]

end TiltedIsing.Impl.Transfer

end
