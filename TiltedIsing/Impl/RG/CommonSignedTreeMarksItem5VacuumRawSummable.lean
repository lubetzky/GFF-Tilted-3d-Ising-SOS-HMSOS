-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawProductionSummable

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawProductionSummable
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineAbsoluteRow
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Absolute convergence of the raw production vacuum row -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem summable_mul_of_marginal {I J T : Type} (M : I → ℝ) (root : I → J)
    (f : J → T → ℝ) (hM₀ : ∀ i, 0 ≤ M i) (hf₀ : ∀ j t, 0 ≤ f j t)
    (hf : ∀ j, Summable (f j))
    (hM : Summable (fun i => M i * ∑' t, f (root i) t)) :
    Summable (fun v : I × T => M v.1 * f (root v.1) v.2) := by
  refine (summable_prod_of_nonneg (fun v => mul_nonneg (hM₀ v.1) (hf₀ _ _))).mpr
    ⟨fun i => (hf (root i)).mul_left (M i), ?_⟩
  simpa only [tsum_mul_left] using hM

/-- A vacuum row can use an absolutely summable child to sum the common
translation. The other children only need field-relative majorants.
This also applies to rows with retained legs, whose tests only restrict
the nonnegative majorant. -/
theorem item5_rawWickLabel_summable_of_absoluteRoot
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ R) (hκ : 0 ≤ κ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw) (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (A : (i : Fin (r + 1)) →
      {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} → ℝ)
    (hA : ∀ i z, 0 ≤ A i z) (hAs : ∀ i, Summable (A i))
    (hK : ∀ (i : Fin (r + 1)), i ≠ root → ∀ (t : Pt)
        (z : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}),
      ‖K i (a.words i).length (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖ ≤ A i z)
    (hroot : Summable (fun z : Fin (a.words root).length → JetLeg × Pt =>
      ‖K root (a.words root).length (Prod.fst ∘ z) (Prod.snd ∘ z)‖)) :
    Summable (item5RawWickLabelRow h mask K g.value α u) := by
  let I := Fin (r + 1)
  let Q := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
  let T := {x : I → Pt // x root = 0}
  let E := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot
  let P := fun i : I => {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}
  let eval (i : I) (z : P i) (t : Pt) :=
    ‖K i (a.words i).length (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖
  let L (z : P root) := ∑' t, eval root z t
  let Eroot : P root × Pt ≃ (Fin (a.words root).length → JetLeg × Pt) :=
    (Equiv.prodComm _ _).trans (absolutePlacementEquiv (pivot root))
  have hEval : Summable (fun v : P root × Pt => eval root v.1 v.2) :=
    Eroot.summable_iff.mpr hroot
  have hL (z : P root) : 0 ≤ L z := tsum_nonneg (fun _ => norm_nonneg _)
  let update (i : I) : P i → ℝ := Function.update A root L i
  have hUpdate (i : I) : Summable (update i) := by
    by_cases hi : i = root
    · subst i
      simpa only [update, Function.update_self] using hEval.prod
    · rw [show update i = A i from Function.update_of_ne hi L A]
      exact hAs i
  have hUpdate₀ (i : I) (z : P i) : 0 ≤ update i z := by
    by_cases hi : i = root
    · subst i
      simpa only [update, Function.update_self] using hL z
    · simpa only [update, Function.update_of_ne hi] using hA i z
  let b (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let w (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let pair (y : Fin (q + q + n) → JetLeg × Pt) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    g.value (α (b i), (y (b i)).2) (α (w j), (y (w j)).2)
  let channel (v : Q × T) :=
    ‖renormalizedVertexBBFChannel a (pair (E.symm v).val) h.1.val h.2.val‖
  let M (v : Q × T) :=
    (∏ i ∈ Finset.univ.erase root, A i (v.1 i)) * channel v
  let majorant (vt : (Q × T) × Pt) := M vt.1 * eval root (vt.1.1 root) vt.2
  have hM₀ (v : Q × T) : 0 ≤ M v :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hA i (v.1 i)) (norm_nonneg _)
  have hM : Summable (fun v : Q × T => M v * L (v.1 root)) := by
    have hm := item5_rootedRawWickMass_summable S hκ a h α root pivot update hUpdate₀ hUpdate
    dsimp only at hm
    refine hm.congr fun v => ?_
    change (∏ i, update i (v.1 i)) * channel v = M v * L (v.1 root)
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
    have hprod : (∏ i ∈ Finset.univ.erase root, update i (v.1 i)) =
        ∏ i ∈ Finset.univ.erase root, A i (v.1 i) :=
      Finset.prod_congr rfl fun i hi => congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hi) L A) _
    rw [hprod]
    simp only [update, Function.update_self, M]
    ac_rfl
  have hSlices (z : P root) : Summable (eval root z) := hEval.prod_factor z
  have hMaj : Summable majorant :=
    summable_mul_of_marginal M (fun v => v.1 root) (eval root) hM₀
      (fun _ _ => norm_nonneg _) hSlices hM
  let F : (Q × T) × Pt ≃ (Fin (q + q + n) → JetLeg × Pt) :=
    ((Equiv.prodCongr E.symm (Equiv.refl Pt)).trans (Equiv.prodComm _ _)).trans
      (absolutePlacementEquiv ((a.words root).get (pivot root)))
  apply F.summable_iff.mp
  refine hMaj.of_norm_bounded ?_
  rintro ⟨v, t⟩
  let y := (E.symm v).val
  let z := F (v, t)
  have hz (k : Fin (q + q + n)) : z k = ((y k).1, (y k).2 + t) := rfl
  have hplace (i : I) (k : Fin (a.words i).length) :
      z ((a.words i).get k) =
        (((v.1 i).val k).1, ((v.1 i).val k).2 + (v.2.val i + t)) := by
    have hy := jetKernelOneStepSpatialEquiv_symm_word a root pivot v.1 v.2 i k
    change y ((a.words i).get k) = _ at hy
    calc
      _ = ((y ((a.words i).get k)).1, (y ((a.words i).get k)).2 + t) := hz _
      _ = (((v.1 i).val k).1, (((v.1 i).val k).2 + v.2.val i) + t) :=
        congrArg (fun x : JetLeg × Pt => (x.1, x.2 + t)) hy
      _ = _ := congrArg (fun x : Pt => (((v.1 i).val k).1, x))
        (add_assoc ((v.1 i).val k).2 (v.2.val i) t)
  let f := item5RawWickLabelRow h mask K g.value α u
  change ‖f z‖ ≤ majorant (v, t)
  by_cases htest : (fun k => (z k).1) = α ∧ ∀ i : Fin n, (z (Fin.natAdd (q + q) i)).2 = u i
  · have hpair : (fun i j => g.value (z (b i)) (z (w j))) = pair y := by
      funext i j
      have hb : (y (b i)).1 = α (b i) := congrFun htest.1 (b i)
      have hw : (y (w j)).1 = α (w j) := congrFun htest.1 (w j)
      calc
        _ = g.value (y (b i)) (y (w j)) := by
          rw [hz, hz]
          exact g.translate t (y (b i)) (y (w j))
        _ = _ := by
          change g.value (y (b i)) (y (w j)) =
            g.value (α (b i), (y (b i)).2) (α (w j), (y (w j)).2)
          exact congrArg₂ g.value (Prod.ext hb rfl) (Prod.ext hw rfl)
    let bound (i : I) := if hi : i = root then eval root (hi ▸ v.1 i) t else A i (v.1 i)
    have hchild (i : I) :
        ‖sourceRGRawMaskedInput a mask K i
          (fun k => (z ((a.words i).get k)).1) (fun k => (z ((a.words i).get k)).2)‖ ≤ bound i := by
      by_cases hi : i = root
      · subst i
        rw [show bound root = eval root (v.1 root) t from dite_eq_left rfl]
        simp only [hplace, v.2.property, zero_add, sourceRGRawMaskedInput, eval]
        split
        · exact le_rfl
        · rw [norm_zero]
          exact norm_nonneg _
      · rw [show bound i = A i (v.1 i) from dite_eq_right hi]
        simp only [hplace, sourceRGRawMaskedInput]
        split
        · exact hK i hi _ (v.1 i)
        · simpa only [norm_zero] using hA i (v.1 i)
    dsimp only [f, item5RawWickLabelRow]
    rw [ite_eq_left htest, norm_mul, hpair, jetKernelOneStepInputProduct, norm_prod]
    refine (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hchild i)) (norm_nonneg _)).trans_eq ?_
    change (∏ i, bound i) * channel v = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
    have hb : (∏ i ∈ Finset.univ.erase root, bound i) =
        ∏ i ∈ Finset.univ.erase root, A i (v.1 i) :=
      Finset.prod_congr rfl fun i hi => dite_eq_right (Finset.ne_of_mem_erase hi)
    rw [hb]
    simp only [bound, dite_eq_left rfl, majorant, M]
    ac_rfl
  · simp only [f, item5RawWickLabelRow, ite_eq_right htest, norm_zero]
    exact mul_nonneg (hM₀ v) (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3
