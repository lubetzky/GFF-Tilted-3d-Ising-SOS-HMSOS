-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchRelativePlacement
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredEvaluator
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredFactors
import Mathlib.Tactic
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing

/-! # Ordinary Wick covariance in the source-pinned branch coordinates -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- Choosing the first source anchor adds one common translation to the
ordinary rooted placement. The positions within every child stay on
their original occurrence slots. -/
theorem item5PinnedBranchEquiv_symm_fields {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (a.words i).length) (owner : Fin (m + 1) → Fin r)
    (u : Pt) (z : (i : Fin r) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin r → Pt // x (owner 0) = 0}) :
    let t := u - anchor (item5BranchSourceOffsets z 0)
    let p := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).1 =
      fun k => ((p k).1, (p k).2 + t) := by
  intro t p
  funext k
  obtain ⟨⟨i, j⟩, rfl⟩ := a.wordSlotsEquiv.surjective k
  change ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).1 ((a.words i).get j) =
    ((p ((a.words i).get j)).1, (p ((a.words i).get j)).2 + t)
  rw [item5PinnedBranchEquiv_symm_word]
  dsimp only [p]
  rw [jetKernelOneStepSpatialEquiv_symm_word]
  simp only [item5BranchAbsolutePivot, t, add_assoc]

/-- The complete signed covariance matrix and the product of the
weights on its original tree lines can be read on the ordinary rooted
placement. The change of source anchor cancels in every line before
its norm is taken. -/
theorem item5PinnedBranchEquiv_symm_weightedCovariance {p : Fin 2 → ℝ × ℝ}
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1)) (u : Pt)
    (z : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i)
    (x : {x : Fin (r + 1) → Pt // x (owner 0) = 0})
    (g : JetKernelOneStepPairingData p) (L : (i : Fin (r + 1)) → Option (WickSineLeaf a i))
    (κ s : ℝ) :
    let v := ((item5PinnedBranchEquiv a pivot owner u).symm (z, x)).1
    let v₀ := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (z i).1, x)).val
    let weight (y : Fin (q + q + n) → JetLeg × Pt) :=
      ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (Prod.snd ∘ y) k).1
        (wickLineSites h.2.val (Prod.snd ∘ y) k).2)
    item5CenteredCovariance g.value L v = item5CenteredCovariance g.value L v₀ ∧
      weight v = weight v₀ := by
  intro v v₀ weight
  have hv : v = fun k => ((v₀ k).1, (v₀ k).2 + (u - anchor (item5BranchSourceOffsets z 0))) :=
    item5PinnedBranchEquiv_symm_fields a pivot owner u z x
  rw [hv]
  constructor
  · funext b c
    simp only [item5CenteredCovariance]
    exact sineWickCovariance_translate g.value g.translate _ _ _ _ _
  · apply Finset.prod_congr rfl
    intro k _
    simp only [wickLineSites, Function.comp_apply, conditionalRGScaledEdgeLength,
      Prod.fst_add, Prod.snd_add, Int.cast_add, add_sub_add_right_eq_sub]

/-- For one complete label and ordered allocation, combine the child
envelopes with the weighted signed BBF channel. The positive envelope
sums over the independent parent displacements even when each child
is evaluated at a different absolute anchor. The extra index at each
child retains its recursive occurrence at that relative query. -/
theorem item5_sourcePinned_weightedChannel_env {p : Fin 2 → ℝ × ℝ}
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ M : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ M) (hκ : 0 ≤ κ)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin (m + 1) → Fin (r + 1))
    (β γ : Fin q → Option (Fin 2)) (l w : Fin q → JetLeg)
    (I : (i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i → Type)
    (child : (i : Fin (r + 1)) → Pt → (Σ y, I i y) → ENNReal)
    (cap : Fin (r + 1) → ENNReal) (hchild : ∀ i, Env (child i) (cap i)) :
    let Y := (i : Fin (r + 1)) → Σ y, I i y
    let inputs (z : Y) := fun i => (z i).1
    let P := {x : Fin (r + 1) → Pt // x (owner 0) = 0}
    let slotB (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let slotW (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let F (y : Fin (q + q + n) → JetLeg × Pt) :=
      let G : Matrix (Fin q) (Fin q) ℂ := fun i k =>
        sineWickCovariance g.value (β i) (γ k) (l i, (y (slotB i)).2) (w k, (y (slotW k)).2)
      ‖renormalizedVertexBBFChannel a G h.1.val h.2.val‖ *
        ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
          (wickLineSites h.2.val (Prod.snd ∘ y) k).1 (wickLineSites h.2.val (Prod.snd ∘ y) k).2)
    let f i := item5CenteredLegCost S.radius s (β i) (l i)
    let f' k := item5CenteredLegCost S.radius s (γ k) (w k)
    let C := (cΓ * s) ^ (q - r) *
      ((∏ i, f (contractionResidualBlack h.2.val i)) * ∏ k, f' (contractionResidualWhite h.2.val k)) *
      ∏ k, (c₁ / s) * f (jetKernelOneStepHistoryBlackEmbedding h.2.val k) *
        f' (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)
    Env (fun u (p : Y × P) =>
      ENNReal.ofReal (F ((item5PinnedBranchEquiv a pivot owner u).symm (inputs p.1, p.2)).1) *
        ∏ i, child i (item5BranchAbsolutePivot u (inputs p.1) p.2 i) (p.1 i))
      (ENNReal.ofReal C * ∏ i, cap i) := by
  classical
  intro Y inputs P slotB slotW F f f' C
  let pos (z : Y) (x : P) :=
    ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm
      (fun i => (inputs z i).1, x)).val
  have hF (y : Fin (q + q + n) → JetLeg × Pt) : 0 ≤ F y :=
    mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)
  have hrow (z : Y) : (∑' x : P, ENNReal.ofReal (F (pos z x))) ≤ ENNReal.ofReal C := by
    let Q := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
    let A (i : Fin (r + 1)) (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :
        ℝ := if y = (inputs z i).1 then 1 else 0
    have hA (i : Fin (r + 1)) (y : _) : 0 ≤ A i y := by
      dsimp only [A]
      split <;> norm_num
    have hAs (i : Fin (r + 1)) : HasSum (A i) 1 := by
      refine (hasSum_ite_eq (inputs z i).1 (1 : ℝ)).congr_fun fun y => ?_
      by_cases hy : y = (inputs z i).1 <;> simp only [A, hy, ite_true, ite_false]
    have hf₀ (i : Fin q) : 0 ≤ f i := by
      change 0 ≤ (β i).elim 1 (fun _ => S.radius) * s ^ (l i).2.order
      cases β i
      · exact mul_nonneg zero_le_one (pow_nonneg S.shell.scale_pos.le _)
      · exact mul_nonneg S.radius_nonneg (pow_nonneg S.shell.scale_pos.le _)
    have hf'₀ (k : Fin q) : 0 ≤ f' k := by
      change 0 ≤ (γ k).elim 1 (fun _ => S.radius) * s ^ (w k).2.order
      cases γ k
      · exact mul_nonneg zero_le_one (pow_nonneg S.shell.scale_pos.le _)
      · exact mul_nonneg S.radius_nonneg (pow_nonneg S.shell.scale_pos.le _)
    obtain ⟨hS, hC⟩ := wickHistory_sineSpatialMass_le_of_rows S.shell S.displacement hκ
      S.radius_nonneg a h (owner 0) pivot β γ l w
      (fun i k => (c₁ / s) * f i * f' k)
      (fun i k => mul_nonneg (mul_nonneg (div_nonneg S.shell.line_pos.le S.shell.scale_pos.le) (hf₀ i)) (hf'₀ k))
      (fun i k => S.lines (l i) (w k) (β i) (γ k))
      A (fun _ => 1) hA (fun i => (hAs i).summable) (fun i => (hAs i).tsum_eq.le)
    let R (v : Q × P) :=
      (∏ i, A i (v.1 i)) *
        F ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a (owner 0) pivot).symm v).val
    have hR : Summable R := hS
    have hRC : (∑' v, R v) ≤ C := by
      simp only [Finset.prod_const_one, mul_one] at hC
      exact hC
    let e (x : P) : Q × P := (fun i => (inputs z i).1, x)
    have hinj : Function.Injective e := fun _ _ h => congrArg Prod.snd h
    have he (x : P) : R (e x) = F (pos z x) := by
      simp only [R, e, pos, A, ite_true, Finset.prod_const_one, one_mul]
    have ht (v : Q × P) : 0 ≤ R v :=
      mul_nonneg (Finset.prod_nonneg fun i _ => hA i _) (hF _)
    calc
      _ = ∑' x : P, ENNReal.ofReal (R (e x)) := tsum_congr fun x => congrArg ENNReal.ofReal (he x).symm
      _ ≤ ∑' v, ENNReal.ofReal (R v) :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj (fun v => ENNReal.ofReal (R v))
      _ = ENNReal.ofReal (∑' v, R v) := (ENNReal.ofReal_tsum_of_nonneg ht hR).symm
      _ ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal hRC
  have hshift (u : Pt) (z : Y) (x : P) :
      F ((item5PinnedBranchEquiv a pivot owner u).symm (inputs z, x)).1 = F (pos z x) := by
    let t := u - anchor (item5BranchSourceOffsets (inputs z) 0)
    rw [item5PinnedBranchEquiv_symm_fields a pivot owner u (inputs z) x]
    change F (fun k => ((pos z x k).1, (pos z x k).2 + t)) = F (pos z x)
    have hmatrix (i k : Fin q) :
        sineWickCovariance g.value (β i) (γ k) (l i, (pos z x (slotB i)).2 + t)
          (w k, (pos z x (slotW k)).2 + t) =
        sineWickCovariance g.value (β i) (γ k) (l i, (pos z x (slotB i)).2)
          (w k, (pos z x (slotW k)).2) :=
      sineWickCovariance_translate g.value g.translate (β i) (γ k) t
        (l i, (pos z x (slotB i)).2) (w k, (pos z x (slotW k)).2)
    simp only [F, hmatrix, wickLineSites, Function.comp_apply, conditionalRGScaledEdgeLength,
      Prod.fst_add, Prod.snd_add, Int.cast_add, add_sub_add_right_eq_sub]
  choose B hB hcap using hchild
  refine ⟨fun p => ENNReal.ofReal (F (pos p.1 p.2)) * ∏ i, B i (p.1 i), ?_, ?_⟩
  · rintro u ⟨z, x⟩
    change ENNReal.ofReal (F ((item5PinnedBranchEquiv a pivot owner u).symm (inputs z, x)).1) *
      (∏ i, child i (item5BranchAbsolutePivot u (inputs z) x i) (z i)) ≤
        ENNReal.ofReal (F (pos z x)) * ∏ i, B i (z i)
    rw [hshift u z x]
    exact mul_le_mul_right (Finset.prod_le_prod fun i _ => hB i _ _) _
  · rw [ENNReal.tsum_prod (f := fun z x => ENNReal.ofReal (F (pos z x)) * ∏ i, B i (z i))]
    simp_rw [ENNReal.tsum_mul_right]
    calc
      _ ≤ ∑' z : Y, ENNReal.ofReal C * ∏ i, B i (z i) :=
        ENNReal.tsum_le_tsum fun z => mul_le_mul_left (hrow z) _
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right (Env.tsum_childProduct_le B cap hcap) _

end TiltedIsing.Impl.RG.Packet3
