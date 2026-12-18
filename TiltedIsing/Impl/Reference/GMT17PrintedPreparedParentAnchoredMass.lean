-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFoldedSum
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementTest
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementD4
import TiltedIsing.Impl.Reference.GMT17PrintedPlacementSummation
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Joint mass of printed relative placements and restored anchors -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem norm_positionCharacter_eq_one (p : Momentum) (x : Position) :
    ‖positionCharacter p x‖ = 1 := by
  simp [positionCharacter, Complex.norm_exp, Complex.mul_re]

/-- Every printed packet is absolutely summable on the physical lattice.
Use the one-packet Fourier anchor identity with its unit-modulus phase. -/
theorem packetAt_summable_norm {j : ℕ} (b : Packet j) :
    Summable (fun t : Position => ‖packetAt b t‖) := by
  let q : Probe j 1 := ⟨fun _ => 0, fun _ => b⟩
  have h := (preparedParent_torusPairing_hasSum_anchors (n := 0) q (fun _ => 0)).summable.norm
  simpa only [q, norm_mul, norm_positionCharacter_eq_one, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, pow_one, zero_add] using h

private theorem norm_tsum_finset_sum_le {I : Type*} (S : Finset I) (f : I → Position → ℂ)
    (hf : ∀ i ∈ S, Summable (fun t => ‖f i t‖)) :
    (∑' t, ‖∑ i ∈ S, f i t‖) ≤ ∑ i ∈ S, ∑' t, ‖f i t‖ := by
  have hS : Summable (fun t => ∑ i ∈ S, ‖f i t‖) := summable_sum hf
  have hg : Summable (fun t => ‖∑ i ∈ S, f i t‖) :=
    hS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun t => norm_sum_le _ _)
  exact (hg.tsum_le_tsum (fun t => norm_sum_le _ _) hS).trans_eq (Summable.tsum_finsetSum hf)

private theorem translatedFieldTest_mass {j n : ℕ} (q : Probe j n) (i : Fin n) (F : PlaneField) :
    let f (t : Position) := ‖fieldTest q i (printedFieldTranslate t F)‖
    Summable f ∧ (∑' t, f t) ≤ fieldMass F * (∑' t, ‖packetAt (q.packet i) t‖) := by
  classical
  intro f
  let R (u : Leg) (t : Position) := ‖F u‖ * ‖packetAt (q.packet i) (u.1 + t)‖
  have hp := packetAt_summable_norm (q.packet i)
  have hR (u : Leg) : Summable (R u) :=
    ((Equiv.addLeft u.1).summable_iff.mpr hp).mul_left ‖F u‖
  have hsum : Summable (fun t => ∑ u ∈ F.support, R u t) := summable_sum fun u _ => hR u
  have hpoint (t : Position) : f t ≤ ∑ u ∈ F.support, R u t := by
    have hF : F = ∑ u ∈ F.support, F u • planeFieldAt u := by
      have h := (Finsupp.sum_single F).symm
      unfold Finsupp.sum at h
      simpa only [planeFieldAt, Finsupp.smul_single, smul_eq_mul, mul_one] using h
    dsimp only [f]
    conv_lhs => rw [hF]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [printedFieldTranslate_at, map_smul, smul_eq_mul]
    simp only [fieldTest, planeFieldAt, Finsupp.linearCombination_single, one_smul,
      norm_mul, fermiPhase, norm_positionCharacter_eq_one, one_mul]
    split
    · exact le_rfl
    · simpa only [norm_zero, mul_zero, R] using
        mul_nonneg (norm_nonneg (F u)) (norm_nonneg (packetAt (q.packet i) (u.1 + t)))
  have hs : Summable f := hsum.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  refine ⟨hs, (hs.tsum_le_tsum hpoint hsum).trans_eq ?_⟩
  rw [Summable.tsum_finsetSum fun u _ => hR u]
  have h (u : Leg) : (∑' t, R u t) = ‖F u‖ * ∑' t, ‖packetAt (q.packet i) t‖ := by
    unfold R
    rw [tsum_mul_left]
    exact congrArg (‖F u‖ * ·) ((Equiv.addLeft u.1).tsum_eq fun t => ‖packetAt (q.packet i) t‖)
  simp_rw [h, ← Finset.sum_mul]
  rfl

private theorem anchoredWord_mass {j n : ℕ} (q : Probe j (n + 1))
    (F : Fin (n + 1) → PlaneField) :
    (∑' t : Position, ‖wordTest q (fun i => printedFieldTranslate t (F i))‖) ≤
      ((n + 1).factorial : ℝ) * (∏ i, fieldMass (F i)) *
        (∏ i, ∑' t, ‖packetAt (q.packet i) t‖) := by
  classical
  let f (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (t : Position) :=
    ‖fieldTest q i (printedFieldTranslate t (F (σ i)))‖
  let B (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :=
    fieldMass (F (σ i)) * (∑' t, ‖packetAt (q.packet i) t‖)
  have hf (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) :=
    translatedFieldTest_mass q i (F (σ i))
  have hB (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1)) (t : Position) : f σ i t ≤ B σ i :=
    ((hf σ i).1.le_tsum t (fun _ _ => norm_nonneg _)).trans (hf σ i).2
  let g (σ : Equiv.Perm (Fin (n + 1))) (t : Position) := ∏ i, f σ i t
  have hnonneg (σ t) : 0 ≤ g σ t := Finset.prod_nonneg fun i _ => norm_nonneg _
  have hrest (σ t) : g σ t ≤ f σ 0 t * ∏ i : Fin n, B σ i.succ := by
    unfold g
    rw [Fin.prod_univ_succ]
    exact mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hB σ i.succ t))
      (norm_nonneg _)
  have hg (σ) : Summable (g σ) :=
    ((hf σ 0).1.mul_right _).of_nonneg_of_le (hnonneg σ) (hrest σ)
  have hG (σ) : (∑' t, g σ t) ≤ ∏ i, B σ i := by
    refine ((hg σ).tsum_le_tsum (hrest σ) ((hf σ 0).1.mul_right _)).trans ?_
    rw [tsum_mul_right, Fin.prod_univ_succ]
    apply mul_le_mul_of_nonneg_right (hf σ 0).2
    exact Finset.prod_nonneg fun i _ => (norm_nonneg _).trans (hB σ i.succ 0)
  have hpoint (t : Position) : ‖wordTest q (fun i => printedFieldTranslate t (F i))‖ ≤
      ∑ σ, g σ t := by
    simp only [wordTest, Matrix.det_apply', Matrix.of_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
    have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    simp only [norm_mul, norm_prod, hsign, one_mul, g, f, le_refl]
  have htotal : Summable (fun t => ∑ σ, g σ t) := summable_sum (fun σ _ => hg σ)
  have hnorm := (preparedParent_wordTest_hasSum_anchors q F).summable.norm
  calc
    _ ≤ ∑' t, ∑ σ, g σ t := hnorm.tsum_le_tsum hpoint htotal
    _ = ∑ σ, ∑' t, g σ t := Summable.tsum_finsetSum fun σ _ => hg σ
    _ ≤ ∑ σ, ∏ i, B σ i := Finset.sum_le_sum fun σ _ => hG σ
    _ = _ := by
      have hh (σ : Equiv.Perm (Fin (n + 1))) :
          (∏ i, fieldMass (F (σ i))) = ∏ i, fieldMass (F i) :=
        Equiv.prod_comp σ (fun i => fieldMass (F i))
      simp only [B, Finset.prod_mul_distrib, hh, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The D4 finite-field mass also pays for absolute summation over the
restored anchor. The packet cost is independent of every relative site. -/
theorem TreeWords.anchorTest_mass_le (P : TreeWords) {j d : ℕ}
    (q : Probe j (2 * (d + 1))) :
    (∑' t : Position, ‖P.anchorTest q t‖) ≤
      P.symbolMass d * (∏ i, ∑' t, ‖packetAt (q.packet i) t‖) := by
  classical
  let B := ∏ i, ∑' t, ‖packetAt (q.packet i) t‖
  let f (M : WeightedWord) (t : Position) :=
    M.2.weight * (if h : M.1 = d then
      wordTest q (fun i => printedFieldTranslate t ((h ▸ M.2.field) i)) else 0)
  let m (M : WeightedWord) :=
    if M.1 = d then ‖M.2.weight‖ * (((2 * (M.1 + 1)).factorial : ℝ) *
      ∏ i, fieldMass (M.2.field i)) else 0
  have hterm (M : WeightedWord) :
      Summable (fun t => ‖f M t‖) ∧ (∑' t, ‖f M t‖) ≤ m M * B := by
    obtain ⟨k, M⟩ := M
    by_cases h : k = d
    · subst k
      simp only [f, m, dite_true, ite_true, norm_mul, tsum_mul_left]
      refine ⟨((preparedParent_wordTest_hasSum_anchors (n := 2 * d + 1) q
        M.field).summable.norm.mul_left _), ?_⟩
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (anchoredWord_mass (n := 2 * d + 1) q M.field) (norm_nonneg _)
    · simp [f, m, h]
  have he (t : Position) : P.anchorTest q t = ∑ i : Fin P.length, f (P.get i) t := by
    unfold TreeWords.anchorTest
    exact P.read_eq_sum_get _
  simp_rw [he]
  refine (norm_tsum_finset_sum_le Finset.univ _ (fun i _ => (hterm (P.get i)).1)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => (hterm (P.get i)).2)).trans_eq ?_
  rw [← Finset.sum_mul]
  congr 1
  change ∑ i : Fin P.length, m (P.get i) = P.symbolMass d
  rw [← P.sumWords_eq_sum_get m]
  simp only [TreeWords.sumWords, TreeWords.symbolMass, m, mul_assoc]

private theorem hasSum_cellAnchors_of_norm {I : Type*} {g : I × Position → ℂ} {a : I → ℂ}
    {C : ℂ} (hg : Summable fun u => ‖g u‖)
    (hp : ∀ i, HasSum (fun t => g (i, t)) (a i)) (hC : HasSum a C) :
    let F (u : I × (Fin 2 × Position)) := g (u.1, preparedParentCellAnchorEquiv u.2)
    Summable (fun u => ‖F u‖) ∧ HasSum F C := by
  have hG : HasSum g (∑' u, g u) := hg.of_norm.hasSum
  have he : (∑' u, g u) = C := (hG.prod_fiberwise hp).unique hC
  let e := Equiv.prodCongr (Equiv.refl I) preparedParentCellAnchorEquiv
  refine ⟨hg.comp_injective e.injective, (e.hasSum_iff (f := g)).mpr ?_⟩
  rwa [← he]

private theorem TreeWords.summable_joint_anchorTest_of_symbolMass {I : Type*} (P : I → TreeWords)
    {j d : ℕ} (q : Probe j (2 * (d + 1))) (hm : Summable fun p => (P p).symbolMass d) :
    Summable (fun u : I × Position => ‖(P u.1).anchorTest q u.2‖) := by
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun p => ((P p).hasSum_anchorTest q).summable.norm, ?_⟩
  exact (hm.mul_right (∏ i, ∑' t, ‖packetAt (q.packet i) t‖)).of_nonneg_of_le
    (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun p => (P p).anchorTest_mass_le q

/-- D4 on a fixed printed tree controls the joint relative placements
and both checkerboard starts. Its signed sum is the same tested folded
tree used by the complete printed series. -/
theorem ShellTree.hasSum_cellAnchors_placements (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (hz : ‖((s (Fin.last j)).2 : ℂ)‖ < 1)
    (τ : ShellTree j) (d : ℕ) (q : Probe (j + 1) (2 * (d + 1))) :
    let F (u : τ.Positions j × (Fin 2 × Position)) :=
      (τ.words a j s 0 u.1).anchorTest q (preparedParentCellAnchorEquiv u.2)
    Summable (fun u => ‖F u‖) ∧
      HasSum F (torusPairing q fun k => ∑' p : τ.Positions j, τ.foldedParentSymbol a j s p d q.color k) := by
  obtain ⟨C, _, hC⟩ := τ.symbolMass_placement_bound a j s hZ hD d
  let P := τ.words a j s 0
  exact hasSum_cellAnchors_of_norm (g := fun u => (P u.1).anchorTest q u.2)
    (TreeWords.summable_joint_anchorTest_of_symbolMass P q
      (τ.summable_symbolMass_of_placement_bound a j s 0 d (hC 0)))
    (fun p => (P p).hasSum_anchorTest q)
    (τ.hasSum_foldedParentSymbol a j s hZ hD hz d q)

end TiltedIsing.Impl.Reference.GMT17Printed
