-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceRelativePairing
public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceCovarianceRepresentatives

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BirthLineShell
import Mathlib.Tactic

/-! # Finite approximation in the relative pairing budget -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- For a fixed prefix depth, the old-unit pairings admit simultaneous finite
approximation in every relative pairing budget. Representatives retain the
primitive hypotheses of the family from which they were selected. -/
theorem Item5PrescribedExpansion.exists_finite_relativePairing_cover_of_shellControl
    {D : KernelChart} (U : Set (Item5PrescribedExpansion D)) (J : ℕ)
    {κ κWide c₁ cΓ M d : ℝ} (hκ : 0 ≤ κ) (hwide : κ < κWide)
    (h₁ : 0 < c₁) (hΓ : 0 < cΓ) (hM : 0 < M) (hd : 0 < d)
    (hShell : ∀ X ∈ U, ∀ t ≤ J, D.item5ShellControl t (X.oldPair t) κWide c₁ cΓ M) :
    ∃ T ⊆ U, T.Finite ∧ ∀ X ∈ U, ∃ Y ∈ T,
      ∀ t ≤ J, X.RelativePairing Y t κ c₁ cΓ M d := by
  classical
  let I := {i : Fin (J + 1) × Option (Fin 2) × Option (Fin 2) × JetLeg × JetLeg //
    D.loc = .sine ∧ 0 < i.1.val ∨ i.2.1 = none ∧ i.2.2.1 = none}
  let s (i : I) := infraredScale D.shell i.val.1.val
  let f (X : Item5PrescribedExpansion D) (i : I) (x : Pt) :=
    sineWickCovariance (X.oldPair i.val.1.val).value i.val.2.1 i.val.2.2.1
      (i.val.2.2.2.1, x) (i.val.2.2.2.2, 0)
  let left (i : I) := item5CenteredLegCost (M * s i) (s i) i.val.2.1 i.val.2.2.2.1
  let right (i : I) := item5CenteredLegCost (M * s i) (s i) i.val.2.2.1 i.val.2.2.2.2
  have hs (i : I) : 0 < s i := div_pos D.shell.dStar.property (by positivity)
  have hcost (i : I) (a : Option (Fin 2)) (l : JetLeg) :
      0 < item5CenteredLegCost (M * s i) (s i) a l := by
    have hi := hs i
    cases a <;> simp only [item5CenteredLegCost, Option.elim_none, Option.elim_some] <;> positivity
  let C (i : I) := c₁ / s i * left i * right i
  have hC (i : I) : 0 ≤ C i :=
    (mul_pos (mul_pos (div_pos h₁ (hs i)) (hcost i _ _)) (hcost i _ _)).le
  let B := ∑ i : I, C i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hC i
  have hmass (X : Item5PrescribedExpansion D) (hX : X ∈ U) (i : I) :
      (∑' x, ENNReal.ofReal (‖f X i x‖ * jetKernelOneStepLineWeight κWide (s i) x)) ≤
        ENNReal.ofReal B := by
    have h := (centeredLine_rows_of_shell i.val.1.val (X.oldPair i.val.1.val)
      (hShell X hX i.val.1.val (Nat.le_of_lt_succ i.val.1.isLt)) i.val.2.2.2.1 i.val.2.2.2.2
      i.val.2.1 i.val.2.2.1 0 0 i.property).1
    have hrow : Summable (fun x => ‖f X i x‖ * jetKernelOneStepLineWeight κWide (s i) x) ∧
        (∑' x, ‖f X i x‖ * jetKernelOneStepLineWeight κWide (s i) x) ≤ C i := by
      simpa only [zero_add, sub_zero] using h
    have hnonneg (x : Pt) : 0 ≤ ‖f X i x‖ * jetKernelOneStepLineWeight κWide (s i) x :=
      mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hrow.1]
    exact ENNReal.ofReal_le_ofReal (hrow.2.trans (Finset.single_le_sum (fun k _ => hC k)
      (Finset.mem_univ i)))
  let E (i : I) := d * min (c₁ / s i) (cΓ * s i) * left i * right i
  have hE (i : I) : 0 < E i :=
    mul_pos (mul_pos (mul_pos hd (lt_min (div_pos h₁ (hs i)) (mul_pos hΓ (hs i))))
      (hcost i _ _)) (hcost i _ _)
  let R := insert (1 : ℝ) (Finset.univ.image E)
  have hR : R.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  let e := R.min' hR
  have he : 0 < e := by
    have hm := R.min'_mem hR
    rcases Finset.mem_insert.mp hm with h | h
    · change e = 1 at h
      rw [h]
      exact zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      change E i = e at hi
      rw [← hi]
      exact hE i
  obtain ⟨T, hT, hFinite, hClose⟩ :=
    covarianceLine_exists_finite_representatives_of_wide_mass U f s hs hwide hB hmass e he
  refine ⟨T, hT, hFinite, ?_⟩
  intro X hX
  obtain ⟨Y, hY, hXY⟩ := hClose X hX
  refine ⟨Y, hY, fun t ht => relativePairing_of_centeredLineMass X Y t hκ h₁.le hΓ.le hM.le hd.le ?_⟩
  intro _ α β hab l r
  let i : I := ⟨(⟨t, Nat.lt_succ_of_le ht⟩, α, β, l, r), hab⟩
  have hei : e ≤ E i := R.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem E (Finset.mem_univ i)))
  have hline := (hXY i).le.trans (ENNReal.ofReal_le_ofReal hei)
  refine le_trans ?_ hline
  apply le_of_eq
  apply tsum_congr
  intro x
  change ENNReal.ofReal (‖f Y i x - f X i x‖ * jetKernelOneStepLineWeight κ (s i) x) = _
  rw [norm_sub_rev]

end TiltedIsing.Impl.RG.Packet3
