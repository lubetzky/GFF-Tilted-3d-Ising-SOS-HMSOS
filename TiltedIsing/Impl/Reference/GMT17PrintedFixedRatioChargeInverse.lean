-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeTest
public import TiltedIsing.External.Defs.GMT17PrintedFunctionalStep
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import Mathlib.Tactic

/-! # Inverting the common charge probes on the printed successor -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped ContDiff

/-- Undo the site offset in the common charge probe. Its support stays
inside the same slow packet domain. -/
noncomputable def printedInverseChargeProbe {j n : ℕ}
    (q : Probe j n) (α : Fin n → Fin 4) : Probe j n where
  color := α
  packet i :=
    { density := fun p => positionCharacter (-p) (chartCellSite (α i) 0) * (q.packet i).density p
      smooth := by
        have hp : ContDiff ℝ ∞ (fun p : Momentum => positionCharacter (-p) (chartCellSite (α i) 0)) := by
          unfold positionCharacter
          apply ((Complex.contDiff_exp : ContDiff ℂ ∞ Complex.exp).restrict_scalars ℝ).comp
          exact (Complex.ofRealCLM.contDiff.comp
            (((contDiff_fst.comp contDiff_neg).mul contDiff_const).add
              ((contDiff_snd.comp contDiff_neg).mul contDiff_const))).mul contDiff_const
        exact hp.mul (q.packet i).smooth
      supported := fun p hp => (q.packet i).supported (right_ne_zero_of_mul hp) }

private theorem printedInverseChargeProbe_density {j n : ℕ}
    (q : Probe j n) (α γ : Fin n → Fin 4) (i : Fin n) (p : Momentum) :
    ((preparedParentChargeProbe (printedInverseChargeProbe q α) γ).packet i).density p =
      chartMajoranaInverseEntry (γ i) (α i) * (q.packet i).density p := by
  simp only [preparedParentChargeProbe, preparedParentChargePacket, printedInverseChargeProbe,
    ← mul_assoc, ← preparedParent_positionCharacter_add_momentum, add_neg_cancel]
  simp [positionCharacter]

private theorem printedInverseChargeProbe_torusPairing {j n : ℕ}
    (q : Probe j (n + 1)) (α γ : Fin (n + 1) → Fin 4)
    (F : (Fin (n + 1) → Momentum) → ℂ) :
    torusPairing (preparedParentChargeProbe (printedInverseChargeProbe q α) γ) F =
      (∏ i, chartMajoranaInverseEntry (γ i) (α i)) * torusPairing (⟨γ, q.packet⟩ : Probe j (n + 1)) F := by
  unfold torusPairing
  have hcolor : (preparedParentChargeProbe (printedInverseChargeProbe q α) γ).color = γ := rfl
  simp only [hcolor, printedInverseChargeProbe_density, Finset.prod_mul_distrib]
  simp_rw [mul_left_comm (F _), integral_const_mul]
  ring

private theorem printedInverseChargeProbe_treeValue (a : ℝ) (j d : ℕ) (s : ShellHistory j)
    (τ : GN j d) (q : Probe (j + 1) (2 * (d + 1))) (α γ : Fin (2 * (d + 1)) → Fin 4) :
    Functional.treeValue a j s d τ (preparedParentChargeProbe (printedInverseChargeProbe q α) γ) =
      (∏ i, chartMajoranaInverseEntry (γ i) (α i)) *
        Functional.treeValue a j s d τ ⟨γ, q.packet⟩ := by
  cases j with
  | zero =>
    unfold Functional.treeValue
    simp_rw [show (preparedParentChargeProbe (printedInverseChargeProbe q α) γ).color = γ from rfl,
      printedInverseChargeProbe_torusPairing (n := 2 * d + 1), tsum_mul_left]
    rfl
  | succ j =>
    rcases τ with (h | τ)
    · rcases h with ⟨h⟩
      subst d
      unfold Functional.treeValue localQuartic
      simp only [show (preparedParentChargeProbe (printedInverseChargeProbe q α) γ).color = γ from rfl]
      exact printedInverseChargeProbe_torusPairing q α γ _
    · unfold Functional.treeValue
      simp_rw [show (preparedParentChargeProbe (printedInverseChargeProbe q α) γ).color = γ from rfl,
        printedInverseChargeProbe_torusPairing (n := 2 * d + 1), tsum_mul_left]
      rfl

/-- The printed successor is recovered from the rotated tests by the
inverse basis change. This uses the signed tree sum in the supplied step. -/
theorem printedInverseChargeProbe_of_step {a : ℝ} {j : ℕ} {s : ShellHistory j}
    {V : Action (j + 1)} (hV : Functional.Step a j s V) (d : ℕ)
    (q : Probe (j + 1) (2 * (d + 1))) :
    (∑ α : Fin (2 * (d + 1)) → Fin 4,
      (∏ i, chartMajoranaEntry (α i) (q.color i)) *
        ∑ γ : Fin (2 * (d + 1)) → Fin 4, V d (preparedParentChargeProbe (printedInverseChargeProbe q α) γ)) =
      V d q := by
  classical
  let I := Fin (2 * (d + 1)) → Fin 4
  have hv (α γ : I) : V d (preparedParentChargeProbe (printedInverseChargeProbe q α) γ) =
      (∏ i, chartMajoranaInverseEntry (γ i) (α i)) * V d ⟨γ, q.packet⟩ :=
    (hV.2 d _).unique (((hV.2 d ⟨γ, q.packet⟩).mul_left _).congr_fun
      fun τ => printedInverseChargeProbe_treeValue a j d s τ q α γ)
  have hm (γ δ : Fin 4) :
      (∑ α : Fin 4, chartMajoranaEntry α δ * chartMajoranaInverseEntry γ α) =
        if γ = δ then 1 else 0 := by
    have h := congrFun (congrFun chartMajoranaInverseEntry_mul.2 γ) δ
    simpa only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, mul_comm] using h
  simp only [hv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hs (γ : I) :
      (∑ α : I, (∏ i, chartMajoranaEntry (α i) (q.color i)) *
          ((∏ i, chartMajoranaInverseEntry (γ i) (α i)) * V d ⟨γ, q.packet⟩)) =
        (∏ i, if γ i = q.color i then (1 : ℂ) else 0) * V d ⟨γ, q.packet⟩ := by
    simp_rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.sum_mul]
    rw [← Fintype.prod_sum (fun i α => chartMajoranaEntry α (q.color i) *
      chartMajoranaInverseEntry (γ i) α)]
    simp only [hm]
  change (∑ γ : I, ∑ α : I, (∏ i, chartMajoranaEntry (α i) (q.color i)) *
    ((∏ i, chartMajoranaInverseEntry (γ i) (α i)) * V d ⟨γ, q.packet⟩)) = V d q
  simp only [hs]
  have he (γ : I) : (∏ i, if γ i = q.color i then (1 : ℂ) else 0) =
      if γ = q.color then 1 else 0 := by
    by_cases h : γ = q.color
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      rw [ite_eq_right h]
      exact Finset.prod_eq_zero (f := fun i => if γ i = q.color i then (1 : ℂ) else 0)
        (Finset.mem_univ i) (ite_eq_right hi)
  simp only [he, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single q.color]
  · simp only [ite_true]
  · intro γ _ hγ
    exact ite_eq_right hγ
  · simp

end TiltedIsing.Impl.Reference.GMT17Printed
