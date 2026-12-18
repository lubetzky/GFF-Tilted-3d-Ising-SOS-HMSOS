-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedMass
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Lifted shell tree mass with one spatially anchored endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- The positive tree mass for the shell in the proof of Lemma 5.47 [`lem:one-insertion-rg`], counted
with the marked input at the root. Its pivot displacement from the
distinguished position is summed using the absolute marked row. Ordinary
inputs use the existing translation-relative rows. This estimate counts
only the tree mass before the residual determinant and endpoint projections. -/
theorem witnessEndpoint_liftedHistoryMass_sum_le
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (κ s B : ℝ) (hs : 0 < s) (hB : 0 ≤ B)
    (hsum : ∀ l m, Summable (fun z =>
      ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z))
    (hline : ∀ l m, (∑' z, ‖g (l, z) (m, 0)‖ * jetKernelOneStepLineWeight κ s z) ≤ B / s ^ 2)
    (N : (ℤ × ℤ) → Fin (r + 1) → ℝ) :
    let T (v : ℤ × ℤ) (i : Fin (r + 1))
      (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) // (y (pivot i)).2 = 0}) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
        ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + if i = root then v else 0)‖
    (∀ v i, Summable (T v i)) → (∀ v i, (∑' y, T v i y) ≤ N v i) →
    Summable (fun v => ∏ i, N v i) →
    let F := fun vz : Σ _ : ℤ × ℤ,
        {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
          (z ((a.words root).get (pivot root))).2 = 0} =>
      ∑ h, finiteVolumeBBFLiftedHistoryMass a h g K κ s
        (fun j => ((vz.2.val j).1, (vz.2.val j).2 + vz.1))
    Summable F ∧ (∑' vz, F vz) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
          ((∑' v, ∏ i, N v i) * B ^ r) := by
  classical
  intro T hTs hTN hNs F
  let K' (v : ℤ × ℤ) (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :=
    K i α (fun j => x j - x (pivot i) + if i = root then v else 0)
  have hK' v i α x t :
      ‖K' v i α (fun j => x j + t)‖ = ‖K' v i α x‖ := by
    simp only [K', add_sub_add_right_eq_sub]
  have hmass v := finiteVolumeBBF_liftedHistoryMass_sum_le a root pivot g hg (K' v)
    (hK' v) κ s B hs hB hsum hline (N v)
  have hrow (v) (i) (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
      (y (pivot i)).2 = 0}) :
      K' v i (fun j => (y.val j).1) (fun j => (y.val j).2) =
        K i (fun j => (y.val j).1) (fun j => (y.val j).2 + if i = root then v else 0) := by
    simp only [K', y.property, sub_zero]
  have hcount v := hmass v
    (fun i => by simpa only [hrow] using hTs v i)
    (fun i => by simpa only [hrow] using hTN v i)
  have hEq (v : ℤ × ℤ) (z : {z : Fin (q + q + n) → JetLeg × (ℤ × ℤ) //
      (z ((a.words root).get (pivot root))).2 = 0}) :
      F ⟨v, z⟩ = ∑ h, finiteVolumeBBFLiftedHistoryMass a h g (K' v) κ s z.val := by
    dsimp only [F]
    apply Finset.sum_congr rfl
    intro h _
    let z' := fun j => ((z.val j).1, (z.val j).2 + v)
    change finiteVolumeBBFLiftedHistoryMass a h g K κ s z' = _
    have hv (i : Fin (r+1)) :
        jetPositionWeight κ s (fun j => (z' ((a.words i).get j)).2) =
          jetPositionWeight κ s (fun j => (z.val ((a.words i).get j)).2) := by
      simp only [z', jetPositionWeight, jetPositionDiameter_translate]
    have hcov : jetKernelOneStepCovariance g (fun j => z' (Fin.castAdd n j)) =
        jetKernelOneStepCovariance g (fun j => z.val (Fin.castAdd n j)) := by
      ext i j
      simp only [jetKernelOneStepCovariance, z']
      exact hg v _ _
    have hweights :
        jetKernelOneStepHistoryLineWeight a κ s h z' =
          jetKernelOneStepHistoryLineWeight a κ s h z.val := by
      unfold jetKernelOneStepHistoryLineWeight
      simp only [z', add_sub_add_right_eq_sub]
    have hinput :
        ‖jetKernelOneStepInputProduct a K z'‖ = ‖jetKernelOneStepInputProduct a (K' v) z.val‖ := by
      simp only [jetKernelOneStepInputProduct, norm_prod]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = root
      · subst i
        simp only [K', z', z.property, sub_zero, ite_true]
      · simp only [K', z', ite_eq_right hi, add_zero]
        rw [hK i hi _ _ v]
        symm
        simpa only [sub_eq_add_neg] using hK i hi _ _ (-(z.val ((a.words i).get (pivot i))).2)
    unfold finiteVolumeBBFLiftedHistoryMass
    simp only [hv, hcov, hweights, hinput]
  let C : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i}))
  have hF (vz) : 0 ≤ F vz := by
    dsimp [F]
    exact Finset.sum_nonneg fun _ _ => by
      unfold finiteVolumeBBFLiftedHistoryMass
      refine mul_nonneg (mul_nonneg (norm_nonneg _) ?_) (mul_nonneg (norm_nonneg _) ?_)
      · exact Finset.prod_nonneg fun i _ =>
          mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le
      · unfold jetKernelOneStepHistoryLineWeight
        exact mul_nonneg (pow_nonneg (sq_nonneg s) _) (Finset.prod_nonneg fun _ _ => by
          unfold jetKernelOneStepLineWeight
          exact (Real.exp_pos _).le)
  have hslice (v : ℤ × ℤ) : Summable (fun z => F ⟨v, z⟩) ∧
      (∑' z, F ⟨v, z⟩) ≤ C * ((∏ i, N v i) * B^r) := by
    simpa only [hEq] using hcount v
  have houter : Summable (fun v => ∑' z, F ⟨v, z⟩) :=
    Summable.of_nonneg_of_le (fun v => tsum_nonneg (fun z => hF ⟨v,z⟩))
      (fun v => (hslice v).2) (hNs.mul_right (B^r) |>.mul_left C)
  have hsumF : Summable F :=
    (summable_sigma_of_nonneg hF).2 ⟨(fun v => (hslice v).1), houter⟩
  refine ⟨hsumF, ?_⟩
  rw [hsumF.tsum_sigma]
  have h := houter.tsum_le_tsum (fun v => (hslice v).2) (hNs.mul_right (B^r) |>.mul_left C)
  simpa only [tsum_mul_left, tsum_mul_right] using h

end TiltedIsing.Impl.Transfer
