-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageAssembly

import Mathlib.Tactic

/-! # Absolute summation over line lifts and residual entry images -/

public section
open scoped BigOperators Classical

namespace TiltedIsing.Impl.RG

/-- After lifting the tree and external lines, the residual determinant
may depend on the lift. Its weighted bound is uniform in the lift, so the
joint absolute sum pays only the line rows and that bound. -/
theorem torusFirstStep_jointLift_budget
    {A I : Type*} (line : A → ℂ) (residual : A → I → ℂ)
    (lineWeight : A → ℝ) (residualWeight : A → I → ℝ) (B : ℝ)
    (hw : ∀ p, 0 ≤ lineWeight p) (hv : ∀ p z, 0 ≤ residualWeight p z)
    (hl : Summable (fun p => lineWeight p * ‖line p‖))
    (hr : ∀ p, Summable (fun z => residualWeight p z * ‖residual p z‖) ∧
      (∑' z, residualWeight p z * ‖residual p z‖) ≤ B) :
    let mass := fun j : Σ _ : A, I =>
      lineWeight j.1 * residualWeight j.1 j.2 * ‖line j.1 * residual j.1 j.2‖
    Summable mass ∧ (∑' j, mass j) ≤ (∑' p, lineWeight p * ‖line p‖) * B := by
  intro mass
  let a (p : A) := lineWeight p * ‖line p‖
  let m (j : Σ _ : A, I) := a j.1 * (residualWeight j.1 j.2 * ‖residual j.1 j.2‖)
  have ha p : 0 ≤ a p := mul_nonneg (hw p) (norm_nonneg _)
  have hm j : 0 ≤ m j := mul_nonneg (ha _) (mul_nonneg (hv _ _) (norm_nonneg _))
  have hf (p : A) : Summable (fun z : I => m ⟨p, z⟩) ∧
      (∑' z : I, m ⟨p, z⟩) ≤ a p * B := by
    change Summable (fun z : I => a p * (residualWeight p z * ‖residual p z‖)) ∧
      (∑' z : I, a p * (residualWeight p z * ‖residual p z‖)) ≤ a p * B
    refine ⟨(hr p).1.mul_left (a p), ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hr p).2 (ha p)
  have h := torusFirstStep_imageSigma_budget m (fun p => a p * B) hm (hl.mul_right B) hf
  have he : mass = m := by
    funext j
    simp only [mass, m, a, norm_mul]
    ring
  rw [he, ← tsum_mul_right]
  exact h

/-- The quotient and planar closing predicates can use the same signed
joint summand. The closure is imposed only after the positive budget. -/
theorem torusFirstStep_jointLift_hasSum_of_residualRows
    {A I : Type*} (line : A → ℂ) (residual : A → I → ℂ)
    (closed : A → I → Prop) (value : A → ℂ)
    (habs : Summable (fun j : Σ _ : A, I => ‖line j.1 * residual j.1 j.2‖))
    (h : ∀ p, HasSum (fun z => if closed p z then residual p z else 0) (value p)) :
    HasSum (fun j : Σ _ : A, I => if closed j.1 j.2 then line j.1 * residual j.1 j.2 else 0)
      (∑' p, line p * value p) := by
  let g (j : Σ _ : A, I) := if closed j.1 j.2 then line j.1 * residual j.1 j.2 else 0
  have hg : Summable (fun j => ‖g j‖) := habs.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
    unfold g
    split
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (line j.1 * residual j.1 j.2)
  have hf (p : A) : HasSum (fun z => g ⟨p, z⟩) (line p * value p) := by
    simpa only [g, mul_ite, mul_zero] using (h p).mul_left (line p)
  have he := torusFirstStep_imageSigma_tsum g (fun p => line p * value p) hg hf
  exact he ▸ hg.of_norm.hasSum

end TiltedIsing.Impl.RG
