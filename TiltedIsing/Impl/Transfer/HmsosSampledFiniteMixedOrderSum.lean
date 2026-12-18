-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalIncoming
import Mathlib.Tactic

/-! # Summing the actual sampled mixed row defects -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The engineering weight in the full signed sampled word norm.
It includes the derivative factor at the complete outgoing word. -/
@[expose] noncomputable def hmsosSampledFiniteMixedWeight
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (s ρ : ℝ)
    (q : HmsosSampledShellAbsoluteWord Γ d) : ℝ :=
  ρ ^ (2 * (q.1.val + 1)) * (Real.sqrt s) ^ (2 * (q.1.val + 1)) *
    s ^ jetWordOrder (fun a => (q.2 a).1)

theorem hmsosSampledFiniteMixedWeight_nonneg
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (q : HmsosSampledShellAbsoluteWord Γ d) :
    0 ≤ hmsosSampledFiniteMixedWeight Γ s ρ q := by
  unfold hmsosSampledFiniteMixedWeight
  positivity

theorem hmsosSampledFiniteMixedWeight_perm
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (s ρ : ℝ) (k : Fin d)
    (q : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ])
    (σ : Equiv.Perm (Fin (2 * (k.val + 1)))) :
    hmsosSampledFiniteMixedWeight Γ s ρ ⟨k, q ∘ σ⟩ =
      hmsosSampledFiniteMixedWeight Γ s ρ ⟨k, q⟩ := by
  unfold hmsosSampledFiniteMixedWeight jetWordOrder
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp σ (fun i => (q i).1.2.order)]

/-- Pass a summable signed order defect to the alternating absolute
word chart. The coordinate estimate is taken before either signed row
is alternated. This keeps the same coefficient on both sides of the
comparison and requires no bound for the count of exterior words. -/
theorem hmsosSampledShell_alternatingOrderDefect_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ}
    (T P : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (W : HmsosSampledShellAbsoluteWord Γ d → ℝ)
    (hW : ∀ q, 0 ≤ W q)
    (hperm : ∀ (k : Fin d) (q : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ])
      (σ : Equiv.Perm (Fin (2 * (k.val + 1)))), W ⟨k, q ∘ σ⟩ = W ⟨k, q⟩)
    (hT : ∀ q, Summable fun r => ‖T r q‖)
    (hP : ∀ q, Summable fun r => ‖P r q‖) :
    (∑ q, W q * ‖hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' r, T r q) q -
        hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' r, P r q) q‖) ≤
      ∑' r, ∑ q, W q * ‖T r q - P r q‖ := by
  classical
  refine (hmsosSampledShell_alternatingAbsoluteRow_defect_le Γ _ _ W hW hperm).trans ?_
  have hS (q : HmsosSampledShellAbsoluteWord Γ d) :
      Summable fun r => ‖T r q - P r q‖ :=
    ((hT q).add (hP q)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sub_le _ _)
  rw [Summable.tsum_finsetSum (fun q _ => (hS q).mul_left (W q))]
  apply Finset.sum_le_sum
  intro q _
  rw [tsum_mul_left, ← (hT q).of_norm.tsum_sub (hP q).of_norm]
  exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hS q)) (hW q)

/-- Sum the measured row at one shell of the finite history. The
planar row in the comparison includes the outgoing field factor in
the same units as the measured row (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridWordHistory_succ_defect_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {d n : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (G : HmsosCanonicalSampledShells d)
    (κ ρ : ℝ) (s : ℕ → ℝ) (U : ℕ → FiniteVolumeJetChart Γ)
    (K₀ : HmsosSampledShellAbsoluteWord Γ d → ℂ) (j : ℕ)
    (P : ℕ → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (W : HmsosSampledShellAbsoluteWord Γ d → ℝ)
    (hW : ∀ q, 0 ≤ W q)
    (hperm : ∀ (k : Fin d) (q : Fin (2 * (k.val + 1)) → JetLeg × Q[Γ])
      (σ : Equiv.Perm (Fin (2 * (k.val + 1)))), W ⟨k, q ∘ σ⟩ = W ⟨k, q⟩) :
    let K := hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ s U K₀
    let row := hmsosSampledShell_gridOrderRow Γ τ grid site G j κ ρ (s j) (U j)
    let T (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :=
      (G.fieldScale j) ^ (2 * (q.1.val + 1)) * (row (K j) r q - row 0 r q)
    (∀ q, Summable fun r => ‖T r q‖) →
    (∀ q, Summable fun r => ‖P r q‖) →
    (∑ q, W q * ‖K (j + 1) q -
        hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' r, P r q) q‖) ≤
      ∑' r, ∑ q, W q * ‖T r q - P r q‖ := by
  intro K row T hT hP
  have hnext : K (j + 1) =
      hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' r, T r q) := by
    have he : (fun q : HmsosSampledShellAbsoluteWord Γ d =>
        (G.fieldScale j) ^ (2 * (q.1.val + 1)) * ∑' r, (row (K j) r q - row 0 r q)) =
        fun q => ∑' r, T r q := by
      funext q
      exact tsum_mul_left.symm
    change hmsosSampledShell_gridWordHistory Γ τ grid site G κ ρ s U K₀ (j + 1) = _
    rw [hmsosSampledShell_gridWordHistory]
    exact congrArg (hmsosSampledShell_alternatingAbsoluteRow Γ) he
  rw [hnext]
  exact hmsosSampledShell_alternatingOrderDefect_le Γ T P W hW hperm hT hP

/-- A normally summed signed comparison and a normally summed reference
give normal convergence of every measured coordinate. Positivity at the
individual word is enough and the proof spends no cardinality factor. -/
theorem hmsosSampledShell_orderSummable_of_weightedDefect
    {I : Type*} [Fintype I] (T P : ℕ → I → ℂ) (W : I → ℝ) (hW : ∀ i, 0 < W i)
    (hP : ∀ i, Summable (fun r => ‖P r i‖))
    (hDefect : Summable (fun r => ∑ i, W i * ‖T r i - P r i‖)) :
    ∀ i, Summable (fun r => ‖T r i‖) := by
  classical
  intro i
  have h : Summable (fun r => W i * ‖T r i - P r i‖) :=
    hDefect.of_nonneg_of_le (fun _ => mul_nonneg (hW i).le (norm_nonneg _)) fun r =>
      Finset.single_le_sum (f := fun j => W j * ‖T r j - P r j‖)
        (fun j _ => mul_nonneg (hW j).le (norm_nonneg _)) (Finset.mem_univ i)
  have hdiff := (summable_mul_left_iff (hW i).ne').mp h
  refine (hdiff.add (hP i)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
  simpa [sub_add_cancel] using (norm_add_le (T r i - P r i) (P r i))

/-- Restore the ordinary row after summing the signed mixed defect.
The causal field factor can be undone because its nonzero value is
independent of the order. This division concerns only the field
normalization. -/
theorem hmsosSampledShell_orderSummable_of_scaledDifference
    {I : Type*} (S O : ℕ → I → ℂ) (a : I → ℂ) (ha : ∀ i, a i ≠ 0)
    (hO : ∀ i, Summable (fun r => ‖O r i‖))
    (hS : ∀ i, Summable (fun r => ‖a i * (S r i - O r i)‖)) :
    ∀ i, Summable (fun r => ‖S r i‖) := by
  intro i
  have h : Summable (fun r => ‖a i‖ * ‖S r i - O r i‖) := by
    simpa only [norm_mul] using hS i
  have hdiff := (summable_mul_left_iff (norm_ne_zero_iff.mpr (ha i))).mp h
  refine (hdiff.add (hO i)).of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_)
  simpa [sub_add_cancel] using (norm_add_le (S r i - O r i) (O r i))

end TiltedIsing.Impl.Transfer

end
