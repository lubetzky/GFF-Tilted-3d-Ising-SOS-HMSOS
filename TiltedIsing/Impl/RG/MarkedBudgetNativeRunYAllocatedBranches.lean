-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYBranchBlock
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYAllocationArity
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusMarkedBranchingMass
import Mathlib.Tactic

/-! # Joint absolute mass over fixed-word owners and branching addresses -/

public section

namespace TiltedIsing.Impl.RG

open Packet3

/-- Sum the routed fixed-word branch coefficients before merging the
owners. The physical positions and the complete incoming degrees remain
in the same nonnegative summability statement. -/
theorem sourceRGRawColorContraction_allocatedBranches_summable_of_fixedOrder
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    {m : ℕ} (hm : 0 < m) (ζ : ℂ) {u : ℝ} (hu : 0 ≤ u)
    (hSmall : (c₁ / cΓ) / 2 * u < 1)
    (hReserve : Real.sqrt (‖ζ⁻¹‖ / 2) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (U K : (r : ℕ) → (Fin m → Fin (r + 2)) → Fin (r + 2) → SourceRGRawKernel)
    (hK : ∀ r o i, i ≠ o ⟨0,hm⟩ → ∀ n α x t,
      ‖K r o i n α (fun j => x j + t)‖ = ‖K r o i n α x‖)
    (hUK : ∀ r o i n α x, 2 ≤ n → ‖U r o i n α x‖ ≤ ‖K r o i n α x‖)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) :
    let F (r : ℕ) (o : Fin m → Fin (r + 2)) (i : Fin (r + 2)) (n : ℕ) :=
      sourceRGChildMassTerm (i = o ⟨0,hm⟩) (0 : Fin (n + 2)) κ s 0 (K r o i)
    let A (r : ℕ) (o : Fin m → Fin (r + 2)) (i : Fin (r + 2)) (n : ℕ) :=
      if 2 ≤ n then ((ρ * Real.sqrt s) ^ n / (n.factorial : ℝ)) * ∑' z, F r o i (n - 2) z else 0
    (∀ r o i n, Summable (F r o i n)) →
    (∀ r o i, Summable (A r o i)) →
    (∀ r o i, (∑' n, A r o i n) ≤
      if i ∈ Finset.univ.image o then b (Fintype.card {j : Fin m // o j = i}) else u) →
    let I := Σ r : ℕ, (Fin m → Fin (r + 2)) × (Fin (r + 2) → ℕ)
    let Z (v : I) := Σ z : SourceRGBilinearOutgoingSector v.2.2,
      (Fin z.datum.external → JetLeg) × (Fin z.datum.external → ℤ × ℤ)
    Summable fun v : Σ i, Z i =>
      if ∀ i, 2 ≤ v.1.2.2 i ∧ Even (v.1.2.2 i) then
        let D := v.2.1.datum
        let n := D.external
        sourceAllocationFactor v.1.2.1 * (hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, v.2.2⟩ *
          ‖ζ⁻¹ ^ (n / 2) * ((v.1.1 + 2).factorial : ℂ)⁻¹ *
            sourceRGRawColorContraction g (v.1.1 + 2) D (U v.1.1 v.1.2.1) n v.2.2.1 v.2.2.2‖)
      else 0 := by
  classical
  intro F A hF hAs hCap I Z
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  let τ := Real.sqrt cΓ / ρ
  let lam := c₁ / cΓ
  have hA (r o i n) : 0 ≤ A r o i n := by
    unfold A
    split
    · apply mul_nonneg (by positivity [G.scale_pos])
      apply tsum_nonneg
      intro z
      unfold F sourceRGChildMassTerm jetPositionWeight
      split_ifs <;> positivity
    · exact le_rfl
  let bound (v : I) := sourceAllocationFactor v.2.1 *
    (jetKernelOneStepCountedBranching v.2.2 a τ lam * ∏ i, A v.1 v.2.1 i (v.2.2 i))
  have hBound : Summable bound := sourceRGFixedMark_countedBranching_summable_of_fixedOrder hm
    (Real.sqrt_nonneg _) (div_nonneg (Real.sqrt_nonneg _) hρ.le)
    (div_nonneg G.line_pos.le G.gram_pos.le) hReserve hu hSmall b hb A hA hAs hCap
  let row (v : I) (z : Z v) :=
    if ∀ i, 2 ≤ v.2.2 i ∧ Even (v.2.2 i) then
      let D := z.1.datum
      let n := D.external
      sourceAllocationFactor v.2.1 * (hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨n, z.2⟩ *
        ‖ζ⁻¹ ^ (n / 2) * ((v.1 + 2).factorial : ℂ)⁻¹ *
          sourceRGRawColorContraction g (v.1 + 2) D (U v.1 v.2.1) n z.2.1 z.2.2‖)
    else 0
  have hrow (v : I) (z : Z v) : 0 ≤ row v z := by
    unfold row
    split
    · apply mul_nonneg (sourceAllocationFactor_le_one _).1
      unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
      positivity [G.scale_pos]
    · exact le_rfl
  have hfiber (v : I) : Summable (row v) ∧ (∑' z, row v z) ≤ bound v := by
    obtain ⟨r, o, f⟩ := v
    by_cases hf : ∀ i, 2 ≤ f i ∧ Even (f i)
    · have h := sourceRGRawColorContraction_branchBlock_le_of_dominatedDegreeMass
        G hρ f hf (o ⟨0,hm⟩) (U r o) (K r o)
        (fun i hi α x t => hK r o i hi (f i) α x t)
        (fun i α x => hUK r o i (f i) α x (hf i).1) ζ
        (fun i => hF r o i (f i - 2))
      have he (i) : A r o i (f i) =
          ((ρ * Real.sqrt s) ^ (f i - 2 + 2) / ((f i - 2 + 2).factorial : ℝ)) *
            ∑' z, F r o i (f i - 2) z := by
        simp only [A, if_pos (hf i).1, Nat.sub_add_cancel (hf i).1]
      refine ⟨by simpa only [row, if_pos hf] using h.1.mul_left (sourceAllocationFactor o), ?_⟩
      simp only [row, if_pos hf, tsum_mul_left, bound, he]
      exact mul_le_mul_of_nonneg_left h.2 (sourceAllocationFactor_le_one o).1
    · have h₀ : 0 ≤ bound ⟨r, o, f⟩ := by
        unfold bound
        exact mul_nonneg (sourceAllocationFactor_le_one o).1
          (mul_nonneg (by unfold jetKernelOneStepCountedBranching a τ lam
                          positivity [G.line_pos, G.gram_pos])
            (Finset.prod_nonneg fun i _ => hA r o i (f i)))
      simpa only [row, if_neg hf, tsum_zero] using
        And.intro (summable_zero : Summable (fun _ : Z ⟨r, o, f⟩ => (0 : ℝ))) h₀
  refine (summable_sigma_of_nonneg (fun v : Σ i, Z i => hrow v.1 v.2)).mpr ⟨
    fun v => (hfiber v).1, hBound.of_nonneg_of_le (fun v => tsum_nonneg (hrow v))
      (fun v => (hfiber v).2)⟩

end TiltedIsing.Impl.RG
