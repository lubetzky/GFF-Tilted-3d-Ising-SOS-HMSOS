-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceAssembly
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceBranchSeries
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceSelfCount
import Mathlib.Tactic

/-! # Weighted canonical rows from the full marked degree count -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

private theorem sourceRGRawColorDifferenceRowMass_weighted_half_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ ρ s cΓ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (ζ : ℂ) {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (A B : SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨d.external, α, x⟩ *
        ‖ζ⁻¹‖ ^ (d.external / 2) * sourceRGRawColorDifferenceRowMass g s cΓ d A B α x ≤
      (∑ l : Fin (r + 1), 4 * (Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ d.external *
        (sourceAnchoredAreaWeight κ s 0 x *
          sourceRGRescaledColorRowMass g s cΓ d (Function.update (fun _ => B) l A) α x /
            (d.external.factorial : ℝ))) := by
  unfold sourceRGRawColorDifferenceRowMass
  by_cases hq : r ≤ d.pairs
  · rw [if_pos hq]
    let m (l : Fin (r + 1)) := sourceRGRescaledColorRowMass g s cΓ d
      (Function.update (fun _ => B) l A) α x
    have hm l : 0 ≤ m l := by
      unfold m sourceRGRescaledColorRowMass sourceRGAlternatingMarkedRowMass
        jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
      positivity
    have he : (∑ l, m l) / s ^ jetWordOrder α = ∑ l, m l / s ^ jetWordOrder α :=
      Finset.sum_div _ _ _
    rw [he, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    have hjet : (s / 2) ^ jetWordOrder α / s ^ jetWordOrder α ≤ 1 :=
      (div_le_one (pow_pos hs _)).mpr (pow_le_pow_left₀ (by positivity) (by linarith) _)
    let c := ((ρ * Real.sqrt (s / 2)) ^ d.external / (d.external.factorial : ℝ)) *
      ‖ζ⁻¹‖ ^ (d.external / 2) * sourceAnchoredAreaWeight κ (s / 2) 0 x
    have heq : hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨d.external, α, x⟩ *
        ‖ζ⁻¹‖ ^ (d.external / 2) * (m l / s ^ jetWordOrder α) =
        (c * m l) * ((s / 2) ^ jetWordOrder α / s ^ jetWordOrder α) := by
      dsimp only [hmsosSampledSourceDiscWeight, c]
      ring
    rw [heq]
    have hc : 0 ≤ c := by
      unfold c sourceAnchoredAreaWeight jetPositionWeight
      positivity
    exact (mul_le_of_le_one_right (mul_nonneg hc (hm l)) hjet).trans
      (sourceRGRescaledColorRowMass_normalized_half_le g hκ hρ hs ζ d
        (Function.update (fun _ => B) l A) α x)
  · rw [if_neg hq, mul_zero]
    apply Finset.sum_nonneg
    intro l _
    unfold sourceAnchoredAreaWeight jetPositionWeight sourceRGRescaledColorRowMass
      sourceRGAlternatingMarkedRowMass jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
    positivity

/-- The weighted single-input canonical rows are summable from the
complete anchored degree budget. The sole mark is the entire self
input, so its value envelope has no pinned ordinary slot
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorDifferenceRowMass_self_summable_of_degreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (A B : SourceRGRawKernel) :
    let a := Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρ
    let F (f : ℕ) := sourceRGChildMassTerm True (0 : Fin (f + 2)) κ s 0 A
    let D (f : ℕ) := ((ρ * Real.sqrt s) ^ (f + 2) / ((f + 2).factorial : ℝ)) *
      ∑' y, F f y
    let X (z : JetKernelOneStepCanonicalSelfIndex) :=
      (Fin z.datum.external → JetLeg) × (Fin z.datum.external → ℤ × ℤ)
    a + τ ≤ 4 / 5 → (∀ f, Summable (F f)) → Summable D →
    Summable (fun z : Σ d : JetKernelOneStepCanonicalSelfIndex, X d =>
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨z.1.datum.external, z.2⟩ *
        ‖ζ⁻¹‖ ^ (z.1.datum.external / 2) *
        sourceRGRawColorDifferenceRowMass g s cΓ z.1.datum A B z.2.1 z.2.2) := by
  intro a τ F D X ha hF hD
  apply (sourceRGRescaledSelfDifferenceWeight_summable_of_degreeMass G hρ ζ A ha hF hD).1.of_nonneg_of_le
  · intro z
    unfold sourceRGRawColorDifferenceRowMass
    split
    · unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
        sourceRGRescaledColorRowMass sourceRGAlternatingMarkedRowMass
        jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
      positivity [G.scale_pos]
    · simp
  · intro z
    have h := sourceRGRawColorDifferenceRowMass_weighted_half_le g κ ρ s cΓ
      G.kappa_nonneg hρ.le G.scale_pos ζ z.1.datum A B z.2.1 z.2.2
    have hu : Function.update (fun _ : Fin 1 => B) (0 : Fin 1) A = fun _ => A := by
      funext i
      rw [Fin.eq_zero i, Function.update_self]
    change _ ≤ ∑ l : Fin 1, 4 * (Real.sqrt (‖ζ⁻¹‖ / 2) * (ρ * Real.sqrt s)) ^ z.1.datum.external *
      (sourceAnchoredAreaWeight κ s 0 z.2.2 * sourceRGRescaledColorRowMass g s cΓ z.1.datum
        (Function.update (fun _ => B) l A) z.2.1 z.2.2 / (z.1.datum.external.factorial : ℝ)) at h
    rw [Fin.sum_univ_one, hu] at h
    exact h

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence on active canonical marked terms controls the
full branching majorant. Count each actual marked slot before collapsing
the finite sum into the output row (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorDifferenceRowMass_branch_summable_of_activeMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ ρ s cΓ : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (ζ : ℂ) (A B : SourceRGRawKernel)
    (hActive : Summable (fun z : SourceRGRescaledActiveBranchIndex =>
      sourceRGRescaledBranchDifferenceWeight g κ ρ s cΓ ζ z.val.2.1
        (Function.update (fun _ => B) z.val.2.2.1 A) z.val.2.2.2.1 z.val.2.2.2.2)) :
    let D := Σ r : ℕ, JetKernelOneStepColorDatum (r + 2)
    let X (z : D) := (Fin z.2.external → JetLeg) × (Fin z.2.external → ℤ × ℤ)
    Summable (fun z : Σ d : D, X d =>
      hmsosSampledSourceDiscWeight κ ρ (s / 2) 0 ⟨z.1.2.external, z.2⟩ *
        ‖ζ⁻¹‖ ^ (z.1.2.external / 2) *
        (((z.1.1 + 2).factorial : ℝ)⁻¹ *
          sourceRGRawColorDifferenceRowMass g s cΓ z.1.2 A B z.2.1 z.2.2)) := by
  intro D X
  let T (z : SourceRGRescaledCanonicalBranchIndex) :=
    sourceRGRescaledBranchDifferenceWeight g κ ρ s cΓ ζ z.2.1
      (Function.update (fun _ => B) z.2.2.1 A) z.2.2.2.1 z.2.2.2.2
  let S : Set SourceRGRescaledCanonicalBranchIndex := {z | z.1 + 1 ≤ z.2.1.pairs}
  have hS : Summable (S.indicator T) := by
    apply (summable_subtype_iff_indicator (s := S) (f := T)).mp
    exact hActive
  let J := Σ d : D, X d
  let C := Σ z : J, Fin (z.1.1 + 2)
  let e : C ≃ SourceRGRescaledCanonicalBranchIndex :=
    { toFun := fun z => ⟨z.1.1.1, z.1.1.2, z.2, z.1.2⟩
      invFun := fun z => ⟨⟨⟨z.1, z.2.1⟩, z.2.2.2⟩, z.2.2.1⟩
      left_inv := by rintro ⟨⟨⟨r, d⟩, x⟩, l⟩; rfl
      right_inv := by rintro ⟨r, d, l, x⟩; rfl }
  let Q (z : J) (l : Fin (z.1.1 + 2)) := S.indicator T (e ⟨z, l⟩)
  have hQ (z : J) (l : Fin (z.1.1 + 2)) : 0 ≤ Q z l := by
    unfold Q
    by_cases h : e ⟨z, l⟩ ∈ S
    · rw [Set.indicator_of_mem h]
      unfold T sourceRGRescaledBranchDifferenceWeight sourceAnchoredAreaWeight jetPositionWeight
        sourceRGRescaledColorRowMass sourceRGAlternatingMarkedRowMass
        jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
      positivity
    · rw [Set.indicator_of_notMem h]
  have hQs : Summable (fun z : C => Q z.1 z.2) := e.summable_iff.mpr hS
  have hsum := ((summable_sigma_of_nonneg (fun z : C => hQ z.1 z.2)).mp hQs).2
  simp only [tsum_fintype] at hsum
  refine hsum.of_nonneg_of_le (fun z => ?_) (fun z => ?_)
  · unfold sourceRGRawColorDifferenceRowMass
    split
    · unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
        sourceRGRescaledColorRowMass sourceRGAlternatingMarkedRowMass
        jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
      positivity
    · simp
  · by_cases hq : z.1.1 + 1 ≤ z.1.2.pairs
    · have he (l : Fin (z.1.1 + 2)) : Q z l = T (e ⟨z, l⟩) :=
        Set.indicator_of_mem (show e ⟨z, l⟩ ∈ S from hq) _
      simp only [he]
      have h := sourceRGRawColorDifferenceRowMass_weighted_half_le g κ ρ s cΓ
        hκ hρ hs ζ z.1.2 A B z.2.1 z.2.2
      let c := ((z.1.1 + 2).factorial : ℝ)⁻¹
      have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ c by unfold c; positivity)
      rw [Finset.mul_sum] at ht
      refine (le_of_eq ?_).trans (ht.trans_eq ?_)
      · unfold c
        ring
      · apply Finset.sum_congr rfl
        intro l _
        have he' : e ⟨z, l⟩ =
            (⟨z.1.1, z.1.2, l, z.2⟩ : SourceRGRescaledCanonicalBranchIndex) := rfl
        rw [he']
        dsimp only [c, T, sourceRGRescaledBranchDifferenceWeight]
        ring
    · have hz : sourceRGRawColorDifferenceRowMass g s cΓ z.1.2 A B z.2.1 z.2.2 = 0 :=
        if_neg hq
      simp only [hz, mul_zero]
      exact Finset.sum_nonneg (fun l _ => hQ z l)

end TiltedIsing.Impl.RG
