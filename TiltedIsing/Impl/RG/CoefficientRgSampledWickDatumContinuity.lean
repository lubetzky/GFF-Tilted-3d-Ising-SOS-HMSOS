-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledWickSpatialWeight
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import all TiltedIsing.Impl.RG.CoefficientRgSampledReadoutEnvelope
import Mathlib.Tactic

/-! # Continuity of the actual normalized signed Wick datum -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped ENNReal InnerProductSpace

private theorem sampledWick_completeInputBound
    {X : Type*} (p : X → Fin 2 → ℝ × ℝ) (U : ∀ t, JetKernel (p t))
    {κ ρ s B : ℝ} (hρ : 0 < ρ) (hs : 0 < s)
    (hU : ∀ t, (U t).normAt κ ρ s ≤ ENNReal.ofReal B)
    (n : ℕ) (hn : 2 ≤ n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t (l : Fin n → JetLeg) (z : Fin n → ℤ × ℤ),
      ‖(U t).value n l z‖ * jetPositionWeight κ s z ≤ M := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  choose M hM hBound using fun l =>
    coefficientRgSampledReadout_row_bound p U hρ hs hU m l
  refine ⟨∑ l : Fin (m + 2) → JetLeg, M l, Finset.sum_nonneg (fun l _ => hM l),
    fun t l z => ?_⟩
  let shift := -z 0
  let y : RGAnchoredPositionTuple (m + 1) := ⟨fun i => z i + shift, by simp [shift]; rfl⟩
  have h := hBound l t y
  change ‖(U t).value (m + 2) l (fun i => z i + shift)‖ ≤
    M l * (jetPositionWeight κ s (fun i => z i + shift))⁻¹ at h
  rw [(U t).norm_translate, jetPositionWeight, jetPositionDiameter_translate] at h
  change ‖(U t).value (m + 2) l z‖ ≤ M l * (jetPositionWeight κ s z)⁻¹ at h
  rw [← div_eq_mul_inv] at h
  apply ((le_div_iff₀ (Real.exp_pos _)).mp h).trans
  exact Finset.single_le_sum (fun b _ => hM b) (Finset.mem_univ l)

private theorem sampledWick_completeCovarianceBounds
    {X : Type*} (p : X → Fin 2 → ℝ × ℝ) (g : ∀ t, JetKernelOneStepPairingData (p t))
    {κ s c₁ cΓ : ℝ} (S : ∀ t, JetKernelTreeShellControl (g t) κ s c₁ cΓ) :
    ∃ G R : ℝ, 0 ≤ G ∧ 0 ≤ R ∧
      (∀ t l m, ‖(g t).value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ G) ∧
      ∀ t, letI := (S t).normedGroup
        (∀ l, ‖(S t).left l‖ ≤ R) ∧ (∀ m, ‖(S t).right m‖ ≤ R) := by
  let G := ∑ l : JetLeg, ∑ m : JetLeg, max 0 (c₁ * s ^ (l.2.order + m.2.order) / s)
  let R := ∑ l : JetLeg, max 0 (Real.sqrt (cΓ * s) * s ^ l.2.order)
  refine ⟨G, R, Finset.sum_nonneg (fun l _ => Finset.sum_nonneg (fun m _ => le_max_left _ _)),
    Finset.sum_nonneg (fun l _ => le_max_left _ _), ?_, ?_⟩
  · intro t l m
    have ht := (g t).translate (-m.2) l m
    simp only [add_neg_cancel, ← sub_eq_add_neg] at ht
    rw [← ht]
    refine ((S t).line_summable l.1 m.1).le_tsum (l.2 - m.2)
      (fun i _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) |>.trans ?_
    have hRow : max 0 (c₁ * s ^ (l.1.2.order + m.1.2.order) / s) ≤
        ∑ b : JetLeg, max 0 (c₁ * s ^ (l.1.2.order + b.2.order) / s) :=
      Finset.single_le_sum (f := fun b : JetLeg => max 0 (c₁ * s ^ (l.1.2.order + b.2.order) / s))
        (fun b _ => le_max_left 0 _) (Finset.mem_univ m.1)
    have hSum : (∑ b : JetLeg, max 0 (c₁ * s ^ (l.1.2.order + b.2.order) / s)) ≤ G :=
      Finset.single_le_sum
        (f := fun a : JetLeg => ∑ b : JetLeg, max 0 (c₁ * s ^ (a.2.order + b.2.order) / s))
        (fun a _ => Finset.sum_nonneg (fun b _ => le_max_left 0 _)) (Finset.mem_univ l.1)
    exact ((S t).line_bound l.1 m.1).trans ((le_max_right 0 _).trans (hRow.trans hSum))
  · intro t
    have h (l : JetLeg) : Real.sqrt (cΓ * s) * s ^ l.2.order ≤ R :=
      (le_max_right 0 _).trans <| Finset.single_le_sum
        (f := fun a : JetLeg => max 0 (Real.sqrt (cΓ * s) * s ^ a.2.order))
        (fun a _ => le_max_left 0 _) (Finset.mem_univ l)
    exact ⟨fun l => ((S t).left_bound l).trans (h l.1), fun m => ((S t).right_bound m).trans (h m.1)⟩

/-- Each actual masked Wick datum has continuous coefficients on a chart
with common primitive shell bounds and a common incoming norm bound.
This includes its spatial sum, its factorial and its alternating
projection. The masks and occurrence labels stay fixed (the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
theorem coefficientRgSampledWick_maskedDatum_continuous
    {X : Type*} [TopologicalSpace X] {r q n : ℕ}
    (p : X → Fin 2 → ℝ × ℝ) (g : ∀ t, JetKernelOneStepPairingData (p t))
    (U : ∀ t, JetKernel (p t)) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hn : 2 ≤ n) (heven : ∀ i, Even (a.words i).length)
    (hdegree : ∀ i, 2 ≤ (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    {κ ρ s c₁ cΓ B : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hU : ∀ t, (U t).normAt κ ρ s ≤ ENNReal.ofReal B)
    (S : ∀ t, JetKernelTreeShellControl (g t) κ s c₁ cΓ)
    (hg : ∀ l m, Continuous fun t => (g t).value l m)
    (hCoeff : ∀ k l z, Continuous fun t => (U t).value k l z)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (pin : Fin n)
    (hp : x pin = 0) :
    Continuous fun t =>
      (JetKernel.oneStepMaskedContraction (g t) a hn heven mask (fun _ => U t)).value n α x := by
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp_rw [JetKernel.oneStepMaskedContraction_value]
  unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro π _
  apply Continuous.const_mul
  unfold jetKernelOneStepNormalizedContraction
  apply Continuous.const_mul
  let K (t : X) := jetKernelOneStepMaskedInput a mask (fun _ => U t)
  choose M hM hMass using fun i => sampledWick_completeInputBound p U hρ hs hU
    (a.words i).length (hdegree i)
  obtain ⟨G, R, hG, hR, hLine, hGram⟩ := sampledWick_completeCovarianceBounds p g S
  let B₁ := (∏ i, M i) * ∑ T ∈ wickSpanningTrees (V := Fin (r + 1)),
    ∑ _c ∈ compatibleContractionHistories T.toList a.blackVertex a.whiteVertex,
      G ^ T.toList.length * R ^ (2 * (q - T.toList.length))
  apply coefficientRgSampledWick_contraction_continuous_of_weightedBound (B := B₁) a heven
    (fun t => (g t).value) K (α ∘ π) (x ∘ π) (π.symm pin)
    (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hp)
    hκ hs hg
  · intro i l z
    dsimp [K, jetKernelOneStepMaskedInput]
    split_ifs
    · exact hCoeff _ _ _
    · exact continuous_const
  · intro v t
    let ξ := jetKernelOneStepOccurrences v (α ∘ π) (x ∘ π)
    letI := (S t).normedGroup
    letI := (S t).innerSpace
    have hOcc : (fun i => ξ (Fin.castAdd (n + 1) i)) = v := by
      funext i
      simp [ξ, jetKernelOneStepOccurrences]
    have hInput i l z : ‖K t i l z‖ * jetPositionWeight κ s z ≤ M i := by
      dsimp [K, jetKernelOneStepMaskedInput]
      split_ifs
      · exact hMass i t l z
      · simpa using hM i
    have hGramξ (i j : Fin q) :
        jetKernelOneStepCovariance (g t).value (fun i => ξ (Fin.castAdd (n + 1) i)) i j =
          ⟪(S t).left (v (Fin.castAdd q i)), (S t).right (v (Fin.natAdd q j))⟫_ℂ := by
      rw [hOcc]
      exact (S t).gram _ _
    have hBound := coefficientRgSampledWick_complete_norm_mul_weight_le
      a heven (g t).value (K t) ξ κ s G R M hκ.le hs.le hG hR hM hInput (hLine t)
      (fun i => (S t).left (v (Fin.castAdd q i))) (fun j => (S t).right (v (Fin.natAdd q j)))
      hGramξ (fun i => (hGram t).1 _) (fun j => (hGram t).2 _)
    dsimp only at hBound
    rw [hOcc] at hBound
    exact hBound

end TiltedIsing.Impl.RG
