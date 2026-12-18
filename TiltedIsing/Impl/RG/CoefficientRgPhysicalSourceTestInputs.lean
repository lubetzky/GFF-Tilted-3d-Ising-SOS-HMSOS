-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceCenteringDischarge
import Mathlib.Tactic

/-! # Weighted endpoint masses for the absolute Wick test -/

public section

namespace TiltedIsing.Impl.RG

/-- Removing the scale powers of the jet labels preserves summability
at a fixed degree and positive scale. Each occurrence carries a jet of
order at most two (§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGJetMass_summable_of_weighted
    {ι : Type*} {n : ℕ} {s : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1)
    (α : ι → Fin n → JetLeg) {F : ι → ℝ} (hF : ∀ y, 0 ≤ F y)
    (h : Summable fun y => s ^ jetWordOrder (α y) * F y) : Summable F := by
  let c := s ^ (n * 2)
  have hc : 0 < c := pow_pos hs _
  apply (h.mul_left c⁻¹).of_nonneg_of_le hF
  intro y
  have hj : jetWordOrder (α y) ≤ n * 2 := by
    unfold jetWordOrder
    calc
      _ ≤ ∑ _ : Fin n, 2 := Finset.sum_le_sum fun j _ => (α y j).2.property
      _ = n * 2 := by simp
  have hcy : c ≤ s ^ jetWordOrder (α y) := pow_le_pow_of_le_one hs.le hs₁ hj
  change F y ≤ c⁻¹ * (s ^ jetWordOrder (α y) * F y)
  rw [le_inv_mul_iff₀ hc]
  exact mul_le_mul_of_nonneg_right hcy (hF y)

/-- The same weighted ordinary and marked masses used for the centered
tree estimate give absolute convergence of the unweighted tests.
Removing the derivative-scale factors is only a fixed-degree step
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgCenteredColorInputs.unweightedMasses_of_scale
    {r : ℕ} {d : JetKernelOneStepColorDatum (r + 1)} {root : Fin (r + 1)}
    {pivot : (j : Fin (r + 1)) → Fin (d.family.words j).length}
    {κ s b : ℝ} (hs : 0 < s) (hs₁ : s ≤ 1) (hb : 0 ≤ b)
    {K : Fin (r + 1) → SourceRGRawKernel} {N : Fin (r + 1) → ℝ}
    (h : CoefficientRgCenteredColorInputs d root pivot κ s b K N) :
    let a := d.family
    let L := sourceRGRawMaskedInput a d.mask K
    (∀ v, v ≠ root → ∀ α x t, ‖L v α (fun j => x j + t)‖ = ‖L v α x‖) ∧
    (∀ v, v ≠ root →
      Summable fun y : {y : Fin (a.words v).length → JetLeg × (ℤ × ℤ) //
        (y (pivot v)).2 = 0} =>
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖L v (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ∧
    (Summable fun y : Fin (a.words root).length → JetLeg × (ℤ × ℤ) =>
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        ‖L root (fun j => (y j).1) (fun j => (y j).2)‖) := by
  classical
  intro a L
  refine ⟨?_, ?_, ?_⟩
  · intro v hv α x t
    by_cases hm : d.mask v α
    · simpa only [L, sourceRGRawMaskedInput, ite_eq_left hm] using
        h.ordinaryTranslation v hv α x t
    · simp only [L, sourceRGRawMaskedInput, ite_eq_right hm]
  · intro v hv
    apply sourceRGJetMass_summable_of_weighted hs hs₁ (fun y j => (y.val j).1)
      (fun _ => by unfold jetPositionWeight; positivity)
    refine (h.ordinaryMass v hv).1.congr fun y => ?_
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
    ring
  · let κ' := κ + b * Real.sqrt (Real.sqrt 2)
    let F (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ' s 0 (fun j => (y j).2) *
        ‖L root (fun j => (y j).1) (fun j => (y j).2)‖
    have hF : Summable F := by
      apply sourceRGJetMass_summable_of_weighted hs hs₁ (fun y j => (y j).1)
        (fun _ => by unfold F sourceAnchoredAreaWeight jetPositionWeight; positivity)
      refine h.markedMass.1.congr fun y => ?_
      unfold F sourceAnchoredAreaWeight
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
      ring
    apply hF.of_nonneg_of_le (fun _ => by unfold sourceAnchoredAreaWeight jetPositionWeight; positivity)
    intro y
    unfold F sourceAnchoredAreaWeight jetPositionWeight
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg hb (Real.sqrt_nonneg _))

end TiltedIsing.Impl.RG
