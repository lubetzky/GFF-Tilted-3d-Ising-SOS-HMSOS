-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SplitEnvelopeSum
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelope
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeChildren
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceEnvelopeFactors
import Mathlib.Tactic

/-! # Factorials, shell units and local support in the two-source split -/

@[expose] public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The engineering factor for a fixed ordered sourced coefficient, before
the spatial weight. The degree factorial uses the original field word. -/
noncomputable def item5SourceFieldWeight (b s : ℝ) (n m J : ℕ) : ℝ :=
  b ^ n / n.factorial * s ^ (-engineeringDimension n m) * s ^ J

/-- On a one-line split with one source per child, the outgoing engineering
factor pays for the integrated line. The ordered datum cancels the outgoing
degree factorial and supplies both incoming factorials. -/
theorem item5_splitFieldWeight_le {n : ℕ}
    (a : GaussianOccurrenceFamily (Fin 2) (1 + 1 + n)) (hn : 2 ≤ n)
    {b s : ℝ} (hb : 0 < b) (hs : 0 < s) {J Jc J₀ J₁ : ℕ} (hJ : J + Jc = J₀ + J₁) :
    item5SourceFieldWeight b (s / 2) n 2 J *
        ‖(2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ * s ^ Jc ≤
      (1 / (4 * b ^ 2)) * (s / 2) *
        (item5SourceFieldWeight b s (a.words 0).length 1 J₀ *
          item5SourceFieldWeight b s (a.words 1).length 1 J₁) := by
  let d₀ := (a.words 0).length
  let d₁ := (a.words 1).length
  have hd : d₀ + d₁ = 1 + 1 + n := by
    simpa [d₀, d₁, Fin.sum_univ_two] using
      (jetKernelOneStep_sum_occurrences a (fun _ => (1 : ℕ)))
  have hbpow : b ^ n * b ^ 2 = b ^ d₀ * b ^ d₁ := by
    rw [← pow_add, ← pow_add, hd, show n + 2 = 1 + 1 + n by omega]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : -engineeringDimension n 2 = -engineeringDimension d₀ 1 +
      -engineeringDimension d₁ 1 + 1 := by
    have hd' : (d₀ : ℝ) + d₁ = 1 + 1 + n := by exact_mod_cast hd
    unfold engineeringDimension
    linarith
  have hsE : (s / 2) ^ (-engineeringDimension n 2) ≤
      (s / 2) * (s ^ (-engineeringDimension d₀ 1) * s ^ (-engineeringDimension d₁ 1)) := by
    have ht : 0 < s / 2 := by positivity
    rw [hE, Real.rpow_add ht, Real.rpow_one, ← Real.rpow_add hs, mul_comm]
    apply mul_le_mul_of_nonneg_left _ ht.le
    apply Real.rpow_le_rpow (by positivity) (by linarith)
    have hd' : (d₀ : ℝ) + d₁ = 1 + 1 + n := by exact_mod_cast hd
    unfold engineeringDimension
    linarith
  have hsJ : (s / 2) ^ J * s ^ Jc ≤ s ^ J₀ * s ^ J₁ := by
    rw [← pow_add, ← hJ, pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (pow_nonneg hs.le _)
  have hC : ‖(2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * jetKernelOneStepDatumNormalization a‖ =
      ((n.factorial : ℝ) / ((d₀.factorial : ℝ) * d₁.factorial)) / 4 := by
    simp only [jetKernelOneStepDatumNormalization, norm_mul, norm_inv, Complex.norm_ofNat,
      norm_div, Complex.norm_natCast, Fin.prod_univ_two, d₀, d₁]
    ring
  change (b ^ n / n.factorial * (s / 2) ^ (-engineeringDimension n 2) * (s / 2) ^ J) * _ * s ^ Jc ≤
    (1 / (4 * b ^ 2)) * (s / 2) *
      ((b ^ d₀ / d₀.factorial * s ^ (-engineeringDimension d₀ 1) * s ^ J₀) *
        (b ^ d₁ / d₁.factorial * s ^ (-engineeringDimension d₁ 1) * s ^ J₁))
  rw [hC]
  calc
    _ = (b ^ n / n.factorial * (s / 2) ^ (-engineeringDimension n 2) *
        ((s / 2) ^ J * s ^ Jc)) * (((n.factorial : ℝ) / (d₀.factorial * d₁.factorial)) / 4) := by
      ring
    _ ≤ (b ^ n / n.factorial *
          ((s / 2) * (s ^ (-engineeringDimension d₀ 1) * s ^ (-engineeringDimension d₁ 1))) *
          (s ^ J₀ * s ^ J₁)) * (((n.factorial : ℝ) / (d₀.factorial * d₁.factorial)) / 4) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hsE (by positivity)) hsJ (by positivity)
          (by positivity)) (by positivity)
    _ = _ := by
      have h₀ : (d₀.factorial : ℝ) ≠ 0 := by positivity
      have h₁ : (d₁.factorial : ℝ) ≠ 0 := by positivity
      have hN : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp [hb.ne', h₀, h₁, hN]
      linear_combination hbpow

/-- The selected local request on a singleton word is the original
on-site coefficient when its color mask passes. -/
theorem Item5CenteredState.enorm_childPart_singleton_le {D : KernelChart} {j r q n : ℕ}
    (H : Hist j) (Γ : CoefficientRgEdge → Fin 2 → Fin 2 → ℂ) (e : CoefficientRgEdge)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (i : Fin (r + 1)) (z : Fin (q + q + n) → JetLeg × Pt) :
    ‖(localState D).childPart H Γ [e] .regular a mask i z (.inr ())‖ₑ ≤
      ‖sourceLocal e (Γ e) (a.words i).length
        (fun k => (z ((a.words i).get k)).1) (fun k => (z ((a.words i).get k)).2)‖ₑ := by
  classical
  rw [childPart_local_regular _ _ _ (List.cons_ne_nil _ _), prepared_singleton_localState]
  split_ifs <;> simp

/-- At arbitrary color order the singleton is bounded by one flavor entry,
and it vanishes when any field position leaves the source anchor. -/
theorem item5_enorm_sourceLocal_le_of_activity (e : CoefficientRgEdge)
    (Γ : Fin 2 → Fin 2 → ℂ) {C : ℝ} (hΓ : ∀ v w, ‖Γ v w‖ ≤ C)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖sourceLocal e Γ n l x‖ₑ ≤
      if n = 2 ∧ x = (fun _ => anchor e) ∧ jetWordOrder l = 0 then ENNReal.ofReal C else 0 := by
  classical
  by_cases hn : n = 2
  · subst n
    by_cases hs : (fun i => (l i).2) = (fun _ => JetMultiIndex.zero) ∧ x = (fun _ => anchor e)
    · have horder : jetWordOrder l = 0 := by
        simp [jetWordOrder, congrFun hs.1, JetMultiIndex.order, JetMultiIndex.zero]
      rw [ite_eq_left ⟨rfl, hs.2, horder⟩, hs.2, sourceLocal_onSite e Γ l (congrFun hs.1)]
      split_ifs <;>
        first | exact (by simpa only [← ofReal_norm, norm_neg] using
          ENNReal.ofReal_le_ofReal (hΓ _ _)) | simpa only [enorm_zero] using (zero_le : 0 ≤ ENNReal.ofReal C)
    · rw [item5_sourceLocal_eq_zero_of_unsupported e Γ l x hs, enorm_zero]
      exact zero_le
  · simp [sourceLocal, liftBilinear, sourceRGRawSector, hn]

end TiltedIsing.Impl.RG.Packet3
