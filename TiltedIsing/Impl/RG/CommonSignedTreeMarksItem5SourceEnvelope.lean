-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5MixedBudgets
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Bilinear

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource
import Mathlib.Tactic

/-! # Constant source schedules for absolute chronological bounds -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Two complex coefficients of equal prescribed modulus with a prescribed
distance. This permits saturation of a chronological source change while
keeping the two individual source budgets. -/
theorem item5_exists_sourceCoefficients (R d : ℝ)
    (hR : 0 ≤ R) (hd : 0 ≤ d) (hcap : d ≤ 2 * R) :
    ∃ u v : ℂ, ‖u‖ = R ∧ ‖v‖ = R ∧ ‖v - u‖ = d := by
  let x := Real.sqrt (R ^ 2 - (d / 2) ^ 2)
  have hprod := mul_nonneg (show 0 ≤ R - d / 2 by linarith)
    (show 0 ≤ R + d / 2 by positivity)
  have hx : x ^ 2 = R ^ 2 - (d / 2) ^ 2 := Real.sq_sqrt (by nlinarith)
  let u : ℂ := ⟨x, -(d / 2)⟩
  let v : ℂ := ⟨x, d / 2⟩
  have hu : Complex.normSq u = R ^ 2 := by
    simp only [u, Complex.normSq_mk]
    nlinarith
  have hv : Complex.normSq v = R ^ 2 := by
    simp only [v, Complex.normSq_mk]
    nlinarith
  have huv : Complex.normSq (v - u) = d ^ 2 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, u, v]
    ring
  exact ⟨u, v, by rw [Complex.norm_def, hu, Real.sqrt_sq hR],
    by rw [Complex.norm_def, hv, Real.sqrt_sq hR],
    by rw [Complex.norm_def, huv, Real.sqrt_sq hd]⟩

open scoped BigOperators in
private theorem sourceLocal_onSite (e : CoefficientRgEdge) (u : Fin 2 → Fin 2 → ℂ)
    (l : Fin 2 → JetLeg) (hj : ∀ i, (l i).2 = JetMultiIndex.zero) :
    sourceLocal e u 2 l (fun _ => anchor e) =
      if (l 0).1.val % 2 = 0 ∧ (l 1).1.val % 2 = 1 then
        u (infraredLabelFlavor (l 0).1) (infraredLabelFlavor (l 1).1)
      else if (l 1).1.val % 2 = 0 ∧ (l 0).1.val % 2 = 1 then
        -u (infraredLabelFlavor (l 1).1) (infraredLabelFlavor (l 0).1)
      else 0 := by
  classical
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
    decide
  have hnot : (1 : Equiv.Perm (Fin 2)) ∉ ({Equiv.swap (0 : Fin 2) 1} : Finset _) := by decide
  have hz (π : Equiv.Perm (Fin 2)) :
      (fun _ : Fin 2 => anchor e - anchor e) ∘ π = 0 := by
    funext i
    exact sub_self _
  simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true, sourceBilinearAlternating,
    jetKernelOneStepAlternating, hz, hperm, Finset.sum_insert hnot,
    Finset.sum_singleton, Function.comp_apply, Equiv.Perm.one_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right, hj, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul,
    Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), Units.val_neg, Int.cast_neg, neg_one_mul]
  simp only [and_true]
  by_cases h₀ : (l 0).1.val % 2 = 0 ∧ (l 1).1.val % 2 = 1
  · simp [h₀]
  · by_cases h₁ : (l 1).1.val % 2 = 0 ∧ (l 0).1.val % 2 = 1 <;>
      simp [h₀, h₁]

/-- A local source coefficient is zero or one flavor entry with its exterior
sign. Pointwise control of the flavor entries therefore transports with
constant one. -/
theorem item5_sourceLocal_norm_mono (e : CoefficientRgEdge)
    (u v : Fin 2 → Fin 2 → ℂ) (h : ∀ a b, ‖u a b‖ ≤ ‖v a b‖)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    ‖sourceLocal e u n l x‖ ≤ ‖sourceLocal e v n l x‖ := by
  classical
  by_cases hn : n = 2
  · subst n
    by_cases hs : (fun i => (l i).2) = (fun _ => JetMultiIndex.zero) ∧ x = (fun _ => anchor e)
    · rw [hs.2, sourceLocal_onSite e u l (congrFun hs.1),
        sourceLocal_onSite e v l (congrFun hs.1)]
      by_cases h₀ : (l 0).1.val % 2 = 0 ∧ (l 1).1.val % 2 = 1
      · simpa [h₀] using h (infraredLabelFlavor (l 0).1) (infraredLabelFlavor (l 1).1)
      · by_cases h₁ : (l 1).1.val % 2 = 0 ∧ (l 0).1.val % 2 = 1
        · simpa [h₀, h₁] using
            h (infraredLabelFlavor (l 1).1) (infraredLabelFlavor (l 0).1)
        · simp [h₀, h₁]
    · rw [item5_sourceLocal_eq_zero_of_unsupported e u l x hs,
        item5_sourceLocal_eq_zero_of_unsupported e v l x hs]
  · simp [sourceLocal, liftBilinear, sourceRGRawSector, hn]

/-- A chronological subtraction acts before the absolute value at
the original local source slot. -/
theorem item5_sourceLocal_sub (e : CoefficientRgEdge) (u v : Fin 2 → Fin 2 → ℂ)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceLocal e (fun a b => v a b - u a b) n l x =
      sourceLocal e v n l x - sourceLocal e u n l x := by
  classical
  by_cases hn : n = 2
  · subst n
    by_cases hs : (fun i => (l i).2) = (fun _ => JetMultiIndex.zero) ∧ x = (fun _ => anchor e)
    · rw [hs.2]
      simp only [sourceLocal_onSite e _ l (congrFun hs.1)]
      split_ifs <;> ring
    · rw [item5_sourceLocal_eq_zero_of_unsupported e _ l x hs,
        item5_sourceLocal_eq_zero_of_unsupported e v l x hs,
        item5_sourceLocal_eq_zero_of_unsupported e u l x hs, sub_self]
  · simp [sourceLocal, liftBilinear, sourceRGRawSector, hn]

/-- Both members of the comparison pair have constant schedules. Their
differences have the greatest possible modulus permitted by the primitive
side and change budgets. All other primitive data retain their original
values, including the ordinary endpoint tag budget. -/
theorem Item5PrescribedExpansion.exists_constantSourceEnvelope {D : KernelChart}
    (X Y : Item5PrescribedExpansion D) {κ b ρ Cend Cz Cs c₁ cΓ M δ η aIn : ℝ}
    {a : ℕ → ℝ} {J : ℕ} (hCs : 0 ≤ Cs)
    (hX : X.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hY : Y.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J)
    (hXY : X.DifferenceBudget Y κ b ρ c₁ cΓ M η aIn a J) :
    ∃ u v : ℕ → ℂ,
      let U : Item5PrescribedExpansion D := { X with source := fun j _ _ _ => u j }
      let V : Item5PrescribedExpansion D := { Y with source := fun j _ _ _ => v j }
      U.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J ∧
      V.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η J ∧
      U.DifferenceBudget V κ b ρ c₁ cΓ M η aIn a J ∧
      ∀ j ≤ J, ∀ e p q,
        ‖X.source j e p q‖ ≤ ‖u j‖ ∧ ‖Y.source j e p q‖ ≤ ‖v j‖ ∧
        ‖Y.source j e p q - X.source j e p q‖ ≤ ‖v j - u j‖ := by
  classical
  let g (j : ℕ) := (2 : ℝ) ^ (η * (j : ℝ))
  let R (j : ℕ) := Cs * g j
  let d (j : ℕ) := min (max 0 (a j) * g j) (2 * R j)
  have hR (j : ℕ) : 0 ≤ R j := mul_nonneg hCs (Real.rpow_nonneg (by norm_num) _)
  have hd (j : ℕ) : 0 ≤ d j := le_min
    (mul_nonneg (le_max_left ..) (Real.rpow_nonneg (by norm_num) _)) (by positivity)
  choose u v huv using fun j => item5_exists_sourceCoefficients (R j) (d j)
    (hR j) (hd j) (min_le_right ..)
  refine ⟨u, v, ?_⟩
  dsimp only
  obtain ⟨hx₀, hxEnd, hxLaw, hxSym, hxTrans, hxMass, hx⟩ := hX
  obtain ⟨hy₀, hyEnd, hyLaw, hySym, hyTrans, hyMass, hy⟩ := hY
  obtain ⟨hin, ho, hpos, hdiff⟩ := hXY
  refine ⟨⟨hx₀, hxEnd, hxLaw, hxSym, hxTrans, hxMass, ?_⟩,
    ⟨hy₀, hyEnd, hyLaw, hySym, hyTrans, hyMass, ?_⟩, ⟨hin, ho, hpos, ?_⟩, ?_⟩
  · intro j hj
    obtain ⟨hh, hz, hout, _, hp⟩ := hx j hj
    exact ⟨hh, hz, hout, fun _ _ _ => (huv j).1.le, hp⟩
  · intro j hj
    obtain ⟨hh, hz, hout, _, hp⟩ := hy j hj
    exact ⟨hh, hz, hout, fun _ _ _ => (huv j).2.1.le, hp⟩
  · intro j hj
    obtain ⟨ha, hh, _, hp⟩ := hdiff j hj
    refine ⟨ha, hh, fun _ _ _ => ?_, hp⟩
    rw [norm_sub_rev, (huv j).2.2]
    exact (min_le_left ..).trans_eq (congrArg (· * g j) (max_eq_right ha))
  · intro j hj e p q
    have hleft := (hx j hj).2.2.2.1 e p q
    have hright := (hy j hj).2.2.2.1 e p q
    obtain ⟨ha, _, hab, _⟩ := hdiff j hj
    rw [(huv j).1, (huv j).2.1, (huv j).2.2]
    refine ⟨hleft, hright, le_min ?_ ?_⟩
    · rw [max_eq_right ha, norm_sub_rev]
      exact hab e p q
    · exact (norm_sub_le _ _).trans (by linarith)

end TiltedIsing.Impl.RG.Packet3
