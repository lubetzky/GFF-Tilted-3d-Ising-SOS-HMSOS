-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellMixedWord

/-! # Absolute comparison of the mixed score on each lifted word -/

public section

namespace TiltedIsing.Impl.RG

open Classical

private theorem sourcedHistoryCoeff_norm {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    ‖sourcedHistoryCoeff a h‖ = 1 := by
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  rw [sourcedHistoryCoeff, hε, renormalizedExternalVectors_monomial,
    Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same, mul_one, norm_mul,
    firstTree_unitSign_norm, firstTree_unitSign_norm, mul_one]

/-- The residual difference and the nonzero child shifts dominate the
absolute score. The shifts use the unit bound on the torus determinant. -/
theorem sourcedMixedWordScore_norm_le_of_summable_of_residual
    (Γ : AddSubgroup (ℤ × ℤ)) {L : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (G : L × (ℤ × ℤ) → L × (ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (m : Fin (r + 1) → ℕ) (MJ : Matrix (Fin q) (Fin q) ℂ)
    (v : Fin (q + q + n) → L × (ℤ × ℤ))
    (hJ : ∀ h, ‖sourcedResidualIntegral a h MJ‖ ≤ 1) :
    let C := jetKernelOneStepCovariance G (fun i => v (Fin.castAdd n i))
    let Z := (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i
    let f (ξ : Z) :=
      jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (ξ i).val)) v)
    Summable (fun ξ => ‖f ξ‖) →
    ‖sourcedMixedWordScore Γ a K G root m MJ v‖ ≤
      ∑ h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex,
        ‖sourcedTreeLines a G h v‖ *
          (‖jetKernelOneStepInputProduct a K v *
              (sourcedResidualIntegral a h MJ - sourcedResidualIntegral a h C)‖ +
            ∑' ξ : Z, if ∃ i, (ξ i).val ≠ 0 then ‖f ξ‖ else 0) := by
  intro C Z f hf
  let f' (ξ : Z) := if ∃ i, (ξ i).val ≠ 0 then f ξ else 0
  have hf' : Summable (fun ξ => ‖f' ξ‖) :=
    hf.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => by
      by_cases h : ∃ i, (ξ i).val ≠ 0 <;> simp [f', h, norm_nonneg])
  have htotal : ‖∑' ξ, f' ξ‖ ≤ ∑' ξ : Z, if ∃ i, (ξ i).val ≠ 0 then ‖f ξ‖ else 0 := by
    apply (norm_tsum_le_tsum_norm hf').trans_eq
    apply tsum_congr
    intro ξ
    by_cases h : ∃ i, (ξ i).val ≠ 0 <;> simp [f', h]
  rw [sourcedMixedWordScore_eq_split_of_summable Γ a K G root m MJ v hf.of_norm]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun h _ => ?_))
  rw [norm_mul, norm_mul, sourcedHistoryCoeff_norm, one_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (hJ h) (norm_nonneg _)).trans
    (by simpa only [mul_one] using htotal)

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Sum the weighted absolute signed lift sums over the complete quotient
words. The lifted majorant is consumed once across the disjoint fibres. -/
theorem sourcedWordFiber_weighted_sum_norm_le_of_mass
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {L : Type*} [Fintype L] {N : ℕ}
    (F : (Fin N → L × (ℤ × ℤ)) → ℂ)
    (S : (Fin N → L × (ℤ × ℤ)) → ℝ) (hS : Summable S)
    (W : (Fin N → L × Q[Γ]) → ℝ) (hW : ∀ w, 0 < W w) :
    let P (u : Fin N → L × (ℤ × ℤ)) :=
      (fun l : L × (ℤ × ℤ) => (l.1, (l.2 : Q[Γ]))) ∘ u
    (∀ u, W (P u) * ‖F u‖ ≤ S u) →
    (∑ w : Fin N → L × Q[Γ], W w * ‖∑' u : SourcedWordFiber Γ w, F u.val‖) ≤
      ∑' u, S u := by
  intro P h
  let R := Fin N → L × Q[Γ]
  let E := Equiv.sigmaFiberEquiv P
  have hm (w : R) (u : SourcedWordFiber Γ w) : W w * ‖F u.val‖ ≤ S u.val :=
    (le_of_eq (congrArg (fun w => W w * ‖F u.val‖) u.property.symm)).trans (h u.val)
  have hs (w : R) : Summable (fun u : SourcedWordFiber Γ w => S u.val) :=
    hS.comp_injective Subtype.val_injective
  have habs (w : R) : Summable (fun u : SourcedWordFiber Γ w => ‖F u.val‖) :=
    ((hs w).div_const (W w)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun u => (le_div_iff₀ (hW w)).mpr ((mul_comm _ _).trans_le (hm w u)))
  calc
    _ ≤ ∑ w : R, ∑' u : SourcedWordFiber Γ w, S u.val := by
      apply Finset.sum_le_sum
      intro w _
      refine (mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (habs w)) (hW w).le).trans ?_
      rw [← tsum_mul_left]
      exact ((habs w).mul_left (W w)).tsum_le_tsum (hm w) (hs w)
    _ = ∑' u, S u := by
      have hE := E.summable_iff.mpr hS
      calc
        _ = ∑' v, (S ∘ E) v := by rw [hE.tsum_sigma, tsum_fintype]; rfl
        _ = _ := E.tsum_eq S

end TiltedIsing.Impl.RG
