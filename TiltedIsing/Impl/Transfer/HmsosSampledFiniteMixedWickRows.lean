-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellPhysicalIncoming
import Mathlib.Tactic

/-! # Signed measured Wick fibres with a marked incoming word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- Subtracting the zero-source grid row removes precisely the Wick
selections whose children are all ordinary. The covariance, balanced
selection, outgoing word and connected factorial are common to the two
rows (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_orderAbsoluteRow_sub_eq_markedSelections
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I M : Type*} [Fintype I] [Fintype M] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (word : I ⊕ M → List (JetLeg × Q[Γ]))
    (ordinary : I → ℂ) (marked : M → ℂ)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n)
    (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :
    let c := Sum.elim ordinary marked
    let c₀ := Sum.elim ordinary (0 : M → ℂ)
    let labels (p : Fin (r + 1) → I ⊕ M) := firstTreeInputSlotLabel (word ∘ p)
    let total (p : Fin (r + 1) → I ⊕ M) := Fintype.card (FirstTreeInputSlot (word ∘ p))
    let role (p : Fin (r + 1) → I ⊕ M) (S : Finset (Fin (total p))) :=
      firstTreeChoiceRole (black ∘ labels p) S
    let A := Σ p : Fin (r + 1) → I ⊕ M, {S : Finset (Fin (total p)) //
      firstTreeRoleCount (role p S) .fastWhite = firstTreeRoleCount (role p S) .fastBlack}
    let f (a : A) := firstTreeRoleCount (role a.1 a.2.val) .external
    let output (a : A) (u : Fin (f a)) :=
      labels a.1 (firstTreeRoleExternalSlot (role a.1 a.2.val) a.2.property u)
    let coeff (a : A) :=
      let σ := firstTreeBalancedRoleEnum (role a.1 a.2.val) a.2.property
      let k := firstTreeRoleCount (role a.1 a.2.val) .fastBlack
      let v := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (word ∘ a.1)) σ
      let B (i : Fin k) := b (labels a.1 (σ (Fin.castAdd (f a) (Fin.castAdd k i))))
      let W (i : Fin k) := w (labels a.1 (σ (Fin.castAdd (f a) (Fin.natAdd k i))))
      ((r + 1).factorial : ℂ)⁻¹ * (∏ i, c (a.1 i)) *
        gaussianMarkedTreeCoefficient v id id (renormalizedExternalVectors (f a))
          (C.submatrix B W) (renormalizedExternalMonomial (f a))
    hmsosSampledShell_orderAbsoluteRow Γ C word c black b w r q -
      hmsosSampledShell_orderAbsoluteRow Γ C word c₀ black b w r q =
      ∑ a : A with (∃ h : f a = 2 * (q.1.val + 1), output a ∘ Fin.cast h.symm = q.2) ∧
        (∃ i m, a.1 i = Sum.inr m), coeff a := by
  classical
  intro c c₀ labels total role A f output coeff
  let keep (a : A) := ∃ h : f a = 2 * (q.1.val + 1), output a ∘ Fin.cast h.symm = q.2
  let hasMark (a : A) := ∃ i m, a.1 i = Sum.inr m
  let factor (a : A) :=
    let σ := firstTreeBalancedRoleEnum (role a.1 a.2.val) a.2.property
    let k := firstTreeRoleCount (role a.1 a.2.val) .fastBlack
    let v := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (word ∘ a.1)) σ
    let B (i : Fin k) := b (labels a.1 (σ (Fin.castAdd (f a) (Fin.castAdd k i))))
    let W (i : Fin k) := w (labels a.1 (σ (Fin.castAdd (f a) (Fin.natAdd k i))))
    gaussianMarkedTreeCoefficient v id id (renormalizedExternalVectors (f a))
      (C.submatrix B W) (renormalizedExternalMonomial (f a))
  let a₀ (a : A) := ((r + 1).factorial : ℂ)⁻¹ * (∏ i, c₀ (a.1 i)) * factor a
  change (∑ a : A with keep a, coeff a) - (∑ a : A with keep a, a₀ a) =
    ∑ a : A with keep a ∧ hasMark a, coeff a
  rw [← Finset.sum_sub_distrib]
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases hk : keep a
  · simp only [hk, true_and, ite_true]
    by_cases h : hasMark a
    · rw [ite_eq_left h]
      obtain ⟨i, m, hi⟩ := h
      have hz : c₀ (a.1 i) = 0 := by rw [hi]; rfl
      have hprod : (∏ j, c₀ (a.1 j)) = 0 :=
        Finset.prod_eq_zero (f := fun j => c₀ (a.1 j)) (Finset.mem_univ i) hz
      simp only [a₀, hprod, mul_zero, zero_mul, sub_zero]
    · rw [ite_eq_right h]
      apply sub_eq_zero.mpr
      have hc (i : Fin (r + 1)) : c (a.1 i) = c₀ (a.1 i) := by
        cases hi : a.1 i with
        | inl x => rfl
        | inr m => exact (h ⟨i, m, hi⟩).elim
      simp only [coeff, a₀, factor, hc]
  · simp only [hk, false_and, ite_false]

/-- In the ordinary child of the measured signed row, its displayed
quotient-volume factor cancels against the origin normalization.
The remaining factorial and unit leg gauges are those of the same
Wick datum (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridOrdinaryEndpoint_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ a x, ‖τ a x‖ = 1)
    {d : ℕ} (κ ρ s : ℝ) (U : FiniteVolumeJetChart Γ)
    (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    ‖finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s U)
      (fun k => (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) i‖ =
      ‖finiteVolumeJetChartDecode Γ κ ρ s U i.1.val (fun j => (i.2.1 j, i.2.2.1 j))
        i.2.2.2.1‖ / ((i.1.val + 2).factorial : ℝ) := by
  have hV : (Fintype.card Q[Γ] : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hf : ((i.1.val + 2).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero (i.1.val + 2)
  have hw : ((Fintype.card Q[Γ] : ℂ) / ((i.1.val + 2).factorial : ℂ)) /
      (Fintype.card Q[Γ] : ℂ) = ((i.1.val + 2).factorial : ℂ)⁻¹ := by
    field_simp
  unfold finiteVolumeBBFSiteWordCoefficient
  rw [hw, norm_mul, norm_inv, Complex.norm_natCast, norm_mul, norm_prod]
  simp only [finiteVolumeBBFLegGauge_norm Γ τ hτ, Finset.prod_const_one, div_eq_mul_inv,
    mul_comm, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- Zero input coefficients may be dropped from the measured connected
row before changing the index. The selected fast slots and signed
covariance factors are kept on the original ordered complete words. -/
theorem hmsosSampledShell_orderAbsoluteRow_reindex_support
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I I' : Type*} [Fintype I] [Fintype I'] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (word : I → List (JetLeg × Q[Γ])) (c : I → ℂ)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n)
    (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d)
    (e : I' ↪ I) (hzero : ∀ i ∉ Set.range e, c i = 0) :
    hmsosSampledShell_orderAbsoluteRow Γ C word c black b w r q =
      hmsosSampledShell_orderAbsoluteRow Γ C (word ∘ e) (c ∘ e) black b w r q := by
  classical
  unfold hmsosSampledShell_orderAbsoluteRow
  simp only [Finset.sum_filter, Fintype.sum_sigma]
  let pEmb : (Fin (r + 1) → I') ↪ (Fin (r + 1) → I) :=
    ⟨fun p => e ∘ p, fun p u h => funext fun i => e.injective (congrFun h i)⟩
  let vals := Finset.univ.map pEmb
  refine (Eq.symm (Finset.sum_subset (Finset.subset_univ vals) ?_)).trans ?_
  · intro p _ hp
    have hbad : ∃ i, p i ∉ Set.range e := by
      by_contra! h
      choose a ha using h
      exact hp (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, funext ha⟩)
    obtain ⟨i, hi⟩ := hbad
    have hprod : (∏ j, c (p j)) = 0 :=
      Finset.prod_eq_zero (f := fun j => c (p j)) (Finset.mem_univ i) (hzero (p i) hi)
    apply Finset.sum_eq_zero
    intro S _
    split_ifs <;> simp only [hprod, mul_zero, zero_mul]
  · rw [Finset.sum_map]
    rfl

end TiltedIsing.Impl.Transfer

end
