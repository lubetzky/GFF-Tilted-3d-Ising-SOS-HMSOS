-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSuccessorWords
import Mathlib.Tactic

/-! # Exact outgoing coefficient at one sampled connected order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The signed connected coefficient at one complete positive outgoing word.
Grouping by the word preserves the original ordering of its retained slots
and sums over all balanced choices of fast slots (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
@[expose] noncomputable def hmsosSampledShell_orderAbsoluteRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I : Type*} [Fintype I] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (word : I → List (JetLeg × Q[Γ])) (c : I → ℂ)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n) (r : ℕ)
    (q : HmsosSampledShellAbsoluteWord Γ d) : ℂ :=
  let labels (p : Fin (r + 1) → I) := firstTreeInputSlotLabel (word ∘ p)
  let M (p : Fin (r + 1) → I) := Fintype.card (FirstTreeInputSlot (word ∘ p))
  let role (p : Fin (r + 1) → I) (S : Finset (Fin (M p))) :=
    firstTreeChoiceRole (black ∘ labels p) S
  let A := Σ p : Fin (r + 1) → I, {S : Finset (Fin (M p)) //
    firstTreeRoleCount (role p S) .fastWhite = firstTreeRoleCount (role p S) .fastBlack}
  let f (a : A) := firstTreeRoleCount (role a.1 a.2.val) .external
  let output (a : A) (u : Fin (f a)) :=
    labels a.1 (firstTreeRoleExternalSlot (role a.1 a.2.val) a.2.property u)
  let coefficient (a : A) :=
    let h := a.2.property
    let σ := firstTreeBalancedRoleEnum (role a.1 a.2.val) h
    let q := firstTreeRoleCount (role a.1 a.2.val) .fastBlack
    let a₀ := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (word ∘ a.1)) σ
    let B (i : Fin q) := b (labels a.1 (σ (Fin.castAdd (f a) (Fin.castAdd q i))))
    let W (i : Fin q) := w (labels a.1 (σ (Fin.castAdd (f a) (Fin.natAdd q i))))
    ((r + 1).factorial : ℂ)⁻¹ * (∏ i, c (a.1 i)) *
      gaussianMarkedTreeCoefficient a₀ id id (renormalizedExternalVectors (f a))
        (C.submatrix B W) (renormalizedExternalMonomial (f a))
  ∑ a with (∃ h : f a = 2 * (q.1.val + 1), output a ∘ Fin.cast h.symm = q.2), coefficient a

set_option backward.isDefEq.respectTransparency false in
/-- Read the positive output of the actual ordered BBF polynomial in
absolute site words. The row is the finite sum of signed, balanced
retained selections, using the complete incoming words and one
connected factorial. Arity one contains the uncontracted carry and
the contracted single-input contributions in the same formula
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_orderPolynomial_eq_absoluteRows
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {I : Type*} [Fintype I] {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (word : I → List (JetLeg × Q[Γ])) (c : I → ℂ) (heven : ∀ i, Even (word i).length)
    (black : JetLeg × Q[Γ] → Bool) (b w : JetLeg × Q[Γ] → Fin n)
    (v : JetLeg × Q[Γ] → GeneratorSpace d) (r : ℕ) :
    let labels (p : Fin (r + 1) → I) := firstTreeInputSlotLabel (word ∘ p)
    let M (p : Fin (r + 1) → I) := Fintype.card (FirstTreeInputSlot (word ∘ p))
    let role (p : Fin (r + 1) → I) (S : Finset (Fin (M p))) :=
      firstTreeChoiceRole (black ∘ labels p) S
    let A := Σ p : Fin (r + 1) → I, {S : Finset (Fin (M p)) //
      firstTreeRoleCount (role p S) .fastWhite = firstTreeRoleCount (role p S) .fastBlack}
    let f (a : A) := firstTreeRoleCount (role a.1 a.2.val) .external
    let output (a : A) (u : Fin (f a)) :=
      labels a.1 (firstTreeRoleExternalSlot (role a.1 a.2.val) a.2.property u)
    let coefficient (a : A) :=
      let h := a.2.property
      let σ := firstTreeBalancedRoleEnum (role a.1 a.2.val) h
      let q := firstTreeRoleCount (role a.1 a.2.val) .fastBlack
      let a₀ := firstTreeOccurrenceRelabel (firstTreeInputWordFamily (word ∘ a.1)) σ
      let B (i : Fin q) := b (labels a.1 (σ (Fin.castAdd (f a) (Fin.castAdd q i))))
      let W (i : Fin q) := w (labels a.1 (σ (Fin.castAdd (f a) (Fin.natAdd q i))))
      ((r + 1).factorial : ℂ)⁻¹ * (∏ i, c (a.1 i)) *
        gaussianMarkedTreeCoefficient a₀ id id (renormalizedExternalVectors (f a))
          (C.submatrix B W) (renormalizedExternalMonomial (f a))
    let K (q : HmsosSampledShellAbsoluteWord Γ d) := ∑ a with
      (∃ h : f a = 2 * (q.1.val + 1), output a ∘ Fin.cast h.symm = q.2), coefficient a
    let L := finiteVolumeBBFOrderPolynomial C word c black b w v r
    L - grassmannScalarPart d L • 1 = hmsosSampledShell_absoluteWordPolynomial Γ v K := by
  classical
  intro labels M role A f output coefficient K L
  have hM (p : Fin (r + 1) → I) : Even (M p) := by
    have he (i : Fin (r + 1)) := heven (p i)
    choose half hhalf using he
    dsimp only [M, FirstTreeInputSlot]
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin, Function.comp_apply]
    refine ⟨∑ i, half i, ?_⟩
    simp only [hhalf, Finset.sum_add_distrib]
  have hf (a : A) : Even (f a) := by
    let ρ := role a.1 a.2.val
    let σ := firstTreeBalancedRoleEnum ρ a.2.property
    have hc := Fintype.card_congr σ
    simp only [Fintype.card_fin] at hc
    obtain ⟨h, hh⟩ := hM a.1
    change firstTreeRoleCount ρ .fastBlack + firstTreeRoleCount ρ .fastBlack + f a = M a.1 at hc
    exact ⟨h - firstTreeRoleCount ρ .fastBlack, by omega⟩
  have hL : L = ∑ a : A, coefficient a • ExteriorAlgebra.ιMulti ℂ (f a) (v ∘ output a) := by
    dsimp only [L, finiteVolumeBBFOrderPolynomial, finiteVolumeBBFWordPolynomial]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    let P (S : Finset (Fin (M p))) :=
      firstTreeRoleCount (role p S) .fastWhite = firstTreeRoleCount (role p S) .fastBlack
    let Q (S : Finset (Fin (M p))) :=
      if h : P S then finiteVolumeBBFChoicePolynomial C (firstTreeInputWordFamily (word ∘ p))
        (role p S) h (b ∘ labels p) (w ∘ labels p) (v ∘ labels p) else 0
    change ((r + 1).factorial : ℂ)⁻¹ • (∏ i, c (p i)) • (∑ S, Q S) = _
    have hSum : (∑ S, Q S) = ∑ a : {S // P S}, Q a.val := by
      rw [← Finset.sum_subtype (p := P) (Finset.univ.filter P) (fun _ => by simp) Q,
        Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      change Q S = if P S then Q S else 0
      by_cases h : P S
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        exact dite_eq_right h
    rw [hSum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Q, dite_eq_left a.property, finiteVolumeBBFChoicePolynomial, coefficient, f,
      output, firstTreeRoleExternalSlot, Function.comp_apply, smul_smul, mul_assoc]
    rfl
  rw [hL]
  exact hmsosSampledShell_outgoingWords_of_signedWedges Γ f hf output coefficient v

end TiltedIsing.Impl.Transfer

end
