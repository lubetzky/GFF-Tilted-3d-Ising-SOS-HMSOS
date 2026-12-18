-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceQuotient
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetDatum
import Mathlib.Tactic

/-! # Absolute marked Wick rows for the one-source difference -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical InnerProductSpace

private def sampledDifferenceCoordinates (L X : Type*) (q n : ℕ) :
    (((Fin n → L) × (Fin n → X)) × (Fin (q + q) → L × X)) ≃
      (Fin (q + q + n) → L × X) where
  toFun z := jetKernelOneStepOccurrences z.2 z.1.1 z.1.2
  invFun z := ((fun i => (z (Fin.natAdd (q + q) i)).1,
    fun i => (z (Fin.natAdd (q + q) i)).2), fun i => z (Fin.castAdd n i))
  left_inv z := by
    apply Prod.ext
    · apply Prod.ext <;> funext i <;> simp [jetKernelOneStepOccurrences]
    · funext i
      simp [jetKernelOneStepOccurrences]
  right_inv z := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;> simp [jetKernelOneStepOccurrences]

/-- The positive row envelope averaged over the same retained permutations
as the signed contraction. The normalization is the absolute value of
the ordered datum normalization. -/
@[expose] noncomputable def sourceRGAlternatingMarkedRowMass
    {L X : Type*} {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (Γ : ℝ) (α : Fin n → L) (x : Fin n → X) : ℝ :=
  ‖jetKernelOneStepDatumNormalization a‖ * ((n.factorial : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin n),
      ∑' z, jetKernelOneStepKernelMajorant a g K Γ (α ∘ π) (x ∘ π) z)

/-- A complete positive BBF mass gives every internal row and the exact
total of the averaged row mass. The outgoing weight is permutation
invariant, so the permutation average has unit cost
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingMarkedRowMass_of_complete
    {L X : Type*} {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    {Γ : ℝ} (W : (Fin n → L) → (Fin n → X) → ℝ)
    (hW : ∀ α x, 0 < W α x)
    (hperm : ∀ α x (π : Equiv.Perm (Fin n)), W (α ∘ π) (x ∘ π) = W α x)
    (hM : Summable (jetKernelOneStepCompleteMajorant a g K Γ W)) :
    (∀ α x, Summable (jetKernelOneStepKernelMajorant a g K Γ α x)) ∧
      Summable (fun u : (Fin n → L) × (Fin n → X) =>
        W u.1 u.2 * sourceRGAlternatingMarkedRowMass a g K Γ u.1 u.2) ∧
      (∑' u : (Fin n → L) × (Fin n → X),
        W u.1 u.2 * sourceRGAlternatingMarkedRowMass a g K Γ u.1 u.2) =
        ‖jetKernelOneStepDatumNormalization a‖ *
          ∑' y, jetKernelOneStepCompleteMajorant a g K Γ W y := by
  let Y := (Fin n → L) × (Fin n → X)
  let M := jetKernelOneStepCompleteMajorant a g K Γ W
  let P (u : Y) := jetKernelOneStepKernelMajorant a g K Γ u.1 u.2
  let F (u : Y) z := W u.1 u.2 * P u z
  let e := sampledDifferenceCoordinates L X q n
  have he (u : Y) z : M (e (u, z)) = F u z :=
    jetKernelOneStepCompleteMajorant_occurrences a g K Γ W u.1 u.2 z
  have hF : Summable (fun z : Y × (Fin (q + q) → L × X) => F z.1 z.2) :=
    (e.summable_iff.mpr hM).congr (fun z => he z.1 z.2)
  let Q (u : Y) := ∑' z, F u z
  have hQ : Summable Q := hF.prod
  have hQt : (∑' u, Q u) = ∑' y, M y := by
    rw [← hF.tsum_prod]
    exact (tsum_congr (fun z : Y × (Fin (q + q) → L × X) =>
      (he z.1 z.2).symm)).trans (e.tsum_eq M)
  refine ⟨fun α x => (summable_mul_left_iff (hW α x).ne').mp (hF.prod_factor (α, x)), ?_⟩
  let perm (π : Equiv.Perm (Fin n)) : Y ≃ Y :=
    { toFun := fun u => (u.1 ∘ π, u.2 ∘ π)
      invFun := fun u => (u.1 ∘ π.symm, u.2 ∘ π.symm)
      left_inv := fun u => by simp [Function.comp_def]
      right_inv := fun u => by simp [Function.comp_def] }
  have hp (π : Equiv.Perm (Fin n)) : Summable (fun u => Q (perm π u)) :=
    (perm π).summable_iff.mpr hQ
  let c := ‖jetKernelOneStepDatumNormalization a‖ * (n.factorial : ℝ)⁻¹
  have hp' (π : Equiv.Perm (Fin n)) (u : Y) :
      perm π u = (u.1 ∘ π, u.2 ∘ π) := rfl
  have hrow (u : Y) :
      W u.1 u.2 * sourceRGAlternatingMarkedRowMass a g K Γ u.1 u.2 =
        c * ∑ π : Equiv.Perm (Fin n), Q (perm π u) := by
    have h (π : Equiv.Perm (Fin n)) :
        Q (perm π u) = W u.1 u.2 * ∑' z, P (perm π u) z := by
      dsimp only [Q, F]
      rw [tsum_mul_left, show W (perm π u).1 (perm π u).2 = W u.1 u.2 from hperm u.1 u.2 π]
    simp_rw [h, ← Finset.mul_sum]
    simp only [c, sourceRGAlternatingMarkedRowMass, P, hp']
    ring
  refine ⟨((summable_sum (fun π _ => hp π)).mul_left c).congr (fun u => (hrow u).symm), ?_⟩
  simp_rw [hrow]
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => hp π)]
  simp_rw [fun π : Equiv.Perm (Fin n) => (perm π).tsum_eq Q, hQt]
  have hc : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    simp only [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, c]
  rw [mul_assoc ‖jetKernelOneStepDatumNormalization a‖,
    ← mul_assoc ((n.factorial : ℝ)⁻¹),
    inv_mul_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0), one_mul]

/-- At the rescaled pairing the positive marked row mass has the
same complete-degree BBF count as the signed contraction. It
controls the differences before the internal position sums are
taken (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledMarkedRowMass_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ) (hN : ∀ i, 0 ≤ N i)
    (hOrd : ∀ i, i ≠ root →
      let mass (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0}) :=
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
      Summable mass ∧ ∑' y, mass y ≤ N i)
    (hMark :
      let mass (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖
      Summable mass ∧ ∑' y, mass y ≤ N root) :
    let g' := sourceRGRescaledPairing g s
    let Γ := Real.sqrt (cΓ * s)
    let B (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        sourceRGAlternatingMarkedRowMass a g'.value K Γ u.1 u.2 / (n.factorial : ℝ)
    (∀ α x, Summable (jetKernelOneStepKernelMajorant a g'.value K Γ α x)) ∧
      Summable B ∧ (∑' u, B u) ≤
        (1 / ∏ i, ((a.words i).length.factorial : ℝ)) *
          ((Nat.card (JetKernelOneStepAssignedWickTrees
            (fun v => Nat.card {j : Fin q ⊕ Fin q //
              Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
            ((cΓ * s) ^ (q - r) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  intro g' Γ B
  have hΓ : 0 ≤ Γ := Real.sqrt_nonneg _
  have hscale : s ^ 2 * (c₁ / s) = c₁ * s := by field_simp [G.scale_pos.ne']
  have hrow := fun h y i => jetKernelOneStepParentRow_summable a g'.value
    (fun t l m => g'.translate t l m) κ s (c₁ / s)
    (fun l m => (G.rescaledLine_summable l m).1)
    (fun l m => (G.rescaledLine_summable l m).2) root pivot h y i
  obtain ⟨hsp, hbound⟩ := jetKernelOneStep_sourceAnchored_spatial_bound a g' K root pivot hK
    κ s Γ (c₁ * s) G.kappa_nonneg G.scale_pos hΓ
    (mul_nonneg G.line_pos.le G.scale_pos.le) N hN hOrd hMark
    (fun h y i => by rw [← hscale]; exact hrow h y i)
  have hw (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      0 < sourceAnchoredAreaWeight κ s 0 x := by
    unfold sourceAnchoredAreaWeight jetPositionWeight
    positivity [G.scale_pos]
  obtain ⟨hrows, hB, hsum⟩ := sourceRGAlternatingMarkedRowMass_of_complete a g'.value K
    (fun _ x => sourceAnchoredAreaWeight κ s 0 x) hw
    (fun _ x π => sourceAnchoredAreaWeight_permute κ s 0 x π) hsp
  refine ⟨hrows, hB.div_const _, ?_⟩
  have hfac : ‖jetKernelOneStepDatumNormalization a‖ / (n.factorial : ℝ) =
      1 / ∏ i, ((a.words i).length.factorial : ℝ) := by
    simpa only [mul_one, norm_one] using jetKernelOneStep_datum_normalization_norm a (1 : ℂ)
  dsimp only [B]
  rw [tsum_div_const, hsum, mul_comm, mul_div_assoc, ← mul_comm (_ / _), hfac]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Γ, pow_mul, Real.sq_sqrt (mul_nonneg G.gram_pos.le G.scale_pos.le)] using hbound

end TiltedIsing.Impl.RG
