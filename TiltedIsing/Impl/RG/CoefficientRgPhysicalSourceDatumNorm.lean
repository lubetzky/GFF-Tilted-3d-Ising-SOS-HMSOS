-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgRawKernelSpatial
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceDerivative
import TiltedIsing.Impl.RG.JetKernelOneStepAlternating
import Mathlib.Tactic

/-! # Unpinned norm of the actual signed marked datum -/

public section

namespace TiltedIsing.Impl.RG

open Classical
open scoped BigOperators InnerProductSpace

/-- The marked color term feeds exactly the masked ordinary jet inputs and
the single masked raw input to the spatial majorant (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMaskedInput_update_jetKernel
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (V : JetKernel p) (K : SourceRGRawKernel) (i : Fin r) :
    sourceRGRawMaskedInput d.family d.mask
      (Function.update (fun _ => V.value) i K) =
    jetKernelOneStepRawSlotInput d.family d.mask (fun _ => V) i
      (fun α x => if d.mask i α then K (d.family.words i).length α x else 0) := by
  funext j α x
  by_cases h : j = i
  · subst j
    simp [sourceRGRawMaskedInput, jetKernelOneStepRawSlotInput]
  · unfold sourceRGRawMaskedInput jetKernelOneStepRawSlotInput
    rw [Function.update_of_ne h]
    unfold Function.update
    rw [dite_eq_right h]
    rfl

private def unpinnedDatumCoordinates (L X : Type*) (q n : ℕ) :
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

/-- Antisymmetrizing the unpinned output costs no factor when the weight
is invariant under permuting the retained positions and labels. -/
theorem sourceRGWeightedAlternatingNorm_le
    {L X : Type*} {n : ℕ} (K : (Fin n → L) → (Fin n → X) → ℂ)
    (W : (Fin n → L) → (Fin n → X) → ℝ)
    (hW : ∀ α x, 0 ≤ W α x)
    (hperm : ∀ α x (π : Equiv.Perm (Fin n)), W (α ∘ π) (x ∘ π) = W α x)
    (hK : Summable fun u : (Fin n → L) × (Fin n → X) => W u.1 u.2 * ‖K u.1 u.2‖) :
    Summable (fun u : (Fin n → L) × (Fin n → X) =>
      W u.1 u.2 * ‖jetKernelOneStepAlternating K u.1 u.2‖) ∧
    (∑' u : (Fin n → L) × (Fin n → X),
      W u.1 u.2 * ‖jetKernelOneStepAlternating K u.1 u.2‖) ≤
      ∑' u : (Fin n → L) × (Fin n → X), W u.1 u.2 * ‖K u.1 u.2‖ := by
  let Y := (Fin n → L) × (Fin n → X)
  let mass (u : Y) := W u.1 u.2 * ‖K u.1 u.2‖
  let perm (π : Equiv.Perm (Fin n)) : Y ≃ Y :=
    { toFun := fun u => (u.1 ∘ π, u.2 ∘ π)
      invFun := fun u => (u.1 ∘ π.symm, u.2 ∘ π.symm)
      left_inv := fun u => by simp [Function.comp_def]
      right_inv := fun u => by simp [Function.comp_def] }
  let c : ℝ := (n.factorial : ℝ)⁻¹
  have hsp (π) : Summable fun u => mass (perm π u) := (perm π).summable_iff.mpr hK
  have hs : Summable fun u : Y => c * ∑ π, mass (perm π u) :=
    (summable_sum (fun π _ => hsp π)).mul_left c
  have hp (u : Y) : W u.1 u.2 * ‖jetKernelOneStepAlternating K u.1 u.2‖ ≤
      c * ∑ π, mass (perm π u) := by
    have hsign (π : Equiv.Perm (Fin n)) : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with h | h <;> simp [h]
    unfold jetKernelOneStepAlternating
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ W u.1 u.2 * (c * ∑ π : Equiv.Perm (Fin n), ‖K (u.1 ∘ π) (u.2 ∘ π)‖) := by
        apply mul_le_mul_of_nonneg_left _ (hW u.1 u.2)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [norm_mul, hsign, one_mul] using
          norm_sum_le Finset.univ (fun π : Equiv.Perm (Fin n) =>
            (Equiv.Perm.sign π : ℂ) * K (u.1 ∘ π) (u.2 ∘ π))
      _ = _ := by
        rw [mul_left_comm (W _ _) c, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro π _
        change W u.1 u.2 * ‖K (u.1 ∘ π) (u.2 ∘ π)‖ =
          W (u.1 ∘ π) (u.2 ∘ π) * ‖K (u.1 ∘ π) (u.2 ∘ π)‖
        rw [hperm]
  have hsum := hs.of_nonneg_of_le (fun u => mul_nonneg (hW u.1 u.2) (norm_nonneg _)) hp
  refine ⟨hsum, (hsum.tsum_le_tsum hp hs).trans_eq ?_⟩
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun π _ => hsp π)]
  simp_rw [fun π : Equiv.Perm (Fin n) => (perm π).tsum_eq mass]
  have hc : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    simp only [← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_fin]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc, c, ← mul_assoc]
  rw [inv_mul_cancel₀ (by positivity : (n.factorial : ℝ) ≠ 0), one_mul]

/-- Absolute convergence of the complete unpinned positive sum controls
the signed antisymmetric output with the input and output factorials.
The positions of every retained leg are summed (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingDatum_total_le_of_complete
    {L X : Type*} {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n)) (ha : ∀ j, Even (a.words j).length)
    (g : (L × X) → (L × X) → ℂ)
    (U : (j : Fin r) → (Fin (a.words j).length → L) → (Fin (a.words j).length → X) → ℂ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : L × X → H) {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ m, ‖B m‖ ≤ R)
    (W : (Fin n → L) → (Fin n → X) → ℝ)
    (hW : ∀ α x, 0 ≤ W α x)
    (hperm : ∀ α x (π : Equiv.Perm (Fin n)), W (α ∘ π) (x ∘ π) = W α x) :
    let M := jetKernelOneStepCompleteMajorant a g U R W
    let mass (u : (Fin n → L) × (Fin n → X)) :=
      W u.1 u.2 * ‖jetKernelOneStepAlternatingContraction a g U u.1 u.2‖ / (n.factorial : ℝ)
    Summable M → Summable mass ∧
      (∑' u, mass u) ≤ (1 / ∏ j, ((a.words j).length.factorial : ℝ)) * ∑' z, M z := by
  intro M mass hm
  let Y := (Fin n → L) × (Fin n → X)
  let P (u : Y) z := jetKernelOneStepKernelMajorant a g U R u.1 u.2 z
  let F (u : Y) z := W u.1 u.2 * P u z
  let E := unpinnedDatumCoordinates L X q n
  have he (u : Y) z : M (E (u, z)) = F u z :=
    jetKernelOneStepCompleteMajorant_occurrences a g U R W u.1 u.2 z
  have hs : Summable (fun z : Y × (Fin (q + q) → L × X) =>
      F z.1 z.2) := (E.summable_iff.mpr hm).congr fun z => he z.1 z.2
  let N := jetKernelOneStepNormalizedContraction a g U
  have hN (u : Y) : W u.1 u.2 * ‖N u.1 u.2‖ / (n.factorial : ℝ) ≤
      (1 / ∏ j, ((a.words j).length.factorial : ℝ)) * ∑' z, F u z := by
    by_cases hz : W u.1 u.2 = 0
    · simp [F, hz]
    have hs' : Summable (P u) := (summable_mul_left_iff hz).mp (hs.prod_factor u)
    have h := jetKernelOneStepNormalizedContraction_le_majorant_of_summable
      a ha g A B R hR hg hA hB U
      u.1 u.2 hs'
    calc
      _ ≤ W u.1 u.2 * ((∑' z, P u z) / ∏ j, ((a.words j).length.factorial : ℝ)) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h (hW _ _)
      _ = _ := by rw [show (∑' z, F u z) = W u.1 u.2 * ∑' z, P u z from tsum_mul_left]; ring
  have hmajor := hs.prod.mul_left (1 / ∏ j, ((a.words j).length.factorial : ℝ))
  have hout := hmajor.of_nonneg_of_le
    (fun u => div_nonneg (mul_nonneg (hW u.1 u.2) (norm_nonneg _)) (by positivity)) hN
  have hperm' (α : Fin n → L) (x : Fin n → X)
      (π : Equiv.Perm (Fin n)) :
      W (α ∘ π) (x ∘ π) / (n.factorial : ℝ) = W α x / (n.factorial : ℝ) :=
    congrArg (fun t : ℝ => t / (n.factorial : ℝ)) (hperm α x π)
  have hout' : Summable fun u : Y => W u.1 u.2 / (n.factorial : ℝ) * ‖N u.1 u.2‖ := by
    simp_rw [div_mul_eq_mul_div]
    exact hout
  have halt := sourceRGWeightedAlternatingNorm_le (n := n) N
    (fun α x => W α x / (n.factorial : ℝ))
    (fun α x => div_nonneg (hW α x) (by positivity)) hperm' hout'
  simp_rw [div_mul_eq_mul_div] at halt
  refine ⟨halt.1, halt.2.trans ((hout.tsum_le_tsum hN hmajor).trans_eq ?_)⟩
  rw [tsum_mul_left]
  congr 1
  calc
    _ = ∑' z : Y × (Fin (q + q) → L × X), F z.1 z.2 := hs.tsum_prod.symm
    _ = ∑' z : Y × (Fin (q + q) → L × X), M (E z) :=
      tsum_congr (fun z => (he z.1 z.2).symm)
    _ = _ := E.tsum_eq M

private theorem rawSector_at_degree {n : ℕ}
    (K : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    sourceRGRawSector K n α x = K α x := by
  unfold sourceRGRawSector
  rw [dite_eq_left rfl]

/-- Absolute convergence of the complete unpinned BBF majorant controls
the actual signed, antisymmetrized marked color term. This keeps the
input and output factorials and sums the positions of every retained
leg (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMarkedColor_total_le_of_complete
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (g : JetKernelOneStepPairingData p) (V : JetKernel p) (K : SourceRGRawKernel) (i : Fin r)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × (ℤ × ℤ) → H) {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ R) (hB : ∀ m, ‖B m‖ ≤ R)
    (W : (Fin d.external → JetLeg) → (Fin d.external → ℤ × ℤ) → ℝ)
    (hW : ∀ α x, 0 ≤ W α x)
    (hperm : ∀ α x (π : Equiv.Perm (Fin d.external)), W (α ∘ π) (x ∘ π) = W α x) :
    let inputs := Function.update (fun _ => V.value) i K
    let U := sourceRGRawMaskedInput d.family d.mask inputs
    let M := jetKernelOneStepCompleteMajorant d.family g.value U R W
    let mass (u : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :=
      W u.1 u.2 * ‖sourceRGRawColorContraction g r d inputs d.external u.1 u.2‖ /
        (d.external.factorial : ℝ)
    Summable M → Summable mass ∧
      (∑' u, mass u) ≤ (1 / ∏ j, ((d.family.words j).length.factorial : ℝ)) * ∑' z, M z := by
  intro inputs U M mass hm
  let _ : Nonempty (Fin r) := ⟨i⟩
  have hb := sourceRGAlternatingDatum_total_le_of_complete d.family
    (fun j => (d.length j).symm ▸ d.even j) g.value U A B hR hg hA hB W hW hperm hm
  have hcolor (u : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :
      sourceRGRawColorContraction g r d inputs d.external u.1 u.2 =
        jetKernelOneStepAlternatingContraction d.family g.value U u.1 u.2 :=
    rawSector_at_degree _ _ _
  dsimp only [mass]
  simp_rw [hcolor]
  exact hb

/-! ## Statement

The actual marked slot goes through the same color mask as every ordinary
slot. The complete positive sum is split into all retained labels and
positions and the internal occurrence configurations without pinning a
retained position. Permuting the retained positions and labels preserves
the output weight, so the antisymmetric projection costs no combinatorial
factor. This turns a bound for the complete positive sum into the
corresponding signed datum estimate.
-/

end TiltedIsing.Impl.RG
