-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedRetainedMass
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceHistoryWhite
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-! # The engineering exponents of the mixed contraction price -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem stagedHistory_black_sum_selected_add_residual {q r : ℕ}
    (h : ContractionHistory q r) (f : Fin q → ℕ) :
    (∑ l, f (jetKernelOneStepHistoryBlackEmbedding h l)) +
      (∑ l, f (contractionResidualBlack h l)) = ∑ l, f l := by
  classical
  let s := jetKernelOneStepHistoryBlackEmbedding h
  let v := contractionResidualBlack h
  have hCross (i : Fin r) (j : Fin (q - r)) : s i ≠ v j := by
    intro he
    have hi : s i ∈ contractionHistoryBlack h := List.get_mem _ _
    exact contractionResidualBlack_not_mem h j (he ▸ hi)
  have hInj : Function.Injective (Sum.elim s v) := by
    intro i j he
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl (s.injective he)
      | inr j => exact (hCross i j he).elim
    | inr i =>
      cases j with
      | inl j => exact (hCross j i he.symm).elim
      | inr j => exact congrArg Sum.inr (v.injective he)
  have hCard : Fintype.card (Fin r ⊕ Fin (q - r)) = Fintype.card (Fin q) := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have := contractionHistory_le h
    omega
  let E := Equiv.ofBijective (Sum.elim s v)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hInj, hCard⟩)
  simpa only [E, Equiv.ofBijective_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] using
    Equiv.sum_comp E f

/-- The selected and residual endpoints spend every original contracted
derivative order exactly once, even when physical positions coincide. -/
theorem stagedMixedContractionDerivativeOrder_eq {q r : ℕ} (h : ContractionHistory q r)
    (d e : Fin q → ℕ) :
    (∑ l, (d (jetKernelOneStepHistoryBlackEmbedding h l) + e (jetKernelOneStepHistoryWhiteEmbedding h l))) +
      ((∑ l, d (contractionResidualBlack h l)) + (∑ l, e (contractionResidualWhite h l))) =
      (∑ l, d l) + ∑ l, e l := by
  have hB := stagedHistory_black_sum_selected_add_residual h d
  have hW := stagedHistory_black_sum_selected_add_residual (sourceHistorySwap h) e
  rw [(sourceHistorySwap_embeddings h).1, (sourceHistorySwap_residual h).1] at hW
  rw [Finset.sum_add_distrib]
  omega

/-- Regroup the mixed history's individual line prices into the ordinary
translation charge, a pointwise charge on all other pairs, and the
total derivative order of the original contracted slots. -/
theorem stagedMixedHistoryLineCost_le {p q r : ℕ} (h : ContractionHistory q r) (k : Fin p ↪ Fin r)
    (B G R : ℝ) (hB : 0 ≤ B) (hG : 0 ≤ G) (hR : 0 < R) (d e : Fin q → ℕ) :
    let δ l := d (jetKernelOneStepHistoryBlackEmbedding h l) + e (jetKernelOneStepHistoryWhiteEmbedding h l)
    let δres := (∑ l, d (contractionResidualBlack h l)) + ∑ l, e (contractionResidualWhite h l)
    ((∏ l ∈ Finset.univ.filter (fun l => l ∉ Set.range k),
          ENNReal.ofReal ((G * R) * (2 * R) ^ δ l)) *
        ∏ a, ENNReal.ofReal (B * R ^ δ (k a) / R)) *
      ENNReal.ofReal ((G * R) ^ (q - r) * (2 * R) ^ δres) ≤
      ENNReal.ofReal ((B / R) ^ p * (G * R) ^ (q - p) * (2 * R) ^ ((∑ l, d l) + ∑ l, e l)) := by
  classical
  intro δ δres
  let s := (Finset.univ : Finset (Fin r)).filter (fun l => l ∉ Set.range k)
  let A := ENNReal.ofReal (B/R)
  let C := ENNReal.ofReal (G*R)
  let D := ENNReal.ofReal (2*R)
  have hOrd (a : Fin p) : ENNReal.ofReal (B * R ^ δ (k a) / R) ≤ A * D ^ δ (k a) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity : 0 ≤ B / R)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = (B / R) * R ^ δ (k a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (by linarith) _) (by positivity)
  have hImage : Finset.univ.map k = (Finset.univ : Finset (Fin r)).filter (fun l => l ∈ Set.range k) := by
    ext l
    simp [Set.mem_range]
  have hCard : s.card + p = r := by
    have h := (Finset.univ : Finset (Fin r)).card_filter_add_card_filter_not (fun l => l ∉ Set.range k)
    simpa only [not_not, ← hImage, Finset.card_map, Finset.card_univ, Fintype.card_fin] using h
  have hProd : (∏ l ∈ s, D ^ δ l) * (∏ a, D ^ δ (k a)) = ∏ l, D ^ δ l := by
    rw [← Finset.prod_map Finset.univ k (fun l => D ^ δ l), hImage]
    simpa only [not_not] using
      Finset.prod_filter_mul_prod_filter_not Finset.univ (fun l => l ∉ Set.range k) (fun l => D ^ δ l)
  have hcount : s.card + (q - r) = q - p := by
    have := contractionHistory_le h
    omega
  calc
    _ ≤ ((∏ l ∈ s, (C * D ^ δ l)) * ∏ a, A * D ^ δ (k a)) * (C ^ (q - r) * D ^ δres) := by
      simp only [A, C, D, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R),
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ G * R),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ G * R),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (G * R) ^ (q - r))]
      refine mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod' (fun a _ => ?_))) le_rfl
      simpa only [A, D, ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)] using hOrd a
    _ = A ^ p * C ^ (s.card + (q - r)) * ((∏ l ∈ s, D ^ δ l) * (∏ a, D ^ δ (k a)) * D ^ δres) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_add]
      ac_rfl
    _ = _ := by
      rw [hcount, hProd, Finset.prod_pow_eq_pow_sum, ← pow_add]
      rw [show (∑ l, δ l) + δres = (∑ l, d l) + ∑ l, e l from stagedMixedContractionDerivativeOrder_eq h d e]
      simp only [A, C, D, ← ENNReal.ofReal_pow (by positivity : 0 ≤ B / R),
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ G * R),
        ← ENNReal.ofReal_pow (by positivity : 0 ≤ 2 * R)]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (B / R) ^ p),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (B / R) ^ p * (G * R) ^ (q - p))]

open MeasureTheory TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- The normalized mixed history price spends one translation integral per
ordinary vertex and keeps the pointwise cost on all remaining pairs. -/
theorem stagedMixedRetainedHistoryRow_normalized_variation_le_atPrescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (ζ : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        let R := ((2 : ℝ)^j)⁻¹
        ‖ζ‖ ≤ 1 / 2 → 1 ≤ R * L →
        ∀ {r p : ℕ} (tt : Fin (r + 1) → StagedTerm w)
          (root : Fin (r + 1)) (o : Fin p ↪ {v : Fin (r + 1) // v ≠ root})
          (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
          (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
          (factor : ℂ),
          let o' := o.trans (Function.Embedding.subtype _)
          let d (l : Fin K.pairs) := let a := K.pick (.inl l); (tt a.1).dirs a.2
          let e (l : Fin K.pairs) := let a := K.pick (.inr (.inl l)); (tt a.1).dirs a.2
          (stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o' K h factor).variation Set.univ ≤
            (∏ t, (tt t).kernel.variation Set.univ) *
              (‖factor‖ₑ * ENNReal.ofReal ((B / R) ^ p * ((384 / Real.pi ^ 2) * R) ^ (K.pairs - p) *
                (2 * R) ^ ((∑ l, (d l).length) + ∑ l, (e l).length))) := by
  obtain ⟨B, hB, hRow⟩ := stagedMixedRetainedHistoryRow_variation_le_atPrescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i ζ j L hL N w R hz hs r p tt root o K h factor o' d e
  refine (hRow i ζ j L hL N hz hs tt root o K h factor).trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
  exact stagedMixedHistoryLineCost_le h.2.val
    (o.trans (jetKernelOneStepParentLineIndex h.1.val h.1.property root).toEmbedding)
    B (384 / Real.pi ^ 2) R hB.le (by positivity) (by dsimp [R]; positivity)
    (fun l => (d l).length) (fun l => (e l).length)

/-- The prescribed-ratio variation bound specialized to the selected finite-window ratio. -/
theorem stagedMixedRetainedHistoryRow_normalized_variation_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
        let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
        let R := ((2 : ℝ)^j)⁻¹
        ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ R * L →
        ∀ {r p : ℕ} (tt : Fin (r + 1) → StagedTerm w)
          (root : Fin (r + 1)) (o : Fin p ↪ {v : Fin (r + 1) // v ≠ root})
          (K : NativePositionRetainedSubset (fun i => (tt i).f) (fun i => (tt i).β))
          (h : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex)
          (factor : ℂ),
          let o' := o.trans (Function.Embedding.subtype _)
          let d (l : Fin K.pairs) := let a := K.pick (.inl l); (tt a.1).dirs a.2
          let e (l : Fin K.pairs) := let a := K.pick (.inr (.inl l)); (tt a.1).dirs a.2
          (stagedMixedRetainedHistoryRow w g j tt o' K h factor).variation Set.univ ≤
            (∏ t, (tt t).kernel.variation Set.univ) *
              (‖factor‖ₑ * ENNReal.ofReal ((B / R) ^ p * ((384 / Real.pi ^ 2) * R) ^ (K.pairs - p) *
                (2 * R) ^ ((∑ l, (d l).length) + ∑ l, (e l).length))) := by
  obtain ⟨B, hB, hPrescribed⟩ := stagedMixedRetainedHistoryRow_normalized_variation_le_atPrescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i g j L hL N w R hz hs r p tt root o K h factor
  exact hPrescribed i (zAt w g j) j L hL N hz hs tt root o K h factor

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
