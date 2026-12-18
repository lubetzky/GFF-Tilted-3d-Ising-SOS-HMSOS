-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedMixedRetainedRow
import TiltedIsing.Impl.RG.ReferenceUVTorusShellVariation

/-! # A total-variation price on the mixed outgoing history -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- The signed outgoing history is bounded by the price of its selected
lines and the residual Gram determinant. Only ordinary parent lines are
integrated, with the other direction vertices held at their own positions. -/
theorem stagedMixedRetainedHistoryRow_variation_le_atPrescribedRatio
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
          let k := o.trans (jetKernelOneStepParentLineIndex h.1.val h.1.property root).toEmbedding
          let b' := jetKernelOneStepHistoryBlackEmbedding h.2.val
          let e' := jetKernelOneStepHistoryWhiteEmbedding h.2.val
          let d (l : Fin K.pairs) := let a := K.pick (.inl l); (tt a.1).dirs a.2
          let e (l : Fin K.pairs) := let a := K.pick (.inr (.inl l)); (tt a.1).dirs a.2
          let δ l := (d (b' l)).length + (e (e' l)).length
          let δres := (∑ l, (d (contractionResidualBlack h.2.val l)).length) +
            ∑ l, (e (contractionResidualWhite h.2.val l)).length
          let cost := ((∏ l ∈ Finset.univ.filter (fun l => l ∉ Set.range k),
              ENNReal.ofReal (((384 / Real.pi ^ 2) * R) * (2 * R) ^ δ l)) *
              ∏ a, ENNReal.ofReal (B * R ^ δ (k a) / R)) *
            ENNReal.ofReal (((384 / Real.pi ^ 2) * R) ^ (K.pairs - h.1.val.toList.length) *
              (2 * R) ^ δres)
          (stagedMixedRetainedHistoryRow_atPrescribedRatio w ζ j tt o' K h factor).variation Set.univ ≤
            (∏ t, (tt t).kernel.variation Set.univ) * (‖factor‖ₑ * cost) := by
  classical
  obtain ⟨B, hB, hDensity⟩ := stagedMixedHistoryDensity_lintegral_le_atRatio P
  refine ⟨B, hB, ?_⟩
  intro i ζ j L hL N w R hz hs r p tt root o K h factor o' k b' e' d e δ δres cost
  let T := stagedTorus w
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI (a : Fin (r + 1)) : IsFiniteMeasure (tt a).kernel.variation := (tt a).finite_variation
  let μ := referenceUV_coefficientProduct (fun i => (tt i).kernel)
  let m : Measure (Fin p → ReferenceUVSquareTorus T) := Measure.pi fun _ => volume
  let ρ := stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o' K h factor
  let ρ₁ := stagedMixedRetainedHistoryDensity_atPrescribedRatio w ζ j tt o' K h 1
  let b (l : Fin K.pairs) := K.pick (.inl l)
  let a (l : Fin K.pairs) := K.pick (.inr (.inl l))
  let χ (l : Fin K.pairs) := ((tt (b l).1).β (b l).2).1
  let ψ (l : Fin K.pairs) := ((tt (a l).1).β (a l).2).1
  have hδ (l) : δ l ≤ 4 := by
    exact (Nat.add_le_add ((tt (b (b' l)).1).dirs_len _) ((tt (a (e' l)).1).dirs_len _))
  have hρ₁ (y : ∀ a, Pos (tt a).f 0) : (∫⁻ z, ‖ρ₁ (y,z)‖ₑ ∂m) ≤ cost := by
    have hv := hDensity i ζ j L hL hz hs K.occurrences h root o χ ψ
      (fun l => y (b l).1 (.inl (b l).2)) (fun l => y (a l).1 (.inl (a l).2)) d e hδ
    simpa only [ρ₁, stagedMixedRetainedHistoryDensity_atPrescribedRatio, stagedMixedHistoryPlacement,
      Function.comp_def, o', m, cost, d, e, b, a, χ, ψ, one_mul, T, stagedTorus, w] using! hv
  have hρ (y : ∀ a, Pos (tt a).f 0) : (∫⁻ z, ‖ρ (y,z)‖ₑ ∂m) ≤ ‖factor‖ₑ * cost := by
    have he : ∀ z, ρ (y,z) = factor * ρ₁ (y,z) := fun z => by
      simp only [ρ, ρ₁, stagedMixedRetainedHistoryDensity_atPrescribedRatio, one_mul]
    have hm : Measurable (fun z => ‖ρ₁ (y,z)‖ₑ) :=
      ((stagedMixedRetainedHistoryRow_spec_atPrescribedRatio w ζ j tt o' K h 1).1.comp (measurable_const.prodMk measurable_id)).enorm
    simp_rw [he, enorm_mul]
    rw [lintegral_const_mul _ hm]
    exact mul_le_mul' le_rfl (hρ₁ y)
  have hM : μ.variation Set.univ ≤ ∏ t, (tt t).kernel.variation Set.univ := by
    simpa only [Measure.pi_univ] using
      referenceUV_coefficientProduct_variation_le (fun t => (tt t).kernel) Set.univ
  calc
    _ ≤ ∫⁻ y, ∫⁻ z, ‖ρ (y,z)‖ₑ ∂m ∂μ.variation :=
      (stagedMixedRetainedHistoryRow_spec_atPrescribedRatio w ζ j tt o' K h factor).2.2.1
    _ ≤ ∫⁻ _y, ‖factor‖ₑ * cost ∂μ.variation := lintegral_mono hρ
    _ = μ.variation Set.univ * (‖factor‖ₑ * cost) := by rw [lintegral_const, mul_comm]
    _ ≤ _ := mul_le_mul' hM le_rfl

/-- The prescribed-ratio variation bound specialized to the selected finite-window ratio. -/
theorem stagedMixedRetainedHistoryRow_variation_le_atRatio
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
          let k := o.trans (jetKernelOneStepParentLineIndex h.1.val h.1.property root).toEmbedding
          let b' := jetKernelOneStepHistoryBlackEmbedding h.2.val
          let e' := jetKernelOneStepHistoryWhiteEmbedding h.2.val
          let d (l : Fin K.pairs) := let a := K.pick (.inl l); (tt a.1).dirs a.2
          let e (l : Fin K.pairs) := let a := K.pick (.inr (.inl l)); (tt a.1).dirs a.2
          let δ l := (d (b' l)).length + (e (e' l)).length
          let δres := (∑ l, (d (contractionResidualBlack h.2.val l)).length) +
            ∑ l, (e (contractionResidualWhite h.2.val l)).length
          let cost := ((∏ l ∈ Finset.univ.filter (fun l => l ∉ Set.range k),
              ENNReal.ofReal (((384 / Real.pi ^ 2) * R) * (2 * R) ^ δ l)) *
              ∏ a, ENNReal.ofReal (B * R ^ δ (k a) / R)) *
            ENNReal.ofReal (((384 / Real.pi ^ 2) * R) ^ (K.pairs - h.1.val.toList.length) *
              (2 * R) ^ δres)
          (stagedMixedRetainedHistoryRow w g j tt o' K h factor).variation Set.univ ≤
            (∏ t, (tt t).kernel.variation Set.univ) * (‖factor‖ₑ * cost) := by
  obtain ⟨B, hB, hPrescribed⟩ := stagedMixedRetainedHistoryRow_variation_le_atPrescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i g j L hL N w R hz hs r p tt root o K h factor
  exact hPrescribed i (zAt w g j) j L hL N hz hs tt root o K h factor

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
