-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedRootHistory
public import TiltedIsing.Impl.RG.FiniteWindowStagedRootHistoryPrice
import TiltedIsing.Impl.RG.ReferenceUVTorusShellCapacity
import all TiltedIsing.Impl.RG.SelectedMovingRatioOccurrenceMass

/-! # Absolute scalar cumulant mass on a regular shell -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1 TwoBlock
open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem lintegral_enorm_sum_le_of_uniform_price {X I : Type*}
    [MeasurableSpace X] [Fintype I] (μ : Measure X) (f : I → X → ℂ)
    (hMeas : ∀ a, Measurable (f a)) (K : ℝ≥0∞)
    (h : ∀ a, (∫⁻ x, ‖f a x‖ₑ ∂μ) ≤ K) :
    (∫⁻ x, ‖∑ a, f a x‖ₑ ∂μ) ≤ (Fintype.card I : ℝ≥0∞) * K := by
  calc
    _ ≤ ∫⁻ x, ∑ a, ‖f a x‖ₑ ∂μ := lintegral_mono fun _ => enorm_sum_le _ _
    _ = ∑ a, ∫⁻ x, ‖f a x‖ₑ ∂μ := lintegral_finsetSum _ (fun a _ => (hMeas a).enorm)
    _ ≤ ∑ _ : I, K := Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

/-- The fully contracted cumulant at fixed kernel positions has an
absolute Haar integral controlled by the assigned trees on its actual
word lengths. The ordinary translations cover precisely the image of
the given embedding, disjoint from the root. -/
theorem stagedFullCumulant_lintegral_le_of_prescribedRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (z : ℂ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      let R := stagedScale j
      ‖z‖ ≤ 1 / 2 → 1 ≤ R * L →
      ∀ {r p : ℕ} (tt : Fin (r+1) → StagedTerm w) (root : Fin (r+1))
        (o : Fin p ↪ {v : Fin (r+1) // v ≠ root}) (y : ∀ i, Pos (tt i).f 0),
      let T := stagedTorus w
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      let V :=
        nativeOrdinaryPlacedJetWord (packet7InitialRadius w.D) w.L T (stagedFieldUnit w)
          (fun k => (tt k).β) (fun k => (tt k).rdirs) (fun _ _ => none)
          (Fin.elim0 : Fin 0 → GeneratorSpace (irDim (packet7InitialRadius w.D) w.L))
      let o' := o.trans (Function.Embedding.subtype _)
      (∫⁻ x : Fin p → ReferenceUVSquareTorus T,
        ‖scalarPart (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal (stagedShellCov w j z)) (fun i =>
            V i (fun l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o' x i)))))‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => (tt i).f)) : ℝ≥0∞) *
          ENNReal.ofReal ((B / R)^p * ((384 / Real.pi ^ 2) * R)^((∑ k, (tt k).f)/2-p) *
            (2 * R)^(∑ k, ordinaryJetOrder (tt k).dirs)) := by
  classical
  obtain ⟨B, hB, hPrice⟩ := stagedFullHistory_lintegral_le_of_prescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i z j L hL N w R hz hs r p tt root o y T V o'
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
  let f (k : Fin (r+1)) := (tt k).f
  let β (k : Fin (r+1)) := (tt k).β
  let κ (k : Fin (r+1)) (_ : Fin (f k)) : Option (Fin 0) := none
  let role := referenceUV_torusPlacedRole β κ
  let Y (x : Fin p → ReferenceUVSquareTorus T) (k : Fin (r+1)) (l : Fin (f k) ⊕ Fin 0) :=
    y k l + referenceUV_squareCellLift T (stagedOrdinaryShift o' x k)
  let F (x : Fin p → ReferenceUVSquareTorus T) := scalarPart (phiEmbed
    (gaussianCovarianceJointCumulant (Matrix.diagonal (stagedShellCov w j z))
      (fun k => V k (Y x k))))
  have hExpand (x) := stagedEmptyPlacement_scalar_eq_historySum w (stagedShellCov w j z) tt (Y x)
  dsimp only at hExpand
  by_cases hb : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack
  · let q := firstTreeRoleCount role .fastBlack
    let t := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hb
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let b' (l : Fin q) := slot (Fin.castAdd t (Fin.castAdd q l))
    let e' (l : Fin q) := slot (Fin.castAdd t (Fin.natAdd q l))
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let Hist := JetKernelOneStepWickHistories A.blackVertex A.whiteVertex
    let d (l : Fin q) := (tt (b' l).1).dirs (b' l).2
    let e (l : Fin q) := (tt (e' l).1).dirs (e' l).2
    let χ (l : Fin q) := (β (b' l).1 (b' l).2).1
    let ψ (l : Fin q) := (β (e' l).1 (e' l).2).1
    let bl (x : Fin p → ReferenceUVSquareTorus T) := stagedMixedHistoryPlacement tt o' y x ∘ b'
    let wh (x : Fin p → ReferenceUVSquareTorus T) := stagedMixedHistoryPlacement tt o' y x ∘ e'
    let endpoints (x : Fin p → ReferenceUVSquareTorus T) := (bl x, wh x)
    let C := (fun v : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) =>
      torusCovarianceAtRatio w.D z j w.L χ ψ v.1 v.2 d e) ∘ endpoints
    have hF (x) : F x = ∑ H : Hist, nativePositionHistoryDensity A (C x) H.1.val H.2.val := by
      have h := hExpand x
      rw [dif_pos hb] at h
      exact h
    have ht : t = 0 := by
      let : IsEmpty {n // role n = .external} := ⟨by
        rintro ⟨n, hn⟩
        change (if (β ((jetKernelOneStepInputEnum f).symm n).1
            ((jetKernelOneStepInputEnum f).symm n).2).2
          then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = .external at hn
        split at hn <;> cases hn⟩
      exact Fintype.card_of_isEmpty
    have hsums (a : (Σ k, Fin (f k)) → ℕ) :
        (∑ l, a (b' l)) + ∑ l, a (e' l) = ∑ k, ∑ l, a ⟨k,l⟩ := by
      letI : IsEmpty (Fin t) := by rw [ht]; infer_instance
      have hEq := ((σ.trans (jetKernelOneStepInputEnum f).symm).sum_comp a)
      simpa only [Equiv.trans_apply, Fin.sum_univ_add, Finset.sum_of_isEmpty, add_zero,
        b', e', slot, Function.comp_apply] using hEq.trans (Fintype.sum_sigma _)
    have hq : q = (∑ k, f k) / 2 := by
      have h := hsums (fun _ => 1)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
      have h' : q + q = ∑ k, f k := h
      omega
    have hdeg : ((∑ l, (d l).length) + ∑ l, (e l).length) =
        ∑ k, ordinaryJetOrder (tt k).dirs := hsums (fun l => ((tt l.1).dirs l.2).length)
    have hCapacity (k : Fin (r+1)) :
        Nat.card {l : Fin q ⊕ Fin q // Sum.elim A.blackVertex A.whiteVertex l = k} = f k := by
      simpa only [κ, referenceUV_placedSlots, Option.isSome_none, Finset.filter_false,
        Bool.false_eq_true, Finset.card_empty, Nat.sub_zero, A, σ, role, f, q] using
        referenceUV_torusPlaced_capacity β κ hb k
    have hCount := jetKernelOneStep_wick_histories_card_le A.blackVertex A.whiteVertex
    rw [funext hCapacity] at hCount
    let price := ENNReal.ofReal ((B/R)^p * ((384 / Real.pi^2) * R)^(q-p) *
      (2*R)^((∑ l, (d l).length) + ∑ l, (e l).length))
    let D (H : Hist) (x : Fin p → ReferenceUVSquareTorus T) :=
      nativePositionHistoryDensity A (C x) H.1.val H.2.val
    have hMeasure (H : Hist) : Measurable (D H) := by
      change Measurable (fun x => nativePositionHistoryDensity A (C x) H.1.val H.2.val)
      as_aux_lemma =>
        have hPlace (l : Σ i, Fin (tt i).f) :
            Measurable (fun x : Fin p → ReferenceUVSquareTorus T =>
              stagedMixedHistoryPlacement tt o' y x l) :=
          (stagedMixedHistoryPlacement_measurable tt o' l).comp (measurable_const.prodMk measurable_id)
        have hBl : Measurable bl := Measurable.of_eval (fun l => hPlace (b' l))
        have hWh : Measurable wh := Measurable.of_eval (fun l => hPlace (e' l))
        have hArg : Measurable endpoints := hBl.prodMk hWh
        have hCov := measurable_torusCovarianceAtRatio w.D z j w.pos χ ψ d e
        have hMat : Measurable C := hCov.comp hArg
        exact (continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val).measurable.comp hMat
    let μ : Measure (Fin p → ReferenceUVSquareTorus T) := Measure.pi fun _ => volume
    have hRow (H : Hist) : (∫⁻ x, ‖D H x‖ₑ ∂μ) ≤ price := by
      change (∫⁻ x, ‖nativePositionHistoryDensity A (C x) H.1.val H.2.val‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤
          ENNReal.ofReal ((B/R)^p * ((384 / Real.pi^2) * R)^(q-p) *
            (2*R)^((∑ l, (d l).length) + ∑ l, (e l).length))
      have hbOwner (l) : (b' l).1 = A.blackVertex l := rfl
      have heOwner (l) : (e' l).1 = A.whiteVertex l := rfl
      exact hPrice i z j L hL N hz hs tt root o A H b' e' hbOwner heOwner y
    change (∫⁻ x, ‖F x‖ₑ ∂μ) ≤ _
    simp_rw [hF]
    refine (lintegral_enorm_sum_le_of_uniform_price μ D hMeasure price hRow).trans ?_
    rw [← Nat.card_eq_fintype_card]
    have hPriceEq : price = ENNReal.ofReal ((B/R)^p * ((384 / Real.pi^2) * R)^((∑ k, f k)/2-p) *
        (2*R)^(∑ k, ordinaryJetOrder (tt k).dirs)) := by dsimp only [price]; rw [hdeg, hq]
    rw [hPriceEq]
    exact mul_le_mul' (by exact_mod_cast hCount) le_rfl
  · have hZero (x) : F x = 0 := by
      have h := hExpand x
      rw [dif_neg hb] at h
      exact h
    change (∫⁻ x, ‖F x‖ₑ ∂_) ≤ _
    simp only [hZero, enorm_zero, lintegral_zero, zero_le]

/-- The prescribed-ratio estimate evaluated at the selected incoming ratio. -/
theorem stagedFullCumulant_lintegral_le_atRatio
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ B : ℝ, 0 < B ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
        (L : ℝ) (hL : 0 < L) (N : ℕ),
      let w : Window := ⟨packet7C3SelectedChart P i, L, hL, N⟩
      let R := stagedScale j
      ‖zAt w g j‖ ≤ 1 / 2 → 1 ≤ R * L →
      ∀ {r p : ℕ} (tt : Fin (r+1) → StagedTerm w) (root : Fin (r+1))
        (o : Fin p ↪ {v : Fin (r+1) // v ≠ root}) (y : ∀ i, Pos (tt i).f 0),
      let T := stagedTorus w
      letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) hL⟩
      let V :=
        nativeOrdinaryPlacedJetWord (packet7InitialRadius w.D) w.L T (stagedFieldUnit w)
          (fun k => (tt k).β) (fun k => (tt k).rdirs) (fun _ _ => none)
          (Fin.elim0 : Fin 0 → GeneratorSpace (irDim (packet7InitialRadius w.D) w.L))
      let o' := o.trans (Function.Embedding.subtype _)
      (∫⁻ x : Fin p → ReferenceUVSquareTorus T,
        ‖scalarPart (phiEmbed (gaussianCovarianceJointCumulant
          (Matrix.diagonal (stagedStepCov w g j)) (fun i =>
            V i (fun l => y i l + referenceUV_squareCellLift T (stagedOrdinaryShift o' x i)))))‖ₑ
        ∂Measure.pi (fun _ : Fin p => volume)) ≤
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => (tt i).f)) : ℝ≥0∞) *
          ENNReal.ofReal ((B / R)^p * ((384 / Real.pi ^ 2) * R)^((∑ k, (tt k).f)/2-p) *
            (2 * R)^(∑ k, ordinaryJetOrder (tt k).dirs)) := by
  obtain ⟨B, hB, hPrice⟩ := stagedFullCumulant_lintegral_le_of_prescribedRatio P
  refine ⟨B, hB, ?_⟩
  intro i g j L hL N w R
  exact hPrice i (zAt w g j) j L hL N

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
