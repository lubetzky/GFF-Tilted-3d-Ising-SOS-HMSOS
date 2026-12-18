-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPinnedRead
import all TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHaarPin
import all TiltedIsing.Impl.RG.SelectedFiniteWindowConnectedScalar
import all TiltedIsing.Impl.RG.ReferenceUVTorusFamilyReanchor
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedHaarPin
import TiltedIsing.Impl.RG.SelectedFiniteWindowHaarLineCoordinates

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A tested scalar history with an arbitrary ordered source list restores exactly one
common Haar area. The two antiperiodic field-slot signs remain on each contracted line. -/
theorem packet9MarkedScalarHistory_restored_eq_placed
    {r q n : ℕ} {f m : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (anchor : Fin n)
    (w : Window) (g : ℝ) (j : ℕ) [Fact (0 < packet7InitialRadius w.D / 2 * w.L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+0))
    (pick : Fin q ⊕ (Fin q ⊕ Fin 0) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin n → Σ i, Fin (m i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation]
    (φ : (Fin n → ReferenceUVSquareTorus (packet7InitialRadius w.D/2*w.L)) → ℂ)
    (B : ℝ) (hφ : Measurable φ) (hBound : ∀ x, ‖φ x‖ ≤ B) :
    let s := packet7InitialRadius w.D/2
    let T := s*w.L
    let Y := ∀ i, (Fin (f i) ⊕ Fin (m i)) → ℝ × ℝ
    let b (i : Fin q) := pick (.inl i)
    let e (i : Fin q) := pick (.inr (.inl i))
    let cov (y : Y) := (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L).covariance χ ψ
      (fun i => y (b i).1 (.inl (b i).2)) (fun i => y (e i).1 (.inl (e i).2))
      (fun i => dirs (b i).1 (b i).2) (fun i => dirs (e i).1 (e i).2)
    let x (y : Y) : Pos 0 n := Sum.elim Fin.elim0 fun l => y (keep l).1 (.inr (keep l).2)
    let τ (y : Pos 0 n) := φ (fun l =>
      referenceUV_relativeTorusPositions T (.inr anchor) y (.inr l))
    let F (y : Y) := τ (x y) *
      nativePositionHistoryDensity A (cov y) H.1.val H.2.val
    (∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      (T : ℂ)^2 * ∫ᵛ y, τ y
        ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativePositionPlacedHistoryRow (selectedTorusGeometryAtRatio w.D (zAt w g j) j w.L)
            A pick H root χ ψ dirs keep (.inr anchor) U 1] := by
  classical
  intro s T Y b e cov x τ F
  have hs : 0 < s := packet7InitialRadius_half_pos w.D
  have hT : 0 < T := mul_pos hs w.pos
  let z := zAt w g j
  let p (y : Y) := ((fun i => y (b i).1 (Sum.inl (b i).2)),
    (fun i => y (e i).1 (Sum.inl (e i).2)))
  let d (i : Fin q) := dirs (b i).1 (b i).2
  let δ (i : Fin q) := dirs (e i).1 (e i).2
  obtain ⟨hCov, K, hK, hMem⟩ :=
    selectedTorusGeometryAtRatio_covariance_continuous_bounded w.D w.L z j χ ψ d δ
  have hp : Continuous p :=
    (continuous_pi fun i => (continuous_apply (Sum.inl (b i).2)).comp
      (continuous_apply (b i).1)).prodMk
      (continuous_pi fun i => (continuous_apply (Sum.inl (e i).2)).comp
        (continuous_apply (e i).1))
  have hx : Continuous x := continuous_pi fun l => by
    rcases l with l | l
    · exact Fin.elim0 l
    · exact (continuous_apply (Sum.inr (keep l).2)).comp
        (continuous_apply (keep l).1)
  have hrel : Measurable (referenceUV_relativeTorusPositions T (.inr anchor : Fin 0 ⊕ Fin n)) :=
    referenceUV_relativeTorusPositions_measurable T (Sum.inr anchor : Fin 0 ⊕ Fin n)
  have hτ : Measurable τ := by
    apply hφ.comp
    refine Measurable.of_eval fun i => ?_
    exact (measurable_pi_apply (.inr i : Fin 0 ⊕ Fin n)).comp hrel
  have hτreanchor (u : Pos 0 n) : τ (referenceUV_wrapReanchor T (.inr anchor) u) = τ u := by
    unfold τ
    rw [relativeTorusPositions_wrapReanchor]
  have hd := continuous_nativePositionHistoryDensity A H.1.val H.1.property H.2.val
  obtain ⟨B', hB'⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  have hb (y : Y) : ‖nativePositionHistoryDensity A (cov y) H.1.val H.2.val‖ ≤ B' :=
    hB' _ (hMem (p y))
  have hF : Measurable F :=
    (hτ.comp hx.measurable).mul (hd.comp (hCov.comp hp)).measurable
  have hB (y : Y) : ‖F y‖ ≤ max 0 B * max 0 B' := by
    change ‖τ (x y) * _‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul ((hBound _).trans (le_max_right _ _)) ((hb y).trans (le_max_right _ _))
      (norm_nonneg _) (le_max_left _ _)
  have hImages : ∀ y (k : ∀ i, Fin (f i) ⊕ Fin (m i) → ℤ × ℤ),
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i l)) =
        (∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l))) * F y := by
    intro y k
    let y' (i) (l) := y i l + referenceUV_imageDisplacement T (k i l)
    let a (i : Fin q) := referenceDensityTorusImageSign (k (b i).1 (.inl (b i).2))
    let a' (i : Fin q) := referenceDensityTorusImageSign (k (e i).1 (.inl (e i).2))
    have hC (i l) : cov y' i l = a i * cov y i l * a' l := by
      change torusCovarianceAtRatio w.D z j w.L χ ψ (p y').1 (p y').2 d δ i l =
        a i * torusCovarianceAtRatio w.D z j w.L χ ψ (p y).1 (p y).2 d δ i l * a' l
      have hT' : 0 < packet7InitialRadius w.D / 2 * w.L := hT
      simp only [torusCovarianceAtRatio, Matrix.of_apply, p, y', T, s, a, a']
      simp only [nativeOrdinaryOccurrenceJet_add_image _ _ _ hT',
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hProd : (∏ i, a i) * ∏ i, a' i =
        ∏ i, ∏ l : Fin (f i), referenceDensityTorusImageSign (k i (.inl l)) := by
      let v (p : Σ i, Fin (f i)) := referenceDensityTorusImageSign (k p.1 (.inl p.2))
      have h := (pick.prod_comp v).trans (Fintype.prod_sigma' fun i l => v ⟨i,l⟩)
      simpa [a,a',b,e,v,Fintype.prod_sum_type] using h
    have hx' : x y' = fun i => x y i + referenceUV_imageDisplacement T
        (Sum.elim Fin.elim0 (fun l => k (keep l).1 (.inr (keep l).2)) i) := by
      funext i
      rcases i with i | i
      · exact Fin.elim0 i
      · rfl
    have hτ' : τ (x y') = τ (x y) := by
      unfold τ
      rw [hx', show (fun i => x y i + referenceUV_imageDisplacement T
        (Sum.elim Fin.elim0 (fun l => k (keep l).1 (.inr (keep l).2)) i)) =
        (fun i => x y i + 0 + referenceUV_imageDisplacement T
          (Sum.elim Fin.elim0 (fun l => k (keep l).1 (.inr (keep l).2)) i)) by simp,
        referenceUV_relativeTorusPositions_add_images]
    change F y' = _
    unfold F
    rw [hτ', ← hProd,
      scalarHistoryDensity_mul_endpointFactors A H.1.val H.2.val _ _ a a' hC]
    ring
  have hTrans : ∀ y (t : ℝ × ℝ), F (fun i l => y i l + t) = F y := by
    intro y t
    let y' (i) (l) := y i l + t
    have hC : cov y' = cov y := by
      ext i l : 1
      change torusCovarianceAtRatio w.D z j w.L χ ψ (p y').1 (p y').2 d δ i l =
        torusCovarianceAtRatio w.D z j w.L χ ψ (p y).1 (p y).2 d δ i l
      simp only [torusCovarianceAtRatio, Matrix.of_apply, p, y',
        nativeOrdinaryOccurrenceJet_contract_units_atRatio w.D z w.pos j, add_sub_add_right_eq_sub]
    change F y' = F y
    unfold F
    have hx' : x y' = fun i => x y i + t := by
      funext i
      rcases i with i | i
      · exact Fin.elim0 i
      · rfl
    rw [hC, hx']
    congr 1
    unfold τ referenceUV_relativeTorusPositions
    simp only [add_sub_add_right_eq_sub]
  have hVertexImages (y : Y) (k : Fin (r+1) → ℤ × ℤ) :
      F (fun i l => y i l + referenceUV_imageDisplacement T (k i)) = F y := by
    rw [hImages y (fun i _ => k i)]
    rw [Finset.prod_eq_one (fun i _ => by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      obtain ⟨l, hl⟩ := hf i
      rw [hl, ← two_mul, pow_mul, referenceUV_imageSign_sq, one_pow]), one_mul]
  let μ := referenceUV_coefficientProduct U
  let Γ := selectedTorusGeometryAtRatio w.D z j w.L
  let ν := Γ.translations H.1.val.toList.length
  let : IsFiniteMeasure μ.variation := referenceUV_coefficientProduct_finite U
  let : IsFiniteMeasure ν := finiteWindowTranslations_finite w g j _
  let P := nativePositionHistoryPlacement (src := m) A pick H root
  let G (p : Y × (Fin H.1.val.toList.length → ℝ × ℝ)) := F (P p.1 p.2)
  have hG : Measurable G := hF.comp (nativePositionHistoryPlacement_measurable A pick H root)
  have hGI : Integrable G (μ.variation.prod ν) :=
    Integrable.of_bound hG.aestronglyMeasurable _ (Filter.Eventually.of_forall fun p => hB _)
  have hM : Measurable (fun y => ∫ x, G (y,x) ∂ν) :=
    hG.stronglyMeasurable.integral_prod_right'.measurable
  have hMI : μ.Integrable (fun y => ∫ x, G (y,x) ∂ν) := hGI.integral_prod_left
  let a := ComplexMeasure.rnDeriv μ μ.variation
  have hA : Measurable a := measurable_complexRnDeriv μ
  have hD : Integrable (fun p => G p * a p.1) (μ.variation.prod ν) :=
    hGI.mul_bdd (hA.comp measurable_fst).aestronglyMeasurable (ae_norm_rnDeriv_prod_le_one μ ν)
  have hPlaced := packet9MarkedPlacedScalar_integral anchor w g j A pick H root χ ψ dirs
    keep U 1 τ hτ B (fun _ => hBound _) hτreanchor
  have hPlaced' : (∫ᵛ y, τ y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativePositionPlacedHistoryRow Γ A pick H root χ ψ dirs keep (.inr anchor) U 1]) =
      ∫ p, G p * a p.1 ∂(μ.variation.prod ν) := by
    dsimp only at hPlaced
    simpa only [G, a, μ, ν, P, F, cov, x, b, e, z, Γ, one_mul, mul_assoc] using hPlaced
  have hFromLines (y : Y) := packet8_integral_markedHistory_pinned_eq_lineCoordinates
    T root A pick H F hF hVertexImages y
  have hPin := packet8_markedRestoredHistory_pair_eq_pinned hf T hT root U F hF _ hB hImages hTrans
  dsimp only at hPin hFromLines
  refine hPin.trans ?_
  have hLineInt : (∫ᵛ y, (∫ x, (T : ℂ)^2 * G (y,x) ∂ν) ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      (T : ℂ)^2 * ∫ p, G p * a p.1 ∂(μ.variation.prod ν) := by
    simp_rw [integral_const_mul]
    rw [vectorIntegral_const_mul μ _ _ hM hMI, vectorIntegral_eq_integral_rnDeriv μ _ hM hMI,
      integral_prod _ hD]
    simp only [integral_mul_const, a, Y]
  rw [hPlaced']
  refine (VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)).trans hLineInt
  rw [integral_const_mul, integral_const_mul]
  exact congrArg ((T : ℂ)^2 * ·) (hFromLines y)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
