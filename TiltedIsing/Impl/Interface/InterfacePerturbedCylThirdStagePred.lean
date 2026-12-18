-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedCylLowerSum

/-! # The third stage summed over a predicate-restricted family of lower histories

The version of `cylHistorySum_le_lowerSum` that retains a predicate `Ψ` on the lower history (the
sector conventions of the auxiliary histories), with the window conditions read on face orbits of
the cylinder (the proof of Lemma 3.31 [`lem:interface-perturbed-auxiliary-sorting`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section
open scoped Classical

variable {Λ : Type} [AddCommGroup Λ] {P : Λ →+ Cube} {φ : Cube → Bool}
  {hφ : IsMonotoneSurface φ}

theorem CylCompleteHistory.lowerFootprintsIn_of_old (X : CylCompleteHistory P φ hφ)
    {W : Set (CylOrientedFace P)} (hX : X.OldFootprintsIn W) :
    CylLowerFootprintsIn X.lower W := by
  intro C
  refine (Set.image_mono ?_).trans (hX ((cylInterfaceBaseOverlapGraph X.lower
    X.verticalDefects).connectedComponentMk (Sum.inl C)))
  intro r hr
  refine Set.mem_iUnion₂.mpr ⟨Sum.inl C, ?_, hr⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

theorem CylLowerFootprintsIn.quotient (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P)
    {h : CylTwoStepHistory P φ hφ} {W : Set (CylOrientedFace P)}
    (hW : CylLowerFootprintsIn h W) (C : (cylHistoryOverlapGraph h).ConnectedComponent) :
    quotientOrientedFace (cylQuotient P hinj hfin) '' cylHistoryFootprint h C ⊆
      cylFaceEquiv hinj hfin '' W := by
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨cylOrientedFace P r, hW C ⟨r, hr, rfl⟩, cylFaceEquiv_cylOrientedFace hinj hfin r⟩

/-- Complete histories with old footprints in `W` and a lower history satisfying `Ψ` embed into
pairs (lower history in `W` satisfying `Ψ`, allowed third-stage family), preserving the weight. -/
theorem cylHistorySum_le_pred (hinj : CylNoVerticalPeriod P) (hfin : CylFiniteIndex P) (t : ℝ)
    (W : Set (CylOrientedFace P)) (Ψ : CylTwoStepHistory P φ hφ → Prop) :
    (∑' X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W ∧ Ψ X.lower},
        ENNReal.ofReal (Real.exp (-t * X.1.excess))) ≤
      ∑' h : {h : CylTwoStepHistory P φ hφ // Ψ h ∧ CylLowerFootprintsIn h W},
        ENNReal.ofReal (Real.exp (-t * h.1.excess)) *
          ∑' F : {F : Finset (CylAxisDefect P 2 h.1.finalSurface) //
              CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ
                (cylFaceEquiv hinj hfin '' W) F},
            ∏ d ∈ F.1, cylVerticalWeight t h.1.finalSurface d := by
  have hwin : ∀ (S : Set OrientedReferenceFace), cylOrientedFace P '' S ⊆ W →
      quotientOrientedFace (cylQuotient P hinj hfin) '' S ⊆ cylFaceEquiv hinj hfin '' W := by
    rintro S hS _ ⟨r, hr, rfl⟩
    exact ⟨cylOrientedFace P r, hS ⟨r, hr, rfl⟩, cylFaceEquiv_cylOrientedFace hinj hfin r⟩
  have hfam : ∀ X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W ∧ Ψ X.lower},
      CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ (cylFaceEquiv hinj hfin '' W)
        X.1.verticalDefects := by
    intro X
    refine ⟨X.1.verticalNonempty, X.1.verticalSeparated, ?_⟩
    intro d hd
    apply hwin
    refine (Set.image_mono ?_).trans (X.2.1 ((cylInterfaceBaseOverlapGraph X.1.lower
      X.1.verticalDefects).connectedComponentMk (Sum.inr ⟨d, hd⟩)))
    intro r hr
    refine Set.mem_iUnion₂.mpr ⟨Sum.inr ⟨d, hd⟩, ?_, ?_⟩
    · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl
    · change r ∈ axisReferenceFootprint 2 φ (nbhd2 (cylAxisSupportLift P 2 d.support))
      rw [axisReferenceFootprint_vertical]
      exact hr
  let Φ : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W ∧ Ψ X.lower} →
      Σ h : {h : CylTwoStepHistory P φ hφ // Ψ h ∧ CylLowerFootprintsIn h W},
        {F : Finset (CylAxisDefect P 2 h.1.finalSurface) //
          CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ
            (cylFaceEquiv hinj hfin '' W) F} :=
    fun X => ⟨⟨X.1.lower, X.2.2, X.1.lowerFootprintsIn_of_old X.2.1⟩,
      ⟨X.1.verticalDefects, hfam X⟩⟩
  have hΦ : Function.Injective Φ := by
    intro X Y hXY
    have hl : X.1.lower = Y.1.lower := congrArg (fun a => a.1.1) hXY
    have hv : HEq X.1.verticalDefects Y.1.verticalDefects :=
      sigma_subtype_heq (A := {h : CylTwoStepHistory P φ hφ // Ψ h ∧ CylLowerFootprintsIn h W})
        (T := fun h => Finset (CylAxisDefect P 2 h.1.finalSurface))
        (p := fun h F => CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ
          (cylFaceEquiv hinj hfin '' W) F) hXY
    exact Subtype.ext (CylCompleteHistory.ext_of_lower_vertical hl hv)
  let w : (Σ h : {h : CylTwoStepHistory P φ hφ // Ψ h ∧ CylLowerFootprintsIn h W},
        {F : Finset (CylAxisDefect P 2 h.1.finalSurface) //
          CylVerticalFamilyAllowed (hinj := hinj) (hfin := hfin) φ
            (cylFaceEquiv hinj hfin '' W) F}) → ℝ≥0∞ :=
    fun p => ENNReal.ofReal (Real.exp (-t * p.1.1.excess)) *
      ∏ d ∈ p.2.1, cylVerticalWeight t p.1.1.finalSurface d
  have hw : ∀ X, ENNReal.ofReal (Real.exp (-t * X.1.excess)) = w (Φ X) := by
    intro X
    change _ = ENNReal.ofReal (Real.exp (-t * X.1.lower.excess)) *
      ∏ d ∈ X.1.verticalDefects, cylVerticalWeight t X.1.lower.finalSurface d
    rw [CylCompleteHistory.excess_eq_sum hinj hfin X.1]
    unfold cylVerticalWeight
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add]
    congr 2
    rw [← Finset.mul_sum]
    ring
  calc (∑' X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn W ∧ Ψ X.lower},
        ENNReal.ofReal (Real.exp (-t * X.1.excess)))
      = ∑' X, w (Φ X) := tsum_congr hw
    _ ≤ ∑' p, w p := ENNReal.tsum_comp_le_tsum_of_injective hΦ w
    _ = _ := by
      rw [ENNReal.tsum_sigma']
      refine tsum_congr fun h => ?_
      rw [← ENNReal.tsum_mul_left]

/-- Third stage with the predicate retained: complete histories with old footprints in `W` and a
lower history satisfying `Ψ` have total weight at most `e^{ε_t |W|}` times the lower sum at the
shifted temperature `t - ε_t`. -/
theorem cylHistorySum_le_lowerSum_pred :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ {Λ : Type} [AddCommGroup Λ] (P : Λ →+ Cube) (hinj : CylNoVerticalPeriod P)
        (hfin : CylFiniteIndex P) (φ : Cube → Bool) (hφ : IsMonotoneSurface φ)
        (hperφ : CylPeriodic P φ) (hendsφ : HasVerticalEnds φ)
        (W : Finset (CylOrientedFace P)),
        (W : Set _) ⊆ cylFaces P φ → ∀ Ψ : CylTwoStepHistory P φ hφ → Prop,
        (∑' X : {X : CylCompleteHistory P φ hφ // X.OldFootprintsIn (W : Set _) ∧ Ψ X.lower},
            ENNReal.ofReal (Real.exp (-t * X.1.excess))) ≤
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * W.card)) *
            ∑' h : {h : CylTwoStepHistory P φ hφ // Ψ h ∧ CylLowerFootprintsIn h (W : Set _)},
              ENNReal.ofReal (Real.exp (-(t - C * Real.exp (-t / 64)) * h.1.excess)) := by
  obtain ⟨C, t₀, hC, hbound⟩ := cylThirdStage_lowerHistoryBound
  refine ⟨C, t₀, hC, ?_⟩
  intro t ht Λ _ P hinj hfin φ hφ hperφ hendsφ W hWφ Ψ
  let Wq : Finset (QuotientOrientedFace (cylQuotient P hinj hfin)) :=
    W.image (cylFaceEquiv hinj hfin)
  have hWq : (Wq : Set _) = cylFaceEquiv hinj hfin '' (W : Set _) := by
    simp [Wq, Finset.coe_image]
  have hWqφ : (Wq : Set _) ⊆ cylQuotientFaces hinj hfin φ := by
    rw [hWq, ← cylFaceEquiv_image_cylFaces hinj hfin]
    exact Set.image_mono hWφ
  have hcard : Wq.card = W.card :=
    Finset.card_image_of_injective _ (cylFaceEquiv hinj hfin).injective
  refine (cylHistorySum_le_pred hinj hfin t (W : Set _) Ψ).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun h => ?_
  have hth := hbound t ht P hinj hfin φ hφ hperφ hendsφ h.1 Wq hWqφ (by
    intro C'
    rw [hWq]
    exact h.2.2.quotient hinj hfin C')
  rw [hcard] at hth
  rw [← hWq] at *
  calc ENNReal.ofReal (Real.exp (-t * h.1.excess)) * _
      ≤ ENNReal.ofReal (Real.exp (-t * h.1.excess)) *
          ENNReal.ofReal (Real.exp ((C * Real.exp (-t / 64)) * ((W.card : ℝ) + h.1.excess))) :=
        mul_le_mul' le_rfl hth
    _ = _ := by
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
        mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      congr 2
      ring

end
end TiltedIsing.Impl.Interface
end
