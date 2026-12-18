-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SeedPinnedFourier
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalFourier
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import Mathlib.Tactic

/-! # Transport of the pinned UV leaf into the sampled seed coordinates -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters

private theorem seedLabelEquiv_comp
    (G : AdaptedInfraredCutoffData) (f : ℕ) (β : Fin f → Bool × Bool) (π : Equiv.Perm (Fin f)) :
    packet7C3SeedLabelEquiv G f (β ∘ π) = packet7C3SeedLabelEquiv G f β ∘ π := by
  classical
  unfold packet7C3SeedLabelEquiv
  split_ifs <;> rfl

private theorem seedLabelEquiv_snd
    (G : AdaptedInfraredCutoffData) (f : ℕ) (β : Fin f → Bool × Bool) (k : Fin f) :
    (packet7C3SeedLabelEquiv G f β k).2 = (β k).2 := by
  classical
  unfold packet7C3SeedLabelEquiv
  split_ifs <;> rfl

private theorem jetLabelSign_eq_colour (α : Fin 4) :
    jetLabelSign α = if (referenceTorus_jetToLabel α).2 then -1 else 1 := by
  fin_cases α <;> rfl

private theorem retainedPhase_eq_transported
    (P : GMT20Parameters) (s L : ℝ) (hs : 0 < s) (hL : 0 < L) (n : ℤ × ℤ)
    (x : ℝ × ℝ) (b : Bool) :
    o4WardSamplingPhase ((if b then -1 else 1 : ℝ) • P.modeMomentum L n)
      ((nativeUVC3PositionEquiv P s hs).symm x) =
      Complex.exp (referenceDensityTorusRawFourierPhase (s*L) n
        (packet7C3RetainedPhaseSign b • x)) := by
  let y := (nativeUVC3PositionEquiv P s hs).symm x
  have hy : s • P.chartTranspose y = x :=
    (nativeUVC3PositionEquiv P s hs).apply_symm_apply x
  have he := packet7C3_modePhase_dilate P s L hs hL n y (!b)
  dsimp only at he
  rw [hy] at he
  cases b <;> simpa only [Bool.not_true, Bool.not_false, Bool.false_eq_true, modePhase,
    o4WardSamplingPhase, momentumPairing, dot, packet7C3RetainedPhaseSign, ite_true, ite_false,
    one_smul, neg_one_smul, Prod.fst_neg, Prod.snd_neg, neg_mul, ← neg_add, Complex.ofReal_neg,
    mul_neg] using he

/-- The signed pinned Fourier permutation sum is exactly the continuum
endpoint symbol at the original torus momenta, with the label
conversion and the oriented chirality exchange. -/
theorem packet7C3ContinuumEndpointSymbol_eq_retainedFourier
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L)
    (U : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (hn : Even (n+2)) (α : Fin (n+2) → Fin 4) (m : Fin (n+2) → ℤ × ℤ)
    (hU : ∀ β, IsFiniteMeasure (U (n+2) β).variation) :
    let s := packet7InitialRadius G / 2
    let P := packet7C3Parameters G
    let labels := packet7C3SeedLabelEquiv G (n+2) (referenceTorus_jetToLabel ∘ α)
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients G U) (n+1) α
      (fun k => P.modeMomentum L (m k)) =
      ∑ π : Equiv.Perm (Fin (n+2)), (π.sign : ℂ) *
        ∫ᵛ x, packet7C3RetainedFourierPhase (s*L) (m ∘ π) (fun k => (labels (π k)).2) x
          ∂[ContinuousLinearMap.mul ℝ ℂ; U (n+2) (labels ∘ π)] := by
  intro s P labels
  classical
  unfold o4ContinuumEndpointSymbol
  apply Finset.sum_congr rfl
  intro π _
  congr 1
  have hlabel : packet7C3SeedLabelEquiv G (n+2)
      (referenceTorus_jetToLabel ∘ (α ∘ π)) = labels ∘ π :=
    seedLabelEquiv_comp G (n+2) (referenceTorus_jetToLabel ∘ α) π
  simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure, hn, ite_true,
    packet7C3OrdinaryPhysicalCoefficients, hlabel]
  let e := (nativeUVC3PositionEquiv P s (packet7C3PositionScale_pos G)).symm
  let X := (Fin (n+2) ⊕ Fin 0) → ℝ × ℝ
  let φ (x : X) : X := e ∘ x
  let drop := referenceTorus_dropSources (n+2)
  let F (x : Fin (n+2) → ℝ × ℝ) :=
    ∏ k, o4WardSamplingPhase (jetLabelSign (α (π k)) • P.modeMomentum L (m (π k))) (x k)
  let μ := U (n+2) (labels ∘ π)
  let finitePinned : IsFiniteMeasure μ.variation := hU _
  let finiteMapped : IsFiniteMeasure (μ.map φ).variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hφ : Measurable φ :=
    Measurable.of_eval fun k => e.continuous.measurable.comp (measurable_pi_apply k)
  have hdrop : Measurable drop := referenceTorus_dropSources_measurable _
  have hF : Measurable F := Finset.measurable_prod _ fun k _ =>
    (o4WardSamplingPhase_continuous _).measurable.comp (measurable_pi_apply k)
  have hnorm (x : Fin (n+2) → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
    simp only [F, norm_prod, o4WardSamplingPhase_norm, Finset.prod_const_one, le_refl]
  have hInt₁ : (μ.map φ).Integrable (F ∘ drop) :=
    Integrable.of_bound (hF.comp hdrop).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => hnorm (drop x))
  have hInt₂ : μ.Integrable ((F ∘ drop) ∘ φ) :=
    Integrable.of_bound ((hF.comp hdrop).comp hφ).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => hnorm (drop (φ x)))
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; (μ.map φ).map drop]) = _
  rw [VectorMeasure.integral_map hdrop hF.aestronglyMeasurable hInt₁]
  change (∫ᵛ x, (F ∘ drop) x ∂[ContinuousLinearMap.mul ℝ ℂ; μ.map φ]) = _
  rw [VectorMeasure.integral_map hφ (hF.comp hdrop).aestronglyMeasurable hInt₂]
  congr 1
  funext x
  unfold F packet7C3RetainedFourierPhase
  apply Finset.prod_congr rfl
  intro k _
  dsimp only
  rw [show (labels (π k)).2 = (referenceTorus_jetToLabel (α (π k))).2 from
    seedLabelEquiv_snd G (n+2) _ (π k), jetLabelSign_eq_colour]
  exact retainedPhase_eq_transported P s L (packet7C3PositionScale_pos G) hL _ _ _

end TiltedIsing.Impl.Reference
