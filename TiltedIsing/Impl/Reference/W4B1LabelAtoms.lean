-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
public import TiltedIsing.Impl.Reference.PlaneLabelPerms
public import TiltedIsing.Impl.Reference.C3SeedFourierTransport
public import TiltedIsing.Impl.Reference.C3SeedOrderedFourier
import Mathlib.Tactic

/-! # The plane leaf symbol of an ordinary word and the endpoint symbol in plane coordinates (B1)

The plane leaf symbol of a block without derivatives is the Fourier test of its measure against
the canonical phase `o4WardSamplingPhase (s⁻¹ • chartInv q)`.  The signed continuum endpoint
symbol of the physical coefficients is the signed permutation sum of the same tests of the
unpermuted measure at the label `packet7C3SeedLabelEquiv` of the jet labels, which is the plane
colour of the jet labels.  These are the two identifications used to match the plane labels with
the endpoint symbol.  The torus analogue is `packet7C3ContinuumEndpointSymbol_eq_retainedFourier`;
its proof is reused with the torus mode momenta replaced by arbitrary momenta. -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- The plane leaf symbol of a block without derivatives is the canonical Fourier test of its
measure. -/
theorem planeLatticeLeaf_nil_eq (D : AdaptedInfraredCutoffData) {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) (β : Fin f → Fin 4)
    (ℓ : Fin f → ℝ × ℝ) :
    planeLatticeLeaf (r := 0) (f := fun _ => f) (v := 0) D U (fun _ => []) β ℓ =
      ∫ᵛ y, (∏ k, o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
          (packet7C3Parameters D).chartInv (jetLabelSign (β k) • ℓ k)) (y (Sum.inl k)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  unfold planeLatticeLeaf planeLeafSymbolTerm planeLeafReadout
  have h1 : (∏ l : Fin f, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
      (Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (β x) • ℓ x))
        (finZeroElim : Fin 0 → ReferenceSamplingPlane) (Sum.inl l)) ([] : List (Fin 2))) = 1 := by
    simp [planeDerivFactor]
  rw [h1, one_mul]
  congr 1
  funext y
  change (∏ l : Fin f ⊕ Fin 0, Complex.exp (planeLinePairing (packet7C3Parameters D)
      (planeHalf_pos D) (Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (β x) • ℓ x))
        (finZeroElim : Fin 0 → ReferenceSamplingPlane) l) (y l))) = _
  rw [Fintype.prod_sum_type]
  have h2 : (∏ l : Fin 0, Complex.exp (planeLinePairing (packet7C3Parameters D)
      (planeHalf_pos D) (Sum.elim (fun x => referenceWickCenterMomentum (jetLabelSign (β x) • ℓ x))
        (finZeroElim : Fin 0 → ReferenceSamplingPlane) (Sum.inr l)) (y (Sum.inr l)))) = 1 :=
    Finset.prod_of_isEmpty _
  rw [h2, mul_one]
  refine Finset.prod_congr rfl fun k _ => ?_
  unfold o4WardSamplingPhase
  congr 1
  rw [Sum.elim_inl, planeLinePairing_eq, planeSpectrumEquiv_apply, referenceWickAngularMomentum_center]
  congr 1
  simp only [momentumPairing, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ring

theorem seedLabelEquiv_comp_perm (G : AdaptedInfraredCutoffData) (f : ℕ) (β : Fin f → Bool × Bool)
    (π : Equiv.Perm (Fin f)) :
    packet7C3SeedLabelEquiv G f (β ∘ π) = packet7C3SeedLabelEquiv G f β ∘ π := by
  classical
  unfold packet7C3SeedLabelEquiv
  split_ifs <;> rfl

/-- The label of the physical coefficients attached to a family of jet labels is the plane colour
of the jet labels. -/
theorem seedLabelEquiv_jetToLabel_eq_planeColour (D : AdaptedInfraredCutoffData) {f : ℕ}
    (β : Fin f → Fin 4) :
    packet7C3SeedLabelEquiv D f (referenceTorus_jetToLabel ∘ β) =
      fun x => planeColourOfLabel D (β x) := by
  have h := packet7C3SeedJetLabel_oriented D (f := f)
    (fun i => packet7C3NativeModeChirality D (β i)) (fun i => packet7C3NativeModeColour (β i))
  have hβ : (fun i => packet7C3SeedJetLabel D (packet7C3NativeModeChirality D (β i))
      (packet7C3NativeModeColour (β i))) = β := funext fun i => packet7C3SeedJetLabel_nativeMode D (β i)
  rw [hβ] at h
  rw [h]
  funext x
  simp [planeColourOfLabel]

/-- The signed continuum endpoint symbol of the physical coefficients, in plane coordinates: the
signed permutation sum of the canonical Fourier tests of the unpermuted measure at the plane
colours of the permuted jet labels (the plane analogue of
`packet7C3ContinuumEndpointSymbol_eq_retainedFourier`, whose proof is followed). -/
theorem endpointSymbol_physical_eq_planeFourier (D : AdaptedInfraredCutoffData)
    (U : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (hn : Even (n + 2)) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hU : ∀ β, IsFiniteMeasure (U (n + 2) β).variation) :
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D U) (n + 1) α q =
      ∑ π : Equiv.Perm (Fin (n + 2)), (π.sign : ℂ) *
        ∫ᵛ x, (∏ k, o4WardSamplingPhase ((packet7InitialRadius D / 2)⁻¹ •
            (packet7C3Parameters D).chartInv (jetLabelSign (α (π k)) • q (π k))) (x (Sum.inl k)))
          ∂[ContinuousLinearMap.mul ℝ ℂ;
            U (n + 2) (fun x => planeColourOfLabel D (α (π x)))] := by
  classical
  unfold o4ContinuumEndpointSymbol
  refine Finset.sum_congr rfl fun π _ => ?_
  congr 1
  have hlabel : packet7C3SeedLabelEquiv D (n + 2) (referenceTorus_jetToLabel ∘ (α ∘ π)) =
      fun x => planeColourOfLabel D (α (π x)) :=
    seedLabelEquiv_jetToLabel_eq_planeColour D (α ∘ π)
  simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure, hn, ite_true,
    packet7C3OrdinaryPhysicalCoefficients, hlabel]
  let s := packet7InitialRadius D / 2
  let P := packet7C3Parameters D
  let e := (nativeUVC3PositionEquiv P s (packet7C3PositionScale_pos D)).symm
  let X := (Fin (n + 2) ⊕ Fin 0) → ℝ × ℝ
  let φ (x : X) : X := e ∘ x
  let drop := referenceTorus_dropSources (n + 2)
  let F (x : Fin (n + 2) → ℝ × ℝ) :=
    ∏ k, o4WardSamplingPhase (jetLabelSign (α (π k)) • q (π k)) (x k)
  let μ := U (n + 2) (fun x => planeColourOfLabel D (α (π x)))
  let finitePinned : IsFiniteMeasure μ.variation := hU _
  let finiteMapped : IsFiniteMeasure (μ.map φ).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hφ : Measurable φ :=
    Measurable.of_eval fun k => e.continuous.measurable.comp (measurable_pi_apply k)
  have hdrop : Measurable drop := referenceTorus_dropSources_measurable _
  have hF : Measurable F := Finset.measurable_prod _ fun k _ =>
    (o4WardSamplingPhase_continuous _).measurable.comp (measurable_pi_apply k)
  have hnorm (x : Fin (n + 2) → ℝ × ℝ) : ‖F x‖ ≤ 1 := by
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
  unfold F
  refine Finset.prod_congr rfl fun k _ => ?_
  exact nativeUVC3PositionEquiv_symm_phase P s (packet7C3PositionScale_pos D) _ _

/-- In odd degree the endpoint symbol of the physical coefficients vanishes. -/
theorem endpointSymbol_physical_eq_zero_of_odd (D : AdaptedInfraredCutoffData)
    (U : ∀ f : ℕ, (Fin f → Bool × Bool) → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (n : ℕ) (hn : ¬ Even (n + 2)) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
    o4ContinuumEndpointSymbol (packet7C3OrdinaryPhysicalCoefficients D U) (n + 1) α q = 0 := by
  unfold o4ContinuumEndpointSymbol
  refine Finset.sum_eq_zero fun π _ => ?_
  simp only [referencePlanar_endpointMarks, referenceTorus_uvLimitMarkMeasure, hn, ite_false]
  rw [VectorMeasure.integral_zero_vectorMeasure, mul_zero]

end TiltedIsing.Impl.Reference.Packet7R1
