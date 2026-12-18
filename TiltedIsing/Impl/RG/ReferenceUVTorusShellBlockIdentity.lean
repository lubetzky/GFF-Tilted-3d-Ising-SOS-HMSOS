-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellContraction
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockShellPairings
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Fourier shell identity on one occupied block family -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- For an even family with a surviving slot in each incoming block,
the tested spatial shell contraction reads its formal cumulant with
the outgoing coupling, source and fermion factorials. -/
theorem referenceUV_torusShellBlockContraction_pair_fourier_of_occupied
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (s n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) [LinearOrder S]
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (ho : ∀ i : S, 0 < i.val.2.val + layout.sourceOrder i ∧ Even i.val.2.val)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode L hL M)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ a, Continuous (φ a)) (bφ : ∀ a y, ‖φ a y‖ ≤ 1)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let k := h + (s : ℤ)
    let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let P := referenceUV_fourierTestMap L hL M α p E
    let ψ := fun a y => Complex.exp
      (referenceDensityTorusRawFourierPhase L (p a).val (if (α a).2 then y else -y))
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a))
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k (k+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    let A := fun i : S => referenceUV_evenExteriorDegree
      (coeff (referenceUV_incomingBlockIndex i.val) W) i.val.2.val
    let C := -referenceUV_bandCovariance L hL h k M
    ((r.factorial : ℂ) * (q.factorial : ℂ) * (u.card.factorial : ℂ)) *
        (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_torusShellBlockContraction L hL M h s n v S layout χ u α]) =
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
        (fun i : S => referenceUV_externalSubstitution P (A i).val)) := by
  classical
  intro k E P ψ g cell μ X HX W A C
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let Lc (i : Fin b) := layout.couplingLabels (ι i)
  let Ls (i : Fin b) := layout.sourceLabels (ι i)
  let G : (Σ i : Fin b, Fin (Q i)) ≃ Σ i : S, Fin (layout.sourceOrder i) :=
    Equiv.sigmaCongrLeft (β := fun i : S => Fin (layout.sourceOrder i)) ι
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) := layout.sourceSlots.trans G.symm
  have hT (i : Fin b) (a : Fin (Q i)) : Ls i a = T.symm ⟨i,a⟩ := by
    let y : Fin q := T.symm ⟨i,a⟩
    have hy : layout.sourceSlots y = G ⟨i,a⟩ := by
      apply G.symm.injective
      change T y = G.symm (G ⟨i,a⟩)
      rw [G.symm_apply_apply]
      exact T.apply_symm_apply ⟨i,a⟩
    have hl := layout.sourceSlots_label y
    rw [hy] at hl
    exact hl
  have hocc (i : Fin b) : 0 < F i + Q i ∧ Even (F i) := ho (ι i)
  have (i : Fin b) : Nonempty (Fin (R i + Q i)) := ⟨⟨0, layout.occupied (ι i)⟩⟩
  let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
  let χ' (i : Fin b) := χ ∘ Ls i
  let Words := ∀ i : Fin b, Fin (F i) → Bool × Bool
  let Placements := ∀ i : Fin b, Fin (F i) → Option (Fin u.card)
  let Y (i : Fin b) := (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ
  let η := fun (β : Words) i => referenceUV_torusRestoredCoefficient (r := R i)
    L hL v (χ' i) (β i) M k n (j i)
  let τ (β : Words) := referenceUV_coefficientProduct (η β)
  let read := (monomialBasis d).coord u
  let D (β : Words) (κ : Placements) (x : ∀ i, Y i) :=
    read (gaussianCovarianceJointCumulant C (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
  let ν (β : Words) (κ : Placements) : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ :=
    if hκ : referenceUV_hasUniquePlacementLabels κ then
      let e := referenceUV_placedSlotEquiv κ hκ
      if ∀ a, α a = β (e a).1 (e a).2.val then
        ((τ β).withDensity (D β κ) (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
      else 0
    else 0
  let w := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  have hν : referenceUV_torusShellBlockContraction L hL M h s n v S layout χ u α =
      w • ∑ β : Words, ∑ κ : Placements, ν β κ := by
    unfold referenceUV_torusShellBlockContraction
    dsimp only
    rw [dite_eq_left hocc]
  have hψ (a : Fin u.card) : Continuous (ψ a) := by
    have hc : Continuous (referenceDensityTorusRawFourierPhase L (p a).val) := by
      unfold referenceDensityTorusRawFourierPhase
      fun_prop
    by_cases ha : (α a).2
    · simpa only [ψ, ite_eq_left ha, Function.comp_def] using Complex.continuous_exp.comp hc
    · simpa only [ψ, ite_eq_right ha, Function.comp_def] using Complex.continuous_exp.comp
        (hc.comp (continuous_neg : Continuous (fun y : ℝ × ℝ => -y)))
  have hbψ (a y) : ‖ψ a y‖ ≤ 1 := by
    simp [ψ, Complex.norm_exp, referenceDensityTorusRawFourierPhase, Complex.mul_re]
  have hg : Measurable g :=
    (Finset.measurable_prod _ fun a _ => (hψ a).measurable.comp
      (measurable_pi_apply (Sum.inl a : Fin u.card ⊕ Fin q))).mul
      (Finset.measurable_prod _ fun a _ => (hφ a).measurable.comp
        (measurable_pi_apply (Sum.inr a : Fin u.card ⊕ Fin q)))
  have hbg (y) : ‖g y‖ ≤ 1 := by
    simp only [g, norm_mul, norm_prod]
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => hbψ a _)
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => bφ a _)
  have hνfinite (β : Words) (κ : Placements) : IsFiniteMeasure (ν β κ).variation := by
    unfold ν
    split
    · dsimp only
      split
      · have hD : (τ β).Integrable (D β κ) :=
          (referenceUV_torusShellPlacement_integrable L hL M h k n v hv R Q F χ' β j κ E
            basis read (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by simp)).2
        have := referenceUV_withComplexDensity_finiteVariation (τ β) (D β κ) hD
        exact isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
      · rw [VectorMeasure.variation_zero]
        infer_instance
    · rw [VectorMeasure.variation_zero]
      infer_instance
  have hI (β : Words) (κ : Placements) : (ν β κ).Integrable g := by
    have := hνfinite β κ
    exact Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall hbg)
  have hsum : (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ∑ β : Words, ∑ κ : Placements, ν β κ]) =
      ∑ β : Words, ∑ κ : Placements, ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ν β κ] := by
    rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun β _ =>
      VectorMeasure.Integrable.finsetSum_vectorMeasure (fun κ _ => hI β κ))]
    refine Finset.sum_congr rfl fun β _ => ?_
    exact VectorMeasure.integral_finsetSum_vectorMeasure (fun κ _ => hI β κ)
  let Qp (a : Bool × Bool) := referenceUV_positionFieldVector L hL M a.1 a.2
  let BY (β : Words) (i : Fin b) (y : Y i) :=
    (∏ a : Fin (Q i), φ (Ls i a) (y (.inr a))) •
      ExteriorAlgebra.ιMulti ℂ (F i) (fun l => (Qp (β i l) (y (.inl l)), P (Qp (β i l) (y (.inl l)))))
  let U (β : Words) i := ∑ l : J,
    (∫ᵛ y, basis.coord l (BY β i y) ∂[ContinuousLinearMap.mul ℝ ℂ; η β i]) • basis l
  have hread (β : Words) : (∑ κ : Placements,
      ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ν β κ]) =
      read (gaussianCovarianceJointCumulant C (U β)) := by
    have hrc := referenceUV_torusShellWord_pair_fourier_eq_placements L hL M h k n v hv
      R Q F χ' β j T u α p φ (fun a => (hφ a).measurable) bφ basis
    dsimp only at hrc
    let pair (δ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :=
      ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; δ]
    have hzero : pair 0 = 0 :=
      VectorMeasure.integral_zero_vectorMeasure
    change (∑ κ : Placements, pair (ν β κ)) = _
    simp only [ν, apply_dite, apply_ite, hzero]
    simpa only [pair, U, BY, η, χ', C, E, P, ψ, g, D, τ, read, Qp, Y, Placements, hT] using hrc.symm
  have htests (i : Fin b) (z : Finset (Fin (2 *
      Fintype.card (ReferenceDensityTorusFieldMode L hL M)))) (β : Fin (F i) → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded z β Qp
      (fun a => referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
      (fun a => referenceUV_positionFieldVector_norm_le L hL M a.1 a.2)
      (φ ∘ Ls i) (fun a => (hφ (Ls i a)).measurable) (fun a => bφ (Ls i a))
  have hr := referenceUV_torusIncomingBlockCumulant_reindex_eq_sum_pairedWords_of_boundedTests
    L hL M h k n v hv χ φ hφ (fun i => (ι i).val) R Q Lc Ls
    (fun i => layout.labels_eq (ι i)) (fun i => (hocc i).2) j P basis
    (fun i z β => (htests i z β).1) (fun i z β => (htests i z β).2)
  have hr' : gaussianCovarianceJointCumulant C
      (fun i : Fin b => referenceUV_externalSubstitution P (A (ι i)).val) =
        (∏ i, ((R i).factorial : ℂ) * ((Q i).factorial : ℂ)) •
          ∑ β : Words, gaussianCovarianceJointCumulant C (U β) := hr
  have hcomm (i i' : S) : Commute (referenceUV_externalSubstitution P (A i).val)
      (referenceUV_externalSubstitution P (A i').val) :=
    ((A i).property.commute (A i').val).map (referenceUV_externalSubstitution P)
  change gaussianCovarianceJointCumulant C
    ((fun i : S => referenceUV_externalSubstitution P (A i).val) ∘ ι) = _ at hr'
  rw [referenceUV_gaussianCovarianceJointCumulant_equiv C
    (fun i : S => referenceUV_externalSubstitution P (A i).val) hcomm ι] at hr'
  change _ = read _
  rw [hr', map_smul, map_sum, hν, VectorMeasure.integral_smul_vectorMeasure, hsum]
  simp_rw [hread]
  rw [Complex.real_smul, smul_eq_mul, ← mul_assoc]
  apply congrArg (fun z : ℂ => z * ∑ β : Words, read (gaussianCovarianceJointCumulant C (U β)))
  simp only [w, Complex.ofReal_div, Complex.ofReal_prod, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hfac : ((r.factorial : ℂ) * (q.factorial : ℂ) * (u.card.factorial : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero r)
      (by exact_mod_cast Nat.factorial_ne_zero q)) (by exact_mod_cast Nat.factorial_ne_zero u.card)
  rw [← mul_div_assoc]
  exact mul_div_cancel_left₀ _ hfac

end TiltedIsing.Impl.RG
