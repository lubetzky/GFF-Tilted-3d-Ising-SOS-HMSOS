-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOrderedPairing
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockAlgebra
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import TiltedIsing.Impl.Reference.NativeUVInputC3FormalBlocks
import Mathlib.Tactic

/-! # Projected incoming coefficients of the transported band -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topFullOrderedCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ α j).variation := by
  have := nativeUVC3TopOrderedCoefficient_finiteVariation (r := r) L hL v hv top h M χ α j
  rw [nativeUVC3TopFullOrderedCoefficient_eq_restoreCoefficient L hL v hv]
  exact isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L _)

private theorem topFullOrderedCoefficient_anchor_eq
    {r q f : ℕ} (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j k : Fin f ⊕ Fin q) :
    nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ α j =
      nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ α k := rfl

private theorem topCumulant_permute_univ {I : Type*} [Fintype I] [LinearOrder I]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (Z : I → GaussianExternalAlgebra n d)
    (hZ : ∀ i j, Commute (Z i) (Z j)) (e : Equiv.Perm I) :
    gaussianCovarianceJointCumulant C (fun i : (Finset.univ : Finset I) => Z (e i.val)) =
      gaussianCovarianceJointCumulant C (fun i : (Finset.univ : Finset I) => Z i.val) := by
  let U := (Finset.univ : Finset I)
  let E : U ≃ I := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
  exact (referenceUV_gaussianCovarianceJointCumulant_equiv C Z hZ (E.trans e)).trans
    (referenceUV_gaussianCovarianceJointCumulant_equiv C Z hZ E).symm

/-- Relabeling the independently tested source insertions leaves the
full-label formal coefficient of the actual torus log unchanged. -/
theorem nativeUVC3TopFormalLog_fullLabel_permute_sources
    {r q d : ℕ}
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (t : Equiv.Perm (Fin q))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let X' := fun i =>
      ∫ z, referenceUV_bareSpatialVertex L hL ambient v (χ ∘ t.symm) (φ ∘ t.symm) i z ∂μ i
    let hv₁ := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let hv₂ := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv
      (χ ∘ t.symm) (φ ∘ t.symm) (fun i => hφ (t.symm i))
    let a := referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))
    coeff a (referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) P)
        (fun i => ⟨X' i,(hv₂ i).2⟩))) =
      coeff a (referenceUV_formalSourceLog
        (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) P)
        (fun i => ⟨X i,(hv₁ i).2⟩))) := by
  intro m μ X X' hv₁ hv₂ a
  let b := finSumFinEquiv (m := r) (n := q)
  let e := b.symm.trans (((Equiv.refl (Fin r)).sumCongr t.symm).trans b)
  let G (χ' : Fin q → Bool) (φ' : Fin q → ℝ × ℝ → ℂ) (j : Fin r ⊕ Fin q) :=
    ∫ z : referenceUV_bareVertexSites j → ℝ × ℝ,
      referenceUV_bareSpatialVertexWeight L v φ' j z •
        referenceUV_bareSpatialDensityWord L hL ambient χ' j z ∂(Measure.pi fun _ => m)
  have hrel : X' = X ∘ e := by
    funext i
    obtain ⟨j, rfl⟩ := b.surjective i
    change G (χ ∘ t.symm) (φ ∘ t.symm) (b.symm (b j)) =
      G χ φ (b.symm (e (b j)))
    simp only [e, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply]
    cases j <;> rfl
  apply Subtype.ext
  dsimp only [a]
  rw [nativeUVFormalLog_coeff_labels_eq_cumulant, nativeUVFormalLog_coeff_labels_eq_cumulant]
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
  let F := referenceUV_externalSubstitution P
  let U := (Finset.univ : Finset (Fin (r+q)))
  change gaussianCovarianceJointCumulant C (fun i : U => F (X' i.val)) =
    gaussianCovarianceJointCumulant C (fun i : U => F (X i.val))
  rw [hrel]
  exact topCumulant_permute_univ C (fun i => F (X i))
    (fun i j => ((hv₁ i).2.commute (X j)).map F) e

/-- The projected restored family reads the same exact joint
coefficient of the regrouped formal shell step. -/
theorem nativeUVC3TopFormalLog_coord_eq_restoredPairings
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) =>
      Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let B := referenceUV_bareSpatialVertex L hL ambient v χ φ
    let H := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let X := fun i => (⟨∫ z, B i z ∂μ i, (H i).2⟩ : Algebra.even _)
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) P) X)
    let b := ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q φ
    (∀ α, Measurable (T α)) → (∀ α, ∃ C : ℝ, ∀ y, ‖T α y‖ ≤ C) →
    b * (monomialBasis d).coord u
      (coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))))
        W : Algebra.even d) =
      ∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j] := by
  classical
  intro m μ B H X W b Q T hT hbound
  let A := fun (χ' : Fin q → Bool) (α' : Fin u.card → Bool × Bool) j' =>
    nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M χ' α' j'
  change _ = ∑ α, ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q φ y
    ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_symmetrizeCoefficient A χ α j]
  rw [referenceUV_symmetrizeCoefficient_pair_exterior A
    (fun χ' α' j' => topFullOrderedCoefficient_finiteVariation L hL v hv top h M χ' α' j')
    (fun χ' α' j' j'' => topFullOrderedCoefficient_anchor_eq L hL v top h M χ' α' j' j'') χ j u Q φ hT hbound]
  let a := referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q)))
  let z := b * (monomialBasis d).coord u (coeff a W : Algebra.even d)
  change z = _
  have hpair (t : Equiv.Perm (Fin q)) :
      (∑ α, ∫ᵛ y, referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y
        ∂[ContinuousLinearMap.mul ℝ ℂ; A (χ ∘ t.symm) α ((Equiv.refl _).sumCongr t j)]) = z := by
    let e := (Equiv.refl (Fin u.card)).sumCongr t
    let R := fun (y : (Fin u.card ⊕ Fin q) → ℝ × ℝ) => y ∘ e
    have hR : Measurable R := Measurable.of_eval fun i => measurable_pi_apply (e i)
    have ht (α : Fin u.card → Bool × Bool) :
        referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) = T α ∘ R := by
      funext y
      simpa [T, R, e, Equiv.Perm.one_def] using
        (referenceUV_exteriorCoefficientTest_permute u α Q φ (1 : Equiv.Perm (Fin u.card)) t y).symm
    have hr := nativeUVC3TopFormalLog_coord_eq_restoredOrderedPairings (r := r)
      L hL top h M ambient hh hambient v hv (χ ∘ t.symm) (φ ∘ t.symm) (fun i => hφ (t.symm i))
      u (e j) P (fun α => by
        change Measurable (referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm))
        rw [ht α]
        exact (hT α).comp hR)
      (fun α => by
        obtain ⟨C, hC⟩ := hbound α
        refine ⟨C, fun y => ?_⟩
        change ‖referenceUV_exteriorCoefficientTest u α Q (φ ∘ t.symm) y‖ ≤ C
        rw [ht α]
        exact hC (R y))
    refine hr.symm.trans ?_
    have hl := nativeUVC3TopFormalLog_fullLabel_permute_sources (r := r)
      L hL top h M ambient v hv χ φ hφ t P
    exact congrArg (fun w : Algebra.even d => b * (monomialBasis d).coord u w.val) hl
  simp_rw [hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero q), one_mul]

/-- The logarithmic coefficient of a subset of the original labeled
vertices is the full-label logarithm of its own coupling and source
insertions on the same Fourier carrier. -/
theorem nativeUVC3TopFormalLog_bareBlock_eq_fullLabel
    {r q r' q' d : ℕ} (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let B := referenceUV_bareBlockEmbedding e t
    let S := (Finset.univ : Finset (Fin (r'+q'))).map B
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let μ' := fun i : Fin (r'+q') => Measure.pi fun _ : ReferenceUVBareFinVertexSites r' q' i => m
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let Y := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v (χ ∘ t) (φ ∘ t) i z ∂μ' i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let HY := referenceUV_bareSpatialVertex_integrable_even (r := r') L hL ambient v hv
      (χ ∘ t) (φ ∘ t) (fun i => hφ (t i))
    coeff (referenceUV_labelIndex S)
      (referenceUV_formalSourceLog (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) P)
        (fun i => ⟨X i,(HX i).2⟩))) =
    coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r'+q'))))
      (referenceUV_formalSourceLog (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) P)
        (fun i => ⟨Y i,(HY i).2⟩))) := by
  classical
  intro B S m μ μ' X Y HX HY
  let E : Fin (r'+q') ≃ S := Equiv.ofBijective
    (fun i => ⟨B i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => B.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have hXY : Y = fun i => X (B i) := by
    let b := finSumFinEquiv (m := r) (n := q)
    let b' := finSumFinEquiv (m := r') (n := q')
    let G {R Q : ℕ} (χ' : Fin Q → Bool) (φ' : Fin Q → ℝ × ℝ → ℂ) (j : Fin R ⊕ Fin Q) :=
      ∫ z : referenceUV_bareVertexSites j → ℝ × ℝ,
        referenceUV_bareSpatialVertexWeight L v φ' j z •
          referenceUV_bareSpatialDensityWord L hL ambient χ' j z ∂(Measure.pi fun _ => m)
    funext i
    obtain ⟨j, rfl⟩ := b'.surjective i
    change G (χ ∘ t) (φ ∘ t) (b'.symm (b' j)) =
      G χ φ (b.symm (b ((e.sumMap t) (b'.symm (b' j)))))
    simp only [Equiv.symm_apply_apply]
    cases j <;> rfl
  apply Subtype.ext
  rw [nativeUVFormalLog_coeff_labels_eq_cumulant, nativeUVFormalLog_coeff_labels_eq_cumulant]
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
  let F := referenceUV_externalSubstitution P
  let U := (Finset.univ : Finset (Fin (r'+q')))
  let E₀ : U ≃ Fin (r'+q') := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
  change gaussianCovarianceJointCumulant C (fun i : S => F (X i.val)) =
    gaussianCovarianceJointCumulant C (fun i : U => F (Y i.val))
  rw [hXY]
  exact (referenceUV_gaussianCovarianceJointCumulant_equiv C
    (fun i : S => F (X i.val)) (fun i j => ((HX i).2.commute (X j)).map F) (E₀.trans E)).symm

/-- Read an occupied incoming block directly from its restored
projected coefficient measures. The factor removes precisely the
coupling and source polarizations of this block. -/
theorem nativeUVC3TopFormalLog_bareBlock_coord_eq_restoredPairings
    {r q r' q' d : ℕ} [Nonempty (Fin (r'+q'))]
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q')
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) P)
        (fun i => ⟨X i,(HX i).2⟩))
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q (φ ∘ t)
    (∀ α, Measurable (T α)) → (∀ α, ∃ C : ℝ, ∀ y, ‖T α y‖ ≤ C) →
    ((r'.factorial : ℂ) * (q'.factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (coeff (referenceUV_labelIndex S) W : Algebra.even d) =
      ∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r') L hL v top h M (χ ∘ t) α j] := by
  intro S m μ X HX W Q T hT hbound
  have hblock := nativeUVC3TopFormalLog_bareBlock_eq_fullLabel e t L hL top h M ambient v hv χ φ hφ P
  have hpair := nativeUVC3TopFormalLog_coord_eq_restoredPairings (r := r')
    L hL top h M ambient hh hambient v hv (χ ∘ t) (φ ∘ t) (fun i => hφ (t i)) u j P hT hbound
  dsimp only at hblock hpair
  exact (congrArg (fun z : Algebra.even d => ((r'.factorial : ℂ) * (q'.factorial : ℂ))⁻¹ *
    (monomialBasis d).coord u z.val) hblock).trans hpair

/-- Reconstruct one incoming exterior sector from its actual restored
coefficient measures. The coupling and source factorials undo the
polarized measure normalization, exactly once for this block. -/
theorem nativeUVC3TopFormalLog_bareBlock_degree_eq_restoredPairings_of_boundedTests
    {r q r' q' f : ℕ} [Nonempty (Fin (r'+q'))]
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (j : Fin f ⊕ Fin q') :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) LinearMap.id)
        (fun i => ⟨X i,(HX i).2⟩))
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL ambient a.1 a.2 x
    let U := {u : Finset (Fin (2*m)) // Even u.card ∧ u.card = f}
    let a := fun (u : U) => Sum.map (Fin.cast u.property.2.symm) id j
    let T := fun (u : U) (β : Fin u.val.card → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u.val β Q (φ ∘ t)
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val =
      ∑ u : U,
        (((r'.factorial : ℂ) * (q'.factorial : ℂ)) *
          ∑ β, ∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r') L hL v top h M (χ ∘ t) β (a u)]) •
        monomialBasis m u.val := by
  classical
  intro m S cell μ X HX W Q U a T hT hbound
  have hpair (u : U) :
      (monomialBasis m).coord u.val (coeff (referenceUV_labelIndex S) W : Algebra.even m) =
        ((r'.factorial : ℂ) * (q'.factorial : ℂ)) *
          ∑ β, ∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r') L hL v top h M (χ ∘ t) β (a u)] := by
    have hu := nativeUVC3TopFormalLog_bareBlock_coord_eq_restoredPairings e t L hL top h M ambient hh hambient
      v hv χ φ hφ u.val (a u) LinearMap.id (hT u) (hbound u)
    dsimp only at hu
    have hfact : (r'.factorial : ℂ) * (q'.factorial : ℂ) ≠ 0 := mul_ne_zero
      (by exact_mod_cast Nat.factorial_ne_zero r') (by exact_mod_cast Nat.factorial_ne_zero q')
    apply (inv_mul_eq_iff_eq_mul₀ hfact).mp
    exact hu
  simp_rw [← hpair]
  let D := (Finset.univ : Finset (Finset (Fin (2*m)))).filter
    (fun u => Even u.card ∧ u.card = f)
  change (∑ u ∈ D, (monomialBasis m).coord u
      (coeff (referenceUV_labelIndex S) W : Algebra.even m) • monomialBasis m u) = _
  exact Finset.sum_subtype D (p := fun u => Even u.card ∧ u.card = f)
    (fun u => by simp [D]) (fun u : Finset (Fin (2*m)) =>
      (monomialBasis m).coord u (coeff (referenceUV_labelIndex S) W : Algebra.even m) •
        monomialBasis m u)

/-- The restored upper-band measures reconstruct an entire incoming
word on the common carrier. Testing coordinates outside its exterior
degree contributes zero. -/
theorem nativeUVC3TopFormalLog_bareBlock_degree_eq_wordPairings_of_boundedTests
    {r q r' q' f : ℕ} [Nonempty (Fin (r'+q'))] (hf : Even f)
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (j : Fin f ⊕ Fin q') :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) LinearMap.id)
        (fun i => ⟨X i,(HX i).2⟩))
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL ambient a.1 a.2 x
    let T := fun (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u β Q (φ ∘ t)
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val =
      (((r'.factorial : ℂ) * (q'.factorial : ℂ))) •
        ∑ β : Fin f → Bool × Bool, ∑ u : Finset (Fin (2*m)),
          (∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r') L hL v top h M (χ ∘ t) β j]) •
            monomialBasis m u := by
  classical
  intro m S cell μ X HX W Q T hT hb
  let D := (Finset.univ : Finset (Finset (Fin (2*m)))).filter
    (fun u => Even u.card ∧ u.card = f)
  let U := {u : Finset (Fin (2*m)) // Even u.card ∧ u.card = f}
  let R (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) :=
    ∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
      nativeUVC3TopFullCoefficient (r := r') L hL v top h M (χ ∘ t) β j]
  let a (u : U) := Sum.map (Fin.cast u.property.2.symm) id j
  let G (u : U) (β : Fin u.val.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest u.val β Q (φ ∘ t)
  have hG (u : U) : (∀ β, Measurable (G u β)) ∧ (∀ β, ∃ C : ℝ, ∀ y, ‖G u β y‖ ≤ C) := by
    obtain ⟨u, hu, he⟩ := u
    subst f
    exact ⟨hT u, hb u⟩
  have hread := nativeUVC3TopFormalLog_bareBlock_degree_eq_restoredPairings_of_boundedTests
    e t L hL top h M ambient hh hambient v hv χ φ hφ j (fun u => (hG u).1) (fun u => (hG u).2)
  dsimp only at hread
  change (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val = _ at hread
  rw [hread, Finset.sum_comm, Finset.smul_sum]
  let c := ((r'.factorial : ℂ) * (q'.factorial : ℂ))
  have hzero (u : Finset (Fin (2*m))) (hu : u ∉ D) (β : Fin f → Bool × Bool) :
      R u β = 0 := by
    have hcard : f ≠ u.card := by
      intro he
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hf, he.symm⟩)
    have ht (y : (Fin f ⊕ Fin q') → ℝ × ℝ) : T u β y = 0 := by
      unfold T referenceUV_exteriorCoefficientTest
      rw [Module.Basis.coord_apply,
        monomialBasis_repr_eq_zero_of_mem_exteriorPower _ (ExteriorAlgebra.ιMulti_range ℂ f
          (Set.mem_range_self (fun i => Q (β i) (y (.inl i))))) u hcard, mul_zero]
    simp [R, ht]
  symm
  have hsub := Finset.sum_subset (Finset.subset_univ D)
    (f := fun u => c • ∑ β : Fin f → Bool × Bool, R u β • monomialBasis m u)
    (fun u _ hu => by simp only [hzero u hu, zero_smul, Finset.sum_const_zero, smul_zero])
  change (∑ u, c • ∑ β : Fin f → Bool × Bool, R u β • monomialBasis m u) = _
  rw [← hsub]
  rw [Finset.sum_subtype D (p := fun u => Even u.card ∧ u.card = f)
    (fun u => by simp [D]) (fun u => c • ∑ β : Fin f → Bool × Bool, R u β • monomialBasis m u)]
  apply Finset.sum_congr rfl
  rintro ⟨u, hu, he⟩ _
  subst f
  rw [Finset.smul_sum]
  simp only [smul_smul]
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hj : Sum.map (Fin.cast (rfl : u.card = u.card)) id j = j := by
    cases j <;> rfl
  simp only [R, T, Q, c, hj, m]

end TiltedIsing.Impl.Reference
