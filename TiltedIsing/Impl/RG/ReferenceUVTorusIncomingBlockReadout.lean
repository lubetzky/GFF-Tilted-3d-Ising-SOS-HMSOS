-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedShellStep
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import Mathlib.Tactic

/-! # Spatial pairing of selected upper-band blocks

Coupling and source labels retain their role through the restriction
to a block. Each block can therefore be read by its own projected
coefficient measures with precisely its polarization factorial.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Restriction of the polarized bare labels to selected coupling
insertions and selected source insertions. -/
@[expose] def referenceUV_bareBlockEmbedding {r q r' q' : ℕ}
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q) : Fin (r'+q') ↪ Fin (r+q) :=
  finSumFinEquiv.symm.toEmbedding.trans ((e.sumMap t).trans finSumFinEquiv.toEmbedding)

/-- Every incoming subset has separate coupling and source
enumerations, with their total size equal to the subset cardinality. -/
theorem referenceUV_bareBlockEmbedding_exists {r q : ℕ} (S : Finset (Fin (r+q))) :
    ∃ (r' q' : ℕ) (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q),
      (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t) = S ∧
        r'+q' = S.card := by
  classical
  let b := finSumFinEquiv (m := r) (n := q)
  let C := (Finset.univ : Finset (Fin r)).filter (fun i => b (.inl i) ∈ S)
  let J := (Finset.univ : Finset (Fin q)).filter (fun i => b (.inr i) ∈ S)
  let ec := (Fintype.equivFin C).symm
  let ej := (Fintype.equivFin J).symm
  let e := ec.toEmbedding.trans (Function.Embedding.subtype (· ∈ C))
  let t := ej.toEmbedding.trans (Function.Embedding.subtype (· ∈ J))
  let b' := finSumFinEquiv (m := Fintype.card C) (n := Fintype.card J)
  let E := referenceUV_bareBlockEmbedding e t
  have hE (i : Fin (Fintype.card C + Fintype.card J)) :
      E (b' (b'.symm i)) = b ((e.sumMap t) (b'.symm i)) := by
    unfold E referenceUV_bareBlockEmbedding
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, b', Equiv.symm_apply_apply]
    rfl
  have hb' (j : Fin (Fintype.card C) ⊕ Fin (Fintype.card J)) :
      E (b' j) = b ((e.sumMap t) j) := by
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hE (b' j)
  have hset : (Finset.univ : Finset (Fin (Fintype.card C + Fintype.card J))).map E = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi
      obtain ⟨j, rfl⟩ := b'.surjective i'
      rw [hb']
      cases j with
      | inl j => exact (Finset.mem_filter.mp (ec j).property).2
      | inr j => exact (Finset.mem_filter.mp (ej j).property).2
    · intro hi
      obtain ⟨i', rfl⟩ := b.surjective i
      cases i' with
      | inl i' =>
        let a : C := ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        refine Finset.mem_map.mpr ⟨b' (.inl (ec.symm a)), Finset.mem_univ _, ?_⟩
        rw [hb']
        change b (.inl ((ec (ec.symm a)).val)) = _
        rw [Equiv.apply_symm_apply]
      | inr i' =>
        let a : J := ⟨i', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
        refine Finset.mem_map.mpr ⟨b' (.inr (ej.symm a)), Finset.mem_univ _, ?_⟩
        rw [hb']
        change b (.inr ((ej (ej.symm a)).val)) = _
        rw [Equiv.apply_symm_apply]
  refine ⟨_, _, e, t, hset, ?_⟩
  simpa using congrArg Finset.card hset

set_option backward.isDefEq.respectTransparency false in
/-- The logarithmic coefficient of a subset of the original labeled
vertices is the full-label logarithm of its own coupling and source
insertions on the same Fourier carrier. -/
theorem referenceUV_torusFormalLog_bareBlock_eq_fullLabel
    {r q r' q' d : ℕ} (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h N : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let B := referenceUV_bareBlockEmbedding e t
    let S := (Finset.univ : Finset (Fin (r'+q'))).map B
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let μ' := fun i : Fin (r'+q') => Measure.pi fun _ : ReferenceUVBareFinVertexSites r' q' i => m
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let Y := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v (χ ∘ t) (φ ∘ t) i z ∂μ' i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let HY := referenceUV_bareSpatialVertex_integrable_even (r := r') L hL M v hv
      (χ ∘ t) (φ ∘ t) (fun i => hφ (t i))
    coeff (referenceUV_labelIndex S)
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P
        X (fun i => (HX i).2))) =
    coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r'+q'))))
      (referenceUV_formalSourceLog (referenceUV_torusPartitionSeries L hL h N M P
        Y (fun i => (HY i).2))) := by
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
          referenceUV_bareSpatialDensityWord L hL M χ' j z ∂(Measure.pi fun _ => m)
    funext i
    obtain ⟨j, rfl⟩ := b'.surjective i
    change G (χ ∘ t) (φ ∘ t) (b'.symm (b' j)) =
      G χ φ (b.symm (b ((e.sumMap t) (b'.symm (b' j)))))
    simp only [Equiv.symm_apply_apply]
    cases j <;> rfl
  apply Subtype.ext
  rw [referenceUV_torusFormalLog_coeff_labels_eq_cumulant,
    referenceUV_torusFormalSourceLog_fullLabel_eq_cumulant, hXY]
  exact (referenceUV_gaussianCovarianceJointCumulant_equiv _
    (fun i : S => referenceUV_externalSubstitution P (X i))
    (fun i j => ((HX i).2.commute (X j)).map (referenceUV_externalSubstitution P)) E).symm

set_option backward.isDefEq.respectTransparency false in
/-- Read an occupied incoming block directly from its restored
projected coefficient measures. The factor removes precisely the
coupling and source polarizations of this block. -/
theorem referenceUV_torusFormalLog_bareBlock_coord_eq_restoredPairings
    {r q r' q' d : ℕ} [Nonempty (Fin (r'+q'))]
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q')
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => m
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let N := h+(n : ℤ)
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h N M P X (fun i => (HX i).2))
    let Q := fun (α : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M α.1 α.2 x)
    let T := fun (α : Fin u.card → Bool × Bool) => referenceUV_exteriorCoefficientTest u α Q (φ ∘ t)
    (∀ α, Measurable (T α)) → (∀ α, ∃ C : ℝ, ∀ y, ‖T α y‖ ≤ C) →
    ((r'.factorial : ℂ) * (q'.factorial : ℂ))⁻¹ *
      (monomialBasis d).coord u (coeff (referenceUV_labelIndex S) W : Algebra.even d) =
      ∑ α, ∫ᵛ y, T α y ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r') L hL v (χ ∘ t) α M h n j] := by
  intro S m μ X HX N W Q T hT hbound
  have hblock := referenceUV_torusFormalLog_bareBlock_eq_fullLabel e t L hL M h N v hv χ φ hφ P
  have hpair := referenceUV_torusShellStep_by_exteriorDegree_eq_restoredPairings (r := r')
    L hL M h h n v hv (χ ∘ t) (φ ∘ t) (fun i => hφ (t i)) u j P hT hbound
  let μ' := fun i : Fin (r'+q') =>
    Measure.pi fun _ : ReferenceUVBareFinVertexSites r' q' i => m
  let Y := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v (χ ∘ t) (φ ∘ t) i z ∂μ' i
  have HY := referenceUV_bareSpatialVertex_integrable_even (r := r') L hL M v hv
    (χ ∘ t) (φ ∘ t) (fun i => hφ (t i))
  have hs := referenceUV_torusFormalLog_fullLabel_shellStep_by_exteriorDegree
    L hL h h N M P Y (fun i => (HY i).2)
  dsimp only at hblock hpair hs
  exact (congrArg (fun z : Algebra.even d => ((r'.factorial : ℂ) * (q'.factorial : ℂ))⁻¹ *
    (monomialBasis d).coord u z.val) (hblock.trans hs.symm)).trans hpair

end TiltedIsing.Impl.RG
