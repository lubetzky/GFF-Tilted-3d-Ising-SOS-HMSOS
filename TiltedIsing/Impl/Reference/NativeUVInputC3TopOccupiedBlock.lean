-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedBlocks
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopShellPlacement
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedBlocks
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVTorusShellContraction
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVTorusSourceRelabeling
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Occupied-block contraction of the transported Appendix C.3 band -/

@[expose] public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topFullCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j).variation := by
  unfold nativeUVC3TopFullCoefficient referenceUV_symmetrizeCoefficient
  have hp (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :
      IsFiniteMeasure (((p.sign : ℂ) •
        (nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M (χ ∘ t.symm) (α ∘ p.symm)
          ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t)).variation) := by
    have := topFullOrderedCoefficient_finiteVariation L hL v hv top h M (χ ∘ t.symm) (α ∘ p.symm)
      ((p.sumCongr t) j) (r := r)
    infer_instance
  have (p : Equiv.Perm (Fin f)) : IsFiniteMeasure ((∑ t : Equiv.Perm (Fin q), (p.sign : ℂ) •
      (nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M (χ ∘ t.symm) (α ∘ p.symm)
        ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t))).variation :=
    finiteVariation_sum _ _ (fun t _ => hp p t)
  have := finiteVariation_sum (Finset.univ : Finset (Equiv.Perm (Fin f)))
    (fun p => ∑ t : Equiv.Perm (Fin q), (p.sign : ℂ) •
      (nativeUVC3TopFullOrderedCoefficient (r := r) L hL v top h M (χ ∘ t.symm) (α ∘ p.symm)
        ((p.sumCongr t) j)).map (fun x => x ∘ p.sumCongr t)) (fun p _ => inferInstance)
  infer_instance

/-- The spatial shell contraction for one compatible family of
polarized blocks. The fermion letters are matched before taking
the sum of pushforwards, so the measure is independent of the probes
used to test it. The product of the incoming factorials restores
polarization and the outgoing factorials undo it. -/
noncomputable def nativeUVC3TopShellBlockContraction
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let b := Fintype.card S
  let ι : Fin b ≃ S := (Fintype.equivFin S).symm
  let R (i : Fin b) := layout.couplingOrder (ι i)
  let Q (i : Fin b) := layout.sourceOrder (ι i)
  let F (i : Fin b) := (ι i).val.2.val
  let T : Fin q ≃ Σ i : Fin b, Fin (Q i) :=
    layout.sourceSlots.trans ((Equiv.sigmaCongrLeft ι).symm)
  let χ' (i : Fin b) := χ ∘ layout.sourceLabels (ι i)
  let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
  let factorialWeight := (∏ i, ((R i).factorial : ℝ) * ((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ) * (q.factorial : ℝ) * (u.card.factorial : ℝ))
  exact if hocc : ∀ i, 0 < F i + Q i ∧ Even (F i) then
    factorialWeight • ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ κ : ∀ i, Fin (F i) → Option (Fin u.card),
        if hκ : referenceUV_hasUniquePlacementLabels κ then
          let e := referenceUV_placedSlotEquiv κ hκ
          if ∀ a, α a = β (e a).1 (e a).2.val then
            let j (i : Fin b) : Fin (F i) ⊕ Fin (Q i) := finSumFinEquiv.symm ⟨0, (hocc i).1⟩
            let τ := referenceUV_coefficientProduct (fun i =>
              nativeUVC3TopFullCoefficient (r := R i) L hL v top k M (χ' i) (β i) (j i))
            let D := fun (x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ) =>
              (monomialBasis d).coord u (gaussianCovarianceJointCumulant
                (-nativeUVC3BandCovariance L hL h k ambient)
                (fun i => referenceUV_torusPlacedWord L hL ambient β κ E i (x i)))
            (τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
              (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e T)
          else 0
        else 0
  else 0

/-- At fixed order the connected spatial shell measure is a finite
sum over all disjoint occupied families. The bare order bounds the
exterior degrees, independently of the ambient Fourier space. -/
noncomputable def nativeUVC3TopConnectedShellContraction
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ := by
  classical
  let I := ReferenceUVIncomingBlock (Fin (r+q)) (2*(r+q))
  let A := (Finset.univ : Finset I).powerset.filter (fun S =>
    referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))) =
      referenceUV_blockIndex referenceUV_incomingBlockIndex (referenceUV_labelIndex S))
  exact ∑ S ∈ A.attach, nativeUVC3TopShellBlockContraction L hL top M ambient h k v S.val
    (referenceUV_incomingBlockEnumeration S.val (Finset.mem_filter.mp S.property).2) χ u α

/-- On the common Fourier carrier, the substituted incoming polynomial
is the sum of the pairings of its signed restored measures with the
substituted position words. -/
theorem nativeUVC3TopIncomingBlock_substitution_eq_pairedWords_of_boundedTests
    {r q r' q' f d : ℕ} [Nonempty (Fin (r'+q'))] (hf : Even f)
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (j : Fin f ⊕ Fin q')
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ] GeneratorSpace d)
    {J : Type*} [Fintype J] (b : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) d)) :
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
    let B := fun (β : Fin f → Bool × Bool) (y : (Fin f ⊕ Fin q') → ℝ × ℝ) =>
      (∏ i, φ (t i) (y (.inr i))) •
        ExteriorAlgebra.ιMulti ℂ f (fun i => (Q (β i) (y (.inl i)), P (Q (β i) (y (.inl i)))))
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    referenceUV_externalSubstitution P
      (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val =
      (((r'.factorial : ℂ) * (q'.factorial : ℂ))) •
        ∑ β : Fin f → Bool × Bool, ∑ l : J,
          (∫ᵛ y, b.coord l (B β y) ∂[ContinuousLinearMap.mul ℝ ℂ;
            nativeUVC3TopFullCoefficient (r := r') L hL v top h M (χ ∘ t) β j]) • b l := by
  classical
  intro m S cell μ X HX W Q T B hT hb
  have hW := nativeUVC3TopFormalLog_bareBlock_degree_eq_wordPairings_of_boundedTests hf e t L hL top h M ambient hh hambient
    v hv χ φ hφ j hT hb
  dsimp only at hW
  change (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val = _ at hW
  rw [hW, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro β _
  let η := nativeUVC3TopFullCoefficient (r := r') L hL v top h M (χ ∘ t) β j
  let F := referenceUV_externalSubstitution P
  let A (y : (Fin f ⊕ Fin q') → ℝ × ℝ) :=
    (∏ i, φ (t i) (y (.inr i))) •
      ExteriorAlgebra.ιMulti ℂ f (fun i => Q (β i) (y (.inl i)))
  have hA (u : Finset (Fin (2*m))) : (fun y => (monomialBasis m).coord u (A y)) = T u β := by
    funext y
    simp only [A, map_smul, smul_eq_mul]
    rfl
  have : IsFiniteMeasure η.variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M (χ ∘ t) β j
  have hi (u : Finset (Fin (2*m))) : η.Integrable (fun y => (monomialBasis m).coord u (A y)) := by
    obtain ⟨K, hK⟩ := hb u β
    rw [hA]
    exact Integrable.of_bound (hT u β).aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  have hB (y) : F (A y) = B β y := by
    simp only [A, F, B, map_smul, referenceUV_externalSubstitution, ExteriorAlgebra.map_apply_ιMulti]
    apply congrArg (fun z : Fin f → GeneratorSpace m × GeneratorSpace d =>
      (∏ i, φ (t i) (y (.inr i))) • ExteriorAlgebra.ιMulti ℂ f z)
    funext i
    simp [Function.comp_def]
  have he := referenceUV_basisPairing_map η (monomialBasis m) b F.toLinearMap A hi
  simpa only [hA, AlgHom.toLinearMap_apply, hB] using he

/-- The shell cumulant of a family of occupied blocks is multilinear
in their restored words, in any finite enumeration of the blocks.
The product of incoming factorials is independent of the word choices. -/
theorem nativeUVC3TopIncomingBlockCumulant_reindex_eq_sum_pairedWords_of_boundedTests
    {r q d D : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ)
    (hk : k ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (S : I → ReferenceUVIncomingBlock (Fin (r+q)) D)
    (r' q' : I → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    (e : ∀ i, Fin (r' i) ↪ Fin r) (t : ∀ i, Fin (q' i) ↪ Fin q)
    (hS : ∀ i : I, (Finset.univ : Finset (Fin (r' i+q' i))).map
      (referenceUV_bareBlockEmbedding (e i) (t i)) = (S i).1.val)
    (hf : ∀ i : I, Even (S i).2.val)
    (j : ∀ i : I, Fin (S i).2.val ⊕ Fin (q' i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ] GeneratorSpace d)
    {J : Type*} [Fintype J] (b : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) d)) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top k M ambient) LinearMap.id)
        (fun i => ⟨X i,(HX i).2⟩))
    let A := fun i : I => referenceUV_evenExteriorDegree
      (coeff (referenceUV_incomingBlockIndex (S i)) W) (S i).2.val
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL ambient a.1 a.2 x
    let T := fun (i : I) (u : Finset (Fin (2*m))) (β : Fin (S i).2.val → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u β Q (φ ∘ t i)
    let B := fun (i : I) (β : Fin (S i).2.val → Bool × Bool)
      (y : (Fin (S i).2.val ⊕ Fin (q' i)) → ℝ × ℝ) =>
      (∏ a, φ (t i a) (y (.inr a))) •
        ExteriorAlgebra.ιMulti ℂ (S i).2.val (fun a =>
          (Q (β a) (y (.inl a)), P (Q (β a) (y (.inl a)))))
    let W' := fun i β => ∑ l : J,
      (∫ᵛ y, b.coord l (B i β y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        nativeUVC3TopFullCoefficient (r := r' i) L hL v top k M (χ ∘ t i) β (j i)]) • b l
    let C := -nativeUVC3BandCovariance L hL h k ambient
    (∀ i u β, Measurable (T i u β)) → (∀ i u β, ∃ K : ℝ, ∀ y, ‖T i u β y‖ ≤ K) →
    gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (A i).val) =
      (∏ i, ((r' i).factorial : ℂ) * ((q' i).factorial : ℂ)) •
        ∑ β : ∀ i : I, Fin (S i).2.val → Bool × Bool,
          gaussianCovarianceJointCumulant C (fun i => W' i (β i)) := by
  classical
  intro m cell μ X HX W A Q T B W' C hT hbound
  have hA (i : I) : referenceUV_externalSubstitution P (A i).val =
      (((r' i).factorial : ℂ) * ((q' i).factorial : ℂ)) • ∑ β, W' i β := by
    have hi := nativeUVC3TopIncomingBlock_substitution_eq_pairedWords_of_boundedTests (hf i)
      (e i) (t i) L hL top k M ambient hk hambient v hv χ φ hφ (j i) P b (hT i) (hbound i)
    dsimp only at hi
    rw [hS i] at hi
    exact hi
  simp_rw [hA, ← firstSourceCumulantMultilinear_gaussian]
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum]

/-- For an even family with a surviving slot in each incoming block,
the tested spatial shell contraction reads its formal cumulant with
the outgoing coupling, source and fermion factorials. -/
theorem nativeUVC3TopShellBlockContraction_pair_fourier_of_occupied
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ)
    (hk : k ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B)) [LinearOrder S]
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (ho : ∀ i : S, 0 < i.val.2.val + layout.sourceOrder i ∧ Even i.val.2.val)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool)
    (p : Fin u.card → ReferenceDensityRetainedMode L hL ambient)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ a, Continuous (φ a)) (bφ : ∀ a y, ‖φ a y‖ ≤ 1)
    {J : Type*} [Fintype J] (basis : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) d)) :
    let E := fun a => (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    let P := referenceUV_fourierTestMap L hL ambient α p E
    let ψ := fun a y => Complex.exp
      (referenceDensityTorusRawFourierPhase L (p a).val (if (α a).2 then y else -y))
    let g := fun y : (Fin u.card ⊕ Fin q) → ℝ × ℝ =>
      (∏ a, ψ a (y (.inl a))) * ∏ a, φ a (y (.inr a))
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top k M ambient) LinearMap.id)
        (fun i => ⟨X i,(HX i).2⟩))
    let A := fun i : S => referenceUV_evenExteriorDegree
      (coeff (referenceUV_incomingBlockIndex i.val) W) i.val.2.val
    let C := -nativeUVC3BandCovariance L hL h k ambient
    ((r.factorial : ℂ) * (q.factorial : ℂ) * (u.card.factorial : ℂ)) *
        (∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ;
          nativeUVC3TopShellBlockContraction L hL top M ambient h k v S layout χ u α]) =
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
        (fun i : S => referenceUV_externalSubstitution P (A i).val)) := by
  classical
  intro E P ψ g cell μ X HX W A C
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
  let η := fun (β : Words) i => nativeUVC3TopFullCoefficient (r := R i) L hL v top k M (χ' i) (β i) (j i)
  have hηfin (β : Words) (i : Fin b) : IsFiniteMeasure (η β i).variation :=
    topFullCoefficient_finiteVariation L hL v hv top k M (χ' i) (β i) (j i)
  have hηcell (β : Words) (i : Fin b) :
      ∀ᵐ y ∂(η β i).variation, ∀ l, y l ∈ Metric.closedBall 0 (L/2) :=
    (nativeUVC3TopFullCoefficient_ae_central L hL v hv (χ' i) (β i) top k M (j i)).mono
      fun y hy l => hy l ▸ referenceUV_squareCellLift_mem_closedBall L _
  let τ (β : Words) := referenceUV_coefficientProduct (η β)
  let read := (monomialBasis d).coord u
  let D (β : Words) (κ : Placements) (x : ∀ i, Y i) :=
    read (gaussianCovarianceJointCumulant C (fun i => referenceUV_torusPlacedWord L hL ambient β κ E i (x i)))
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
  have hν : nativeUVC3TopShellBlockContraction L hL top M ambient h k v S layout χ u α =
      w • ∑ β : Words, ∑ κ : Placements, ν β κ := by
    unfold nativeUVC3TopShellBlockContraction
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
    have (i : Fin b) : IsFiniteMeasure (η β i).variation := hηfin β i
    unfold ν
    split
    · dsimp only
      split
      · have hD : (τ β).Integrable (D β κ) :=
          (uvShellPlacement_integrable_of_cell L hL ambient Q F C (η β) (hηfin β) (hηcell β) β κ E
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
  let Qp (a : Bool × Bool) := referenceUV_positionFieldVector L hL ambient a.1 a.2
  let BY (β : Words) (i : Fin b) (y : Y i) :=
    (∏ a : Fin (Q i), φ (Ls i a) (y (.inr a))) •
      ExteriorAlgebra.ιMulti ℂ (F i) (fun l => (Qp (β i l) (y (.inl l)), P (Qp (β i l) (y (.inl l)))))
  let U (β : Words) i := ∑ l : J,
    (∫ᵛ y, basis.coord l (BY β i y) ∂[ContinuousLinearMap.mul ℝ ℂ; η β i]) • basis l
  have hread (β : Words) : (∑ κ : Placements,
      ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; ν β κ]) =
      read (gaussianCovarianceJointCumulant C (U β)) := by
    have hrc := nativeUVShellWord_pair_fourier_eq_placements_of_cell L hL ambient Q F C (η β) (hηfin β) (hηcell β) β T u α p φ (fun a => (hφ a).measurable) bφ basis
    dsimp only at hrc
    let pair (δ : VectorMeasure ((Fin u.card ⊕ Fin q) → ℝ × ℝ) ℂ) :=
      ∫ᵛ y, g y ∂[ContinuousLinearMap.mul ℝ ℂ; δ]
    have hzero : pair 0 = 0 :=
      VectorMeasure.integral_zero_vectorMeasure
    change (∑ κ : Placements, pair (ν β κ)) = _
    simp only [ν, apply_dite, apply_ite, hzero]
    simpa only [pair, U, BY, η, χ', C, E, P, ψ, g, D, τ, read, Qp, Y, Placements, hT] using hrc.symm
  have htests (i : Fin b) (z : Finset (Fin (2 *
      Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)))) (β : Fin (F i) → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded z β Qp
      (fun a => referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
      (fun a => referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2)
      (φ ∘ Ls i) (fun a => (hφ (Ls i a)).measurable) (fun a => bφ (Ls i a))
  have hr := nativeUVC3TopIncomingBlockCumulant_reindex_eq_sum_pairedWords_of_boundedTests
    L hL top M ambient h k hk hambient v hv χ φ hφ (fun i => (ι i).val) R Q Lc Ls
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

end TiltedIsing.Impl.Reference
