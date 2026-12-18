-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3BBFIntegral
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopRestoredCoefficient
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellArea
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import TiltedIsing.Impl.RG.FirstTreesExternalWords
import all TiltedIsing.Impl.Reference.NativeUVInputC3RestoredCoefficient

/-! # Weighted variation of a balanced C.3 shell placement -/

public section

open MeasureTheory
open scoped ENNReal BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topCoefficient_finiteVariation
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (width : ℝ) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (χ : Fin q → Bool)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (nativeUVC3TopCoefficient L width hL hw top h M r χ α j).variation := by
  classical
  unfold nativeUVC3TopCoefficient referenceUV_symmetrizeCoefficient
  have hsum : IsFiniteMeasure
      (∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
        (p.sign : ℂ) •
          (nativeUVC3TopOrderedCoefficient (r := r) L hL (nativeUVTorusPotential L width hL hw)
            top h M (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).map
              (fun x => x ∘ p.sumCongr t)).variation := by
    apply finiteVariation_sum
    intro p _
    apply finiteVariation_sum
    intro t _
    have := nativeUVC3TopOrderedCoefficient_finiteVariation (r := r) L hL _ hv top h M
      (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)
    infer_instance
  infer_instance

private theorem placedCumulant_continuous
    {b d f : ℕ} {f' q' : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (E : Fin f → GeneratorSpace d) (read : Algebra d →ₗ[ℂ] ℂ) :
    let X (i : Fin b) := (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let D (x : ∀ i, X i) := read (gaussianCovarianceJointCumulant
      C
      (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    Continuous D := by
  classical
  intro X D
  let n := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let basis := Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*n))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
  let W (i : Fin b) (x : X i) := referenceUV_torusPlacedWord L hL M β κ E i x
  have hW (i : Fin b) (l : Finset (Fin (2*n + 2*d))) :
      Continuous (fun x => basis.coord l (W i x)) := by
    unfold W referenceUV_torusPlacedWord
    apply wedgeCoord_continuous
    intro a
    cases h : κ i a with
    | none =>
      simpa only [h, Option.elim_none, Function.comp_def] using
        ((referenceUV_positionFieldVector_continuous L hL M (β i a).1 (β i a).2).comp
          (continuous_apply (.inl a : Fin (f' i) ⊕ Fin (q' i)))).prodMk
          (continuous_const (y := (0 : GeneratorSpace d)))
    | some j =>
      simp only [h, Option.elim_some]
      exact continuous_const
  let G := read.compMultilinearMap (firstSourceCumulantMultilinear
    (externalCovarianceFunctional (d := d) C) (V := Fin b))
  have hD (x : ∀ i, X i) : D x = ∑ a : Fin b → Finset (Fin (2*n + 2*d)),
      (∏ i, basis.coord (a i) (W i (x i))) * G (fun i => basis (a i)) := by
    change read (gaussianCovarianceJointCumulant C _) = _
    rw [← firstSourceCumulantMultilinear_gaussian]
    change G (fun i => W i (x i)) = _
    conv_lhs => rw [← funext (fun i : Fin b => basis.sum_repr (W i (x i)))]
    simp only [G.map_sum, G.map_smul_univ, smul_eq_mul, Module.Basis.coord_apply]
  rw [funext hD]
  exact continuous_finsetSum _ fun a _ =>
    (continuous_finsetProd _ fun i _ => (hW i (a i)).comp (continuous_apply i)).mul continuous_const

/-- The C.3 shell BBF estimate on any finite family of pinned coefficients.
Cutoff differences can occupy any of the input positions. -/
theorem nativeUVC3ShellMixedPlacement_steinerVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (q' f' : Fin (s+1) → ℕ)
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let μ := fun i => referenceUV_restoreCoefficient L (K i)
    let D := fun (x : ∀ i, X i) =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1))
          (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i).variation) *
          ((volume : Measure (ReferenceUVSquareTorus L)) Set.univ * η^s)) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  classical
  intro role m A E X μ D keep ν
  let T := ReferenceUVSquareTorus L
  let I : Fin (s+1) → Type := fun i => Fin (f' i) ⊕ Fin (q' i)
  let R := fun (p : (Fin (s+1) → T) × (∀ i, X i)) i =>
    referenceUV_restoreLift L (p.1 i,p.2 i)
  let slot := (jetKernelOneStepInputEnum f').symm ∘ firstTreeBalancedRoleEnum role hc
  let B := fun k : Fin m =>
    slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.castAdd m k))
  let W := fun k : Fin m =>
    slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd m k))
  let F := fun k : Fin (firstTreeRoleCount role .external) =>
    let z := slot (Fin.natAdd (m+m) k)
    (κ z.1 z.2).elim 0 E
  let K0 : Fin f ⊕ Fin q → Σ i, I i :=
    Sum.elim (fun z => ⟨(e z).1, .inl (e z).2.val⟩) (fun z => ⟨(t z).1, .inr (t z).2⟩)
  let B0 : Fin m → Σ i, I i := fun k => ⟨(B k).1, .inl (B k).2⟩
  let W0 : Fin m → Σ i, I i := fun k => ⟨(W k).1, .inl (W k).2⟩
  have hD : Continuous D := placedCumulant_continuous L hL (M+1)
    (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1)) β κ E ((monomialBasis d).coord u)
  have hH :
      (∫⁻ y, referenceUV_torusSteinerWeight L δ y
        ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∫⁻ p, ‖D (R p)‖ₑ * referenceUV_torusSteinerWeight L δ (referenceUV_wrapReanchor L a (keep (R p))) ∂
        (Measure.pi (fun _ : Fin (s+1) => (volume : Measure T))).prod
          (Measure.pi (fun i => (K i).variation)) := by
    unfold ν
    exact referenceUV_torusRestoreProduct_weightedVariation_le L K D hD keep
      (referenceUV_torusRetainedSlots_measurable _ e t) a _
      (referenceUV_torusSteinerWeight_measurable L δ)
  refine hH.trans ?_
  have hr (x : ∀ i, X i) : D x = gaussianMarkedTreeCoefficient A id id F
      (nativeUVC3ShellOccurrenceCovariance L hL h (M+1)
        (fun k => (β (B k).1 (B k).2).1) (fun k => (β (W k).1 (W k).2).1)
        (fun k => x (B k).1 (.inl (B k).2)) (fun k => x (W k).1 (.inl (W k).2))) u :=
    nativeUVC3ShellPlacedCumulant_eq_markedTree_of_balanced L hL (M+1) h β κ E heven hc x u
  have hk (x : ∀ i, X i) : keep x = fun z => x (K0 z).1 (K0 z).2 := by
    funext z
    cases z <;> rfl
  have hbbf := nativeUVC3ShellBBF_integral_le L hL hL₁ (M+1) h (by positivity) (by omega) δ hδ (K0 a).1
    B0 W0 (fun k => (β (B k).1 (B k).2).1) (fun k => (β (W k).1 (W k).2).1)
    A rfl rfl F u K0 (fun i => (K i).variation) η hη
  refine le_trans ?_ (hbbf.trans ?_)
  · apply lintegral_mono
    intro p
    change ‖D (R p)‖ₑ * referenceUV_torusSteinerWeight L δ
      (referenceUV_wrapReanchor L a (keep (R p))) ≤ _
    rw [referenceUV_torusSteinerWeight_wrap, hr, hk]
    exact le_of_eq (mul_comm _ _)
  refine Finset.sum_le_sum fun S hS => Finset.sum_le_sum fun H hH' => ?_
  have hF (k : Fin (firstTreeRoleCount role .external)) : ∃ l, F k = E l := by
    let z := slot (Fin.natAdd (m+m) k)
    have hr := firstTreeBalancedRoleEnum_external role hc k
    change (match κ z.1 z.2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β z.1 z.2).2 then .fastBlack else .fastWhite) = .external at hr
    cases hd : κ z.1 z.2 with
    | none =>
      simp only [hd] at hr
      split at hr <;> contradiction
    | some l => exact ⟨l, by simp [F, z, hd]⟩
  choose c hc using hF
  have heF : F = (Pi.basisFun ℂ (Fin (2*d))) ∘ (b ∘ c) := funext hc
  have hnorm : ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ _ F)‖ ≤ 1 := by
    rw [heF]
    exact (firstTreeExternalBasisWord_coord_norm (b ∘ c) u).trans (by split <;> norm_num)
  gcongr
  exact mul_le_of_le_one_right (by positivity) hnorm

/-- The weighted variation of a balanced contribution is bounded by
the pinned masses of its actual incoming coefficients, the compatible
history count, and the shell's Gram and weighted line masses. -/
theorem nativeUVC3TopShellPlacement_steinerVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M) (top : NativeUVC3TopDilation)
    (width : ℝ) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (r' q' f' : Fin (s+1) → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let v := nativeUVTorusPotential L width hL hw
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let μ := fun i => nativeUVC3TopFullCoefficient (r := r' i) L hL v top h M (χ i) (β i) (j i)
    let K := fun i => nativeUVC3TopCoefficient L width hL hw top h M (r' i) (χ i) (β i) (j i)
    let D := fun (x : ∀ i, X i) =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1))
          (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i).variation) *
          ((volume : Measure (ReferenceUVSquareTorus L)) Set.univ * η^s)) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  intro v role m A E X μ K D keep ν
  have (i : Fin (s+1)) : IsFiniteMeasure (K i).variation :=
    topCoefficient_finiteVariation L hL width hw hv top h M (χ i) (β i) (j i)
  have hμ : μ = fun i => referenceUV_restoreCoefficient L (K i) := by
    funext i
    exact nativeUVC3TopFullCoefficient_eq_restoreCoefficient L hL width hw hv top h M (χ i) (β i) (j i)
  have hν : ν = ((referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient L (K i))).withDensity D
        (ContinuousLinearMap.mul ℝ ℂ)).map keep :=
    congrArg (fun C => ((referenceUV_coefficientProduct C).withDensity D
      (ContinuousLinearMap.mul ℝ ℂ)).map keep) hμ
  rw [hν]
  exact nativeUVC3ShellMixedPlacement_steinerVariation_le L hL hL₁ M h hM q' f'
    K β κ e t u b a heven hc δ hδ η hη

/-- The difference of two balanced C.3 shell placements has one signed
difference in the incoming blocks, with the same shell covariance and
the same exterior coefficient in every term. -/
theorem nativeUVC3ShellPlacementDifference_steinerVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (q' f' : Fin (s+1) → ℕ) [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let D (x : ∀ i, X i) := (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1))
      (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let P (V : ∀ i, VectorMeasure (X i) ℂ) :=
      ((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (V i))).withDensity
        D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    let W (i j : Fin (s+1)) := if j = i then K j - J j else if j < i then K j else J j
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y
      ∂(referenceUV_wrappedCoefficientReanchor L a (P K - P J)).variation) ≤
      ∑ i : Fin (s+1), ∑ S ∈ wickSpanningTrees,
        ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
          ((∏ j, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(W i j).variation) *
            ((volume : Measure (ReferenceUVSquareTorus L)) Set.univ * η^s)) *
            ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  classical
  intro role m A E X D keep P W
  have hD : Continuous D := placedCumulant_continuous L hL (M+1)
    (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1)) β κ E ((monomialBasis d).coord u)
  have hTel : P K - P J = ∑ i, P (W i) :=
    referenceUV_torusRestoreWeightedPushforward_sub_eq_sum L K J D hD keep
  rw [hTel, map_sum]
  refine (referenceUV_weightedVariation_finsetSum_le _ _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  have (j : Fin (s+1)) : IsFiniteMeasure (W i j).variation := by
    unfold W
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  exact nativeUVC3ShellMixedPlacement_steinerVariation_le (s := s) L hL hL₁ M h hM
    q' f' (W i) β κ e t u b a heven hc δ hδ η hη

/-- Dividing by the Haar area leaves a pinned C.3 placement bound
with one weighted line mass per tree edge. -/
theorem nativeUVC3ShellMixedPlacement_pinnedVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (q' f' : Fin (s+1) → ℕ)
    [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let μ := fun i => referenceUV_restoreCoefficient L (K i)
    let D := fun (x : ∀ i, X i) =>
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1))
          (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let ν := ((referenceUV_coefficientProduct μ).withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y ∂(((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L a ν).variation) ≤
      ∑ S ∈ wickSpanningTrees, ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
        ((∏ i, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i).variation) *
          η^s) *
          ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  intro role m A E X μ D keep ν
  apply referenceUV_weightedVariation_pinned_le L hL
  refine (nativeUVC3ShellMixedPlacement_steinerVariation_le L hL hL₁ M h hM q' f'
    K β κ e t u b a heven hc δ hδ η hη).trans_eq ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun H _ => ?_
  ac_rfl

/-- The pinned cutoff difference pays exactly one differenced incoming
block. The free Haar translation is cancelled by the pinning factor. -/
theorem nativeUVC3ShellPlacementDifference_pinnedVariation_le
    {s d f q : ℕ} [Nonempty (Fin f ⊕ Fin q)]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M h : ℕ) (hM : h ≤ M)
    (q' f' : Fin (s+1) → ℕ) [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (K J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation]
    (β : ∀ i, Fin (f' i) → Bool × Bool)
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (u : Finset (Fin (2*d))) (b : Fin f → Fin (2*d)) (a : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (δ : ℝ) (hδ : 0 ≤ δ) (η : ℝ≥0∞)
    (hη : ∀ ω, (∫⁻ z, nativeUVC3TorusShellEdgeMass L hL (M+1) h ω δ z ∂volume) ≤ η) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f')
      (firstTreeBalancedRoleEnum role hc)
    let E := (Pi.basisFun ℂ (Fin (2*d))) ∘ b
    let X := fun i => (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ
    let D (x : ∀ i, X i) := (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance L hL ((h : ℤ)-1) h (M+1))
      (fun i => referenceUV_torusPlacedWord L hL (M+1) β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let P (V : ∀ i, VectorMeasure (X i) ℂ) :=
      ((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (V i))).withDensity
        D (ContinuousLinearMap.mul ℝ ℂ)).map keep
    let W (i j : Fin (s+1)) := if j = i then K j - J j else if j < i then K j else J j
    (∫⁻ y, referenceUV_torusSteinerWeight L δ y
      ∂(((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L a (P K - P J)).variation) ≤
      ∑ i : Fin (s+1), ∑ S ∈ wickSpanningTrees,
        ∑ _ ∈ compatibleContractionHistories S.toList A.blackVertex A.whiteVertex,
          ((∏ j, ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(W i j).variation) *
            η^s) *
            ENNReal.ofReal ((1000 * (2 : ℝ)^h)^(m-s)) := by
  intro role m A E X D keep P W
  apply referenceUV_weightedVariation_pinned_le L hL
  refine (nativeUVC3ShellPlacementDifference_steinerVariation_le L hL hL₁ M h hM
    q' f' K J β κ e t u b a heven hc δ hδ η hη).trans_eq ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun T _ =>
    Finset.sum_congr rfl fun H _ => ?_
  ac_rfl

end TiltedIsing.Impl.Reference
