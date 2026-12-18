-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryPair
public import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import all TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryPair
import TiltedIsing.Impl.RG.ReferencePlanarTestedVariation
import Mathlib.Tactic

/-! # Summing the common-input error of a placed square-torus shell -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem torusSteinerWeight_reindex {I J : Type*} [Fintype I] [Fintype J]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (p : I ≃ J) (x : J → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (x ∘ p) = referenceUV_torusSteinerWeight L κ x := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  congr 2
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨p i, hi⟩, fun ⟨i, hi⟩ => ⟨p.symm i, by simpa only [p.apply_symm_apply]⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A balanced actual placed cumulant tested on the output chart splits
into pinned BBF history pairings. A single common Haar area remains
before the normalization of the shell increment. The retained-slot order
is supplied explicitly so it can be held fixed along a sequence of tori. -/
theorem referencePlanar_placedShell_pair_eq_area_mul_pinnedHistories_of_externalOrder
    {r d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (N : ℕ)
    (f' q' : Fin (r+1) → ℕ)
    (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (hμ : ∀ i, ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F) (K : ℝ) (hK : ∀ x, ‖F x‖ ≤ K)
    (root : Fin (r+1)) :
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let b (i : Fin m) := pick (Fin.castAdd n (Fin.castAdd m i))
    let w (i : Fin m) := pick (Fin.castAdd n (Fin.natAdd m i))
    let χ (i : Fin m) := (β (b i).1 (b i).2).1
    let ψ (i : Fin m) := (β (w i).1 (w i).2).1
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    let D (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance L hL h (h + (N : ℤ)) M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let B := ContinuousLinearMap.mul ℝ ℂ
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))
    let ν := (τ.withDensity D B).map keep
    let T := ReferenceUVSquareTorus L
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
      let p' := p.sumCongr (Equiv.refl (Fin q))
      (∫ᵛ y, F y ∂[B; referenceUV_wrappedCoefficientReanchor L j ν]) =
        (L : ℂ)^2 * ∑ S ∈ wickSpanningTrees, ∑ H ∈
          compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ∫ᵛ x, (∫ z, referencePlanar_torusHistoryTest a E' u S H L hL M h N χ ψ
            f' q' pick t (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i k => x i k + Z z i)
            ∂Measure.pi (fun _ : I => (volume : Measure T))) ∂[B; referenceUV_coefficientProduct μ] := by
  classical
  intro role m n σ pick a b w χ ψ E' D W keep B τ ν T I Z
  intro p hp p'
  let F' (y : (Fin n ⊕ Fin q) → ℝ × ℝ) := F (y ∘ p'.symm)
  have hF' : Measurable F' := hF.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hK' : ∀ y, ‖F' y‖ ≤ K := fun y => hK _
  have (i : Fin (r+1)) : IsFiniteMeasure (W i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ i) (μ i))
  have (i : Fin (r+1)) : IsFiniteMeasure (referenceUV_restoreCoefficient L (W i)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le L (W i))
  have : IsFiniteMeasure τ.variation := referenceUV_coefficientProduct_finite _
  have hD : τ.Integrable D :=
    referenceUV_torusRestoreProduct_integrable L W D
      (referenceUV_torusPlacedCumulant_continuous L hL M h _ β κ E ((monomialBasis d).coord u))
  change (∫ᵛ y, F y ∂[B; referenceUV_wrappedCoefficientReanchor L j ν]) = _
  rw [wrappedWeightedPair L j τ D hD keep (referenceUV_torusRetainedSlots_measurable _ e t) F hF K hK]
  let G (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    referencePlanar_torusHistoryTest a E' u S H L hL M h N χ ψ f' q' pick t (p'.symm j) F'
  let histories (S : Finset (ForestPair (Fin (r+1)))) :=
    compatibleContractionHistories S.toList a.blackVertex a.whiteVertex
  have hsum (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :
      (referenceUV_liftSign (referenceUV_wrapImages L j (keep x)) *
        F (referenceUV_wrapReanchor L j (keep x))) * D x =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ histories S, G S H x := by
    have hDx : D x = gaussianMarkedTreeCoefficient a id id E'
        (referenceUV_torusOccurrenceCovariance L hL M h N χ ψ
          (fun i => x (b i).1 (.inl (b i).2)) (fun i => x (w i).1 (.inl (w i).2))) u :=
      referenceUV_torusPlacedCumulant_eq_markedTree_of_balanced L hL M h N β κ E heven hc x u
    let out : (Fin n ⊕ Fin q) → ℝ × ℝ :=
      Sum.elim (fun i => x (pick (Fin.natAdd (m+m) i)).1 (.inl (pick (Fin.natAdd (m+m) i)).2))
        (fun i => x (t i).1 (.inr (t i).2))
    have hout : out = keep x ∘ p' := by
      funext i
      cases i with
      | inl i =>
        change x (pick (Fin.natAdd (m+m) i)).1 (.inl (pick (Fin.natAdd (m+m) i)).2) =
          x (e (p i)).1 (.inl (e (p i)).2.val)
        rw [hp i]
      | inr i => rfl
    have hs := referencePlanar_wrapTest_congr_fermions L p j (keep x) F
    change (referenceUV_liftSign (referenceUV_wrapImages L (p'.symm j) (keep x ∘ p')) *
      F' (referenceUV_wrapReanchor L (p'.symm j) (keep x ∘ p'))) = _ at hs
    rw [← hout] at hs
    rw [← hs, hDx]
    simp only [gaussianMarkedTreeCoefficient, Finset.mul_sum]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun H _ => rfl
  have hi S (hS : S ∈ wickSpanningTrees) (H : ContractionHistory m S.toList.length) :
      τ.Integrable (G S H) := by
    obtain ⟨hG, C, hC⟩ := referencePlanar_torusHistoryTest_measurable_bounded a E' u S H
      L hL M h N χ ψ f' q' pick t (p'.symm j) F' hS hL₁ hF' K hK'
    exact Integrable.of_bound hG.aestronglyMeasurable C (Filter.Eventually.of_forall hC)
  simp_rw [hsum]
  rw [VectorMeasure.integral_finsetSum (f := fun S x => ∑ H ∈ histories S, G S H x)
    wickSpanningTrees (fun S hS => VectorMeasure.Integrable.fun_finsetSum _ (fun H _ => hi S hS H))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [VectorMeasure.integral_finsetSum _ (fun H _ => hi S hS H), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro H _
  exact referencePlanar_restoredHistory_pair_eq_area_mul_pinned a E' u S H L hL M h N χ ψ
    f' q' pick t (p'.symm j) F' hS hL₁ (fun _ => rfl)
    (referencePlanar_placedHistory_external_even β κ hc heven)
    (firstTreeOccurrenceRelabel_even _ _ (fun i => by
      simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using heven i))
    hF' K hK' root j₀ μ hμ

/-- For a balanced placement with common pinned inputs, the actual torus
pairing divided by its Haar area differs from the planar history sum by
at most the sum of the three per-history errors. At each input the
Steiner exponent pays the residual winding charge once. -/
theorem referencePlanar_placedShell_pair_sub_planarHistories_le
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C₁ B₁ c₁ B C₂ K₂ B₂ c₂ C₃ B₃ c₃ κ₀ : ℝ,
      0 < C₁ ∧ 0 < B₁ ∧ 0 < c₁ ∧ 0 < B ∧
      0 < C₂ ∧ 0 < K₂ ∧ 0 < B₂ ∧ 0 < c₂ ∧ 0 < C₃ ∧ 0 < B₃ ∧ 0 < c₃ ∧ 0 < κ₀ ∧
    ∀ {r d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) [Fact (0 < (2 : ℝ)^h * L)],
    h ≤ M → cstar ≤ L * (2 : ℝ)^h →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ κ₀ →
    ∀ (f' q' : Fin (r+1) → ℕ) [∀ i, Nonempty (Fin (f' i) ⊕ Fin (q' i))]
    (μ : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (μ i).variation]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (_hμ : ∀ i, ∀ᵐ x ∂(μ i).variation, x (j₀ i) = 0)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (_heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (_hF : Measurable F) (K : ℝ), 0 ≤ K →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K *
      referenceUV_torusSteinerWeight ((2 : ℝ)^h * L) δ (fun i => (2 : ℝ)^h • x i)) →
    ∀ (degree : ℕ) (root : Fin (r+1)),
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let b (i : Fin m) := pick (Fin.castAdd n (Fin.castAdd m i))
    let w (i : Fin m) := pick (Fin.castAdd n (Fin.natAdd m i))
    let χ (i : Fin m) := (β (b i).1 (b i).2).1
    let ψ (i : Fin m) := (β (w i).1 (w i).2).1
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    let D (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance L hL (h-1) h M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let W := fun i => referenceUV_wrappedCoefficientReanchor L (j₀ i) (μ i)
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let B₀ := ContinuousLinearMap.mul ℝ ℂ
    let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L (W i))
    let ν := (τ.withDensity D B₀).map keep
    let _T := ReferenceUVSquareTorus L
    let I := {i : Fin (r+1) // i ≠ root}
    let s := (2 : ℝ)^h
    let m₀ := m-r
    let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖
    let mass (i : Fin (r+1)) := ∫⁻ x, referencePlanar_steinerWeight (δ+c₂/2)
      (fun j => s • x j) ∂(μ i).variation
    let E₁ := ENNReal.ofReal (A * (B*s)^m₀) *
      (∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₁ * (2 : ℝ)^(-h) * Real.exp (-c₁ * √(s * L)))
        else ENNReal.ofReal (B₁ * (2 : ℝ)^(-h)))
    let E₂ := ENNReal.ofReal A *
      (ENNReal.ofReal ((C₂*s)^m₀ * (K₂ * Real.exp (-c₂ * √(s*(L/4))))) *
        ∏ _ : I, ENNReal.ofReal (B₂ * (2 : ℝ)^(-h)))
    let E₃ := ENNReal.ofReal ((B₃*s)^m₀ * A) *
      (∑ l : I, ∏ i : I, if i = l then
        ENNReal.ofReal (C₃ * (2 : ℝ)^(-h) * Real.exp (-c₃ * √(s * (L/2))))
        else ENNReal.ofReal (C₃ * (2 : ℝ)^(-h)))
    (∀ i, mass i < ⊤) → m₀ ≤ degree →
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
      let p' := p.sumCongr (Equiv.refl (Fin q))
      let Z (z : I → ℝ × ℝ) (i : Fin (r+1)) :=
        if hi : i ≠ root then z ⟨i, hi⟩ else referenceUV_squareCellLift L 0
      let P (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
        ∫ᵛ x, (∫ z, referencePlanar_planarHistoryTest a E' u S H L h χ ψ
          f' q' pick t (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i k => x i k + Z z i)
          ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))) ∂[B₀; referenceUV_coefficientProduct μ]
      ENNReal.ofReal ((4 / 5 : ℝ)^degree) *
        ‖((L : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[B₀; referenceUV_wrappedCoefficientReanchor L j ν]) -
          ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
            P S H‖ₑ ≤
        ∑ S ∈ wickSpanningTrees, ∑ _H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          ENNReal.ofReal K * (E₁ + E₂ + E₃) * ∏ i, mass i := by
  classical
  obtain ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hC₃, hB₃, hc₃, hκ₀, hMass⟩ :=
    referencePlanar_integratedShellHistory_mass_le_of_scaledWeight cstar hcstar
  refine ⟨C₁, B₁, c₁, B, C₂, K₂, B₂, c₂, C₃, B₃, c₃, κ₀,
    hC₁, hB₁, hc₁, hB, hC₂, hK₂, hB₂, hc₂, hC₃, hB₃, hc₃, hκ₀, ?_⟩
  intro r d f q L _ hL hL₁ M h _ hM hstop δ hδ hδ₀ f' q' _ μ _ j₀ hμ β κ e t E u j
    heven hc F hF K hK hWeighted degree root
    role m n σ pick a b w χ ψ E' D W keep B₀ τ ν T I s m₀ A mass E₁ E₂ E₃ hmass hm
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  obtain ⟨K₀, hK₀, hBound⟩ := referencePlanar_torusSteinerWeight_bounded
    (I := Fin f ⊕ Fin q) (s*L) δ
  have hFb (x : (Fin f ⊕ Fin q) → ℝ × ℝ) : ‖F x‖ ≤ K*K₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hK]
    exact (hWeighted x).trans (mul_le_mul' le_rfl (hBound _))
  intro p hp p' Z P
  have hPair := referencePlanar_placedShell_pair_eq_area_mul_pinnedHistories_of_externalOrder
    L hL hL₁ M (h-1) 1 f' q' μ j₀ hμ β κ e t E u j heven hc F hF (K*K₀) hFb root p hp
  let F' (x : (Fin n ⊕ Fin q) → ℝ × ℝ) := F (x ∘ p'.symm)
  let ZT (z : I → T) (i : Fin (r+1)) :=
    referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
  let TT (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    ∫ᵛ x, (∫ z, referencePlanar_torusHistoryTest a E' u S H L hL M (h-1) 1 χ ψ
      f' q' pick t (p'.symm j) F' (fun i k => x i k + ZT z i)
      ∂Measure.pi (fun _ : I => (volume : Measure T))) ∂[B₀; referenceUV_coefficientProduct μ]
  have heq : (∫ᵛ y, F y ∂[B₀; referenceUV_wrappedCoefficientReanchor L j ν]) =
      (L : ℂ)^2 * ∑ S ∈ wickSpanningTrees,
        ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, TT S H := by
    have hstep : h - 1 + ((1 : ℕ) : ℤ) = h := by omega
    simpa only [hstep, ν, τ, W, keep, D, TT, ZT, F'] using hPair
  rw [heq, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul]
  rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul' le_rfl (enorm_sum_le _ _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S hS
  rw [← Finset.sum_sub_distrib]
  refine (mul_le_mul' le_rfl (enorm_sum_le _ _)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro H hH
  let H' : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex := ⟨⟨S, hS⟩, ⟨H, hH⟩⟩
  have hF'm : Measurable F' := hF.comp (Measurable.of_eval fun i => measurable_pi_apply (p'.symm i))
  have hF'w (x : (Fin n ⊕ Fin q) → ℝ × ℝ) :
      ‖F' x‖ₑ ≤ ENNReal.ofReal K *
        referenceUV_torusSteinerWeight (s*L) δ (fun i => s • x i) := by
    have ht := hWeighted (x ∘ p'.symm)
    rw [show (fun i => s • (x ∘ p'.symm) i) = (fun i => s • x i) ∘ p'.symm by rfl,
      torusSteinerWeight_reindex] at ht
    exact ht
  have hlen : S.toList.length = r := by
    have h := wickSpanningTrees_card hS
    simp only [Fintype.card_fin] at h
    rw [Finset.length_toList]
    omega
  have hdegree : m-S.toList.length ≤ degree := by rwa [hlen]
  have hwords (i : Fin (r+1)) : Even (a.words i).length :=
    firstTreeOccurrenceRelabel_even _ _ (fun i => by
      simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using heven i) i
  have hn : Even n := referencePlanar_placedHistory_external_even β κ hc heven
  have hcmp := hMass L hL M h hL₁ hM hstop δ hδ hδ₀ a hwords hn E' u H' χ ψ
    f' q' pick (fun _ => rfl) t (p'.symm j) F' hF'm root 0 K hK hF'w μ hmass hdegree
  simpa only [H', hlen, TT, P, E₁, E₂, E₃, m₀] using hcmp.2.2

/-- The bounded weighted tests used in the placed-shell comparison
recover the variation weighted on the scaled square torus. -/
theorem referencePlanar_scaledTorusVariation_le_of_complexTests
    {I : Type*} [Fintype I] [Nonempty I]
    (L s κ : ℝ) [Fact (0 < s*L)]
    (μ : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (C : ℝ≥0∞)
    (htest : ∀ F : (I → ℝ × ℝ) → ℂ, Measurable F →
      (∀ x, ‖F x‖ₑ ≤ referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)) →
      ‖∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]‖ₑ ≤ C) :
    (∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i) ∂μ.variation) ≤ C := by
  let w (x : I → ℝ × ℝ) := referenceUV_torusSteinerWeight (s*L) κ (fun i => s • x i)
  obtain ⟨B, hB, hW⟩ := referencePlanar_torusSteinerWeight_bounded (I := I) (s*L) κ
  have htop (x : I → ℝ × ℝ) : w x ≠ ∞ :=
    ((hW _).trans_lt ENNReal.ofReal_lt_top).ne
  have hm : Measurable w := (referenceUV_torusSteinerWeight_measurable (s*L) κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul s)
  have hr (x : I → ℝ × ℝ) : (w x).toReal ≤ B := by
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hW _)
  have hvar := referencePlanar_weightedVariation_le_of_complexTests μ (fun x => (w x).toReal)
    hm.ennreal_toReal (fun _ => ENNReal.toReal_nonneg) B hr C
    (fun F hF hFw => htest F hF fun x => by
      change ‖F x‖ₑ ≤ w x
      rw [← ofReal_norm, ← ENNReal.ofReal_toReal (htop x)]
      exact ENNReal.ofReal_le_ofReal (hFw x))
  simp only [ENNReal.ofReal_toReal (htop _)] at hvar
  exact hvar

end TiltedIsing.Impl.RG
