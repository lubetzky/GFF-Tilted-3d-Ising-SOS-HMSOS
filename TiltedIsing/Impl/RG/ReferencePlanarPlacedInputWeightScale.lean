-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarIntegratedTorusWeightScale
public import TiltedIsing.Impl.RG.ReferencePlanarWrappedContractionDifference
public import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparison
import all TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryComparison
import Mathlib.Tactic

/-! # Weighted estimate for one telescoped placement difference -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- The difference of the two normalized torus placements is bounded by
a sum over the input that changes. Each summand contains the weighted
variation of that difference and the corresponding masses of the other
inputs. The weight scale can be capped relative to the shell scale,
keeping the same normalized Gram and shell Haar factors. -/
theorem referencePlanar_placedShell_pair_sub_le_of_weightScale
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C B κ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < κ₀ ∧
    ∀ {r d f q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (hL₁ : 1 ≤ L)
    (M : ℕ) (h : ℤ) (σw : ℝ) [Fact (0 < σw * L)],
    h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σw → σw ≤ (2 : ℝ)^h →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ κ₀ →
    ∀ (f' q' : Fin (r+1) → ℕ)
    (K J : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (K i).variation] [∀ i, IsFiniteMeasure (J i).variation]
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (hK : ∀ i, ∀ᵐ x ∂(K i).variation, x (j₀ i) = 0)
    (hJ : ∀ i, ∀ᵐ x ∂(J i).variation, x (j₀ i) = 0)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin q)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hF : Measurable F) (Ktest : ℝ), 0 ≤ Ktest →
    (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal Ktest *
      referenceUV_torusSteinerWeight (σw * L) δ (fun i => σw • x i)) →
    ∀ root : Fin (r+1),
    let role := referenceUV_torusPlacedRole β κ
    let m := firstTreeRoleCount role .fastBlack
    let n := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role hc
    let pick := σ.trans (jetKernelOneStepInputEnum f').symm
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f') σ
    let E' (i : Fin n) := let z := pick (Fin.natAdd (m+m) i); (κ z.1 z.2).elim 0 E
    let D (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
      (monomialBasis d).coord u (gaussianCovarianceJointCumulant
        (-referenceUV_bandCovariance L hL (h-1) h M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
    let mul := ContinuousLinearMap.mul ℝ ℂ
    let wrap := referenceUV_wrappedCoefficientReanchor L j
    let P (V : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ) :=
      wrap (((referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient L
        (referenceUV_wrappedCoefficientReanchor L (j₀ i) (V i)))).withDensity D mul).map keep)
    let s := (2 : ℝ)^h
    let I := {i : Fin (r+1) // i ≠ root}
    let W (i k : Fin (r+1)) := if k = i then K k - J k else if k < i then K k else J k
    let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n E')‖
    let mass i k := ∫⁻ x, referenceUV_torusSteinerWeight (σw*L) δ (fun l => σw • x l) ∂(W i k).variation
    ‖((L : ℂ)^2)⁻¹ * ∫ᵛ y, F y ∂[mul; P K - P J]‖ₑ ≤
      ∑ i : Fin (r+1), ∑ S ∈ wickSpanningTrees,
        ∑ _ ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
          (ENNReal.ofReal (Ktest * ((C*s)^(m-S.toList.length) * A)) *
            ∏ _ : I, ENNReal.ofReal (B * (2 : ℝ)^(-h))) * ∏ k, mass i k := by
  classical
  obtain ⟨C, B, κ₀, hC, hB, hκ₀, hmass⟩ := referencePlanar_torusHistory_integrated_mass_le_of_weightScale
    cstar hcstar
  refine ⟨C, B, κ₀, hC, hB, hκ₀, ?_⟩
  intro r d f q L _ hL hL₁ M h σw _ hM hstop hσw hσws δ hδ hδ₀ f' q' K J _ _
    j₀ hK hJ β κ e t E u j heven hc F hF Ktest hKt hFw root
    role m n σ pick a E' D keep mul wrap P s I W A mass
  have hD : Continuous D :=
    referenceUV_torusPlacedCumulant_continuous L hL M (h-1) h β κ E ((monomialBasis d).coord u)
  have hTel : P K - P J = ∑ i, P (W i) :=
    referencePlanar_wrappedTorusContraction_sub_eq_sum L K J j₀ j D hD keep
  have : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  have (i : Fin (r+1)) : Nonempty (Fin (f' i) ⊕ Fin (q' i)) := ⟨j₀ i⟩
  obtain ⟨U, hU, hb⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin f ⊕ Fin q) (σw*L) δ
  have hFb (x) : ‖F x‖ ≤ Ktest*U := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hKt hU)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hKt]
    exact (hFw x).trans (mul_le_mul' le_rfl (hb _))
  have (i k : Fin (r+1)) : IsFiniteMeasure (W i k).variation := by
    unfold W
    split
    · exact isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    · split <;> infer_instance
  have hI (i : Fin (r+1)) : (P (W i)).Integrable F := by
    let Y (k : Fin (r+1)) := referenceUV_wrappedCoefficientReanchor L (j₀ k) (W i k)
    have (k : Fin (r+1)) : IsFiniteMeasure (Y k).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L (j₀ k) _)
    let τ := referenceUV_coefficientProduct (fun k => referenceUV_restoreCoefficient L (Y k))
    let ν := (τ.withDensity D mul).map keep
    have hd : τ.Integrable D := referenceUV_torusRestoreProduct_integrable L Y D hD
    have : IsFiniteMeasure (τ.withDensity D mul).variation :=
      referenceUV_withComplexDensity_finiteVariation _ _ hd
    have : IsFiniteMeasure ν.variation := isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
    have : IsFiniteMeasure (wrap ν).variation :=
      isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le L j ν)
    exact Integrable.of_bound hF.aestronglyMeasurable (Ktest*U) (Eventually.of_forall hFb)
  rw [hTel, VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => hI i), Finset.mul_sum]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hpin := referencePlanar_torusContraction_difference_pin K J j₀ hK hJ i
  obtain ⟨p, hp⟩ := referencePlanar_placedHistory_externalOrder β κ hc e
  have hpairs := referencePlanar_placedShell_pair_eq_area_mul_pinnedHistories_of_externalOrder
    L hL hL₁ M (h-1) 1 f' q' (W i) j₀ hpin β κ e t E u j heven hc F hF (Ktest*U) hFb root p hp
  have hstep : h - 1 + ((1 : ℕ) : ℤ) = h := by omega
  let p' := p.sumCongr (Equiv.refl (Fin q))
  let Fb (x : (Fin n ⊕ Fin q) → ℝ × ℝ) := F (x ∘ p'.symm)
  let Z (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1)) :=
    referenceUV_squareCellLift L (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
  let χ (k : Fin m) := let z := pick (Fin.castAdd n (Fin.castAdd m k)); (β z.1 z.2).1
  let ψ (k : Fin m) := let z := pick (Fin.castAdd n (Fin.natAdd m k)); (β z.1 z.2).1
  let TT (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    ∫ᵛ x, (∫ z, referencePlanar_torusHistoryTest a E' u S H L hL M (h-1) 1 χ ψ
      f' q' pick t (p'.symm j) Fb (fun k l => x k l + Z z k)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L))))
      ∂[mul; referenceUV_coefficientProduct (W i)]
  have hpair : (∫ᵛ y, F y ∂[mul; P (W i)]) =
      (L : ℂ)^2 * ∑ S ∈ wickSpanningTrees,
        ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, TT S H := by
    simpa only [hstep, P, TT, wrap] using hpairs
  rw [hpair, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hL.ne')), one_mul]
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun H hH => ?_)
  have hm : Measurable Fb := hF.comp (Measurable.of_eval fun k => measurable_pi_apply (p'.symm k))
  have hw (x) : ‖Fb x‖ₑ ≤ ENNReal.ofReal Ktest *
      referenceUV_torusSteinerWeight (σw*L) δ (fun k => σw • x k) := by
    have ht := hFw (x ∘ p'.symm)
    rw [show (fun k => σw • (x ∘ p'.symm) k) = (fun k => σw • x k) ∘ p'.symm by rfl,
      torusSteinerWeight_reindex] at ht
    exact ht
  have hwords (k : Fin (r+1)) : Even (a.words k).length :=
    firstTreeOccurrenceRelabel_even _ _ (fun k => by
      simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using heven k) k
  have hn : Even n := referencePlanar_placedHistory_external_even β κ hc heven
  let hist : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex := ⟨⟨S, hS⟩, ⟨H, hH⟩⟩
  exact (hmass a hwords hn E' u hist L hL M h σw hL₁ hM hstop hσw hσws δ hδ hδ₀
    χ ψ f' q' pick (fun _ => rfl) t (p'.symm j) Fb hm Ktest hKt hw root 0 (W i)).2

end TiltedIsing.Impl.RG
