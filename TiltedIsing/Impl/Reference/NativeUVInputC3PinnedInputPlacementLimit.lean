-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3ShellHistoryProductLimit
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputPlacementPair
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferencePlanarPlacedHistoryLimit

/-! # The planar limit of a balanced source-free occupied placement -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- A native occupied placement, tested on the same signed chart after
normalization, tends to the explicit finite sum of planar histories. -/
theorem nativeUVC3PinnedInputPlacement_pair_tendsto_plane
    {r d f : ℕ} (L : ℕ → ℝ) [hPos : ∀ k, Fact (0 < L k)]
    (hside : ∀ k, 1 ≤ L k) (hL : Tendsto L atTop atTop)
    (M h : ℕ) (hh : h+1 ≤ M)
    (f' q' : Fin (r+1) → ℕ)
    (μ : ℕ → ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ k i, IsFiniteMeasure (μ k i).variation]
    (ν : ∀ i, VectorMeasure ((Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (ν i).variation]
    (hvar : ∀ i, Tendsto (fun k => (μ k i - ν i).variation univ) atTop (𝓝 0))
    (j₀ : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (hμ : ∀ᶠ k in atTop, ∀ i, ∀ᵐ x ∂(μ k i).variation, x (j₀ i) = 0)
    (β : ∀ i, Fin (f' i) → Bool × Bool) (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i)) (t : Fin 0 ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (u : Finset (Fin (2*d))) (j : Fin f ⊕ Fin 0)
    (heven : ∀ i, Even (f' i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (L₀ : ℝ) [Fact (0 < L₀)] (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (K : ℝ) (hK : 0 ≤ K) (hFb : ∀ x, ‖F x‖ ≤ K) (root : Fin (r+1)) :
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
    let W (k : ℕ) i := referenceUV_wrappedCoefficientReanchor (L k) (j₀ i) (μ k i)
    let B := ContinuousLinearMap.mul ℝ ℂ
    let V (k : ℕ) := nativeUVC3PinnedInputPlacement (L k) (hPos k).out M (h : ℤ)
      (h+1 : ℕ) β κ e t E u (W k)
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ℝ × ℝ) (i : Fin (r+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
    ∀ p : Fin n ≃ Fin f,
      (∀ i : Fin n, pick (Fin.natAdd (m+m) i) = ⟨(e (p i)).1, (e (p i)).2.val⟩) →
    let p' := p.sumCongr (Equiv.refl (Fin 0))
    Tendsto (fun k => ((L k : ℂ)^2)⁻¹ * (∫ᵛ y, F y ∂[B;
      referenceUV_wrappedCoefficientReanchor L₀ j
        (referenceUV_wrappedCoefficientReanchor (L k) j (V k))])) atTop
      (𝓝 (∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList a.blackVertex a.whiteVertex,
        ∫ᵛ x, (∫ z, nativeUVC3ShellPlanarHistoryTest a E' u S H L₀ (h+1 : ℕ) χ ψ
          f' q' pick (p'.symm j) (fun y => F (y ∘ p'.symm)) (fun i l => x i l + Z z i)
          ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))))
          ∂[B; referenceUV_coefficientProduct ν])) := by
  classical
  intro role m n σ pick a b w χ ψ E' W B V I Z p hp p'
  let D (k : ℕ) (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) :=
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-nativeUVC3BandCovariance (L k) (hPos k).out (h : ℤ) (h+1 : ℕ) M)
      (fun i => referenceUV_torusPlacedWord (L k) (hPos k).out M β κ E i (x i)))
  let keep := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
  let G y := referenceUV_liftSign (referenceUV_wrapImages L₀ j y) * F (referenceUV_wrapReanchor L₀ j y)
  let F' (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) := F (y ∘ p'.symm)
  let G' (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) := G (y ∘ p'.symm)
  have hFm : Measurable F' := hF.comp (Measurable.of_eval fun i => measurable_pi_apply (p'.symm i))
  have hF'b (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) : ‖F' y‖ ≤ K := hFb _
  have hGm : Measurable G :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable L₀ j)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable L₀ j))
  have hGb (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ‖G x‖ ≤ K := by
    have hs : ‖referenceUV_liftSign (referenceUV_wrapImages L₀ j x)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using congrArg ENNReal.toReal
        (referenceUV_liftSign_enorm (referenceUV_wrapImages L₀ j x))
    dsimp only [G]
    rw [norm_mul, hs, one_mul]
    exact hFb _
  have hG' (y : (Fin n ⊕ Fin 0) → ℝ × ℝ) :
      referenceUV_liftSign (referenceUV_wrapImages L₀ (p'.symm j) y) *
        F' (referenceUV_wrapReanchor L₀ (p'.symm j) y) = G' y := by
    have hs := referencePlanar_wrapTest_congr_fermions L₀ p j (y ∘ p'.symm) F
    change _ * F' _ = G' y at hs
    have he : (y ∘ p'.symm) ∘ p' = y := by funext i; simp
    rwa [he] at hs
  let ZT (k : ℕ) (z : I → ReferenceUVSquareTorus (L k)) (i : Fin (r+1)) :=
    referenceUV_squareCellLift (L k) (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
  let T (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) (k : ℕ) :=
    ∫ᵛ x, (∫ z, nativeUVC3ShellHistoryTest a E' u S H (L k) (hPos k).out
      M (h+1 : ℕ) χ ψ f' q' pick Fin.elim0 (p'.symm j) G' (fun i l => x i l + ZT k z i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus (L k)))))
      ∂[B; referenceUV_coefficientProduct (μ k)]
  let P (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory m S.toList.length) :=
    ∫ᵛ x, (∫ z, nativeUVC3ShellPlanarHistoryTest a E' u S H L₀ (h+1 : ℕ) χ ψ
      f' q' pick (p'.symm j) F' (fun i l => x i l + Z z i)
      ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ)))) ∂[B; referenceUV_coefficientProduct ν]
  have ht : Tendsto (fun k => ∑ S ∈ wickSpanningTrees, ∑ H ∈
      compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, T S H k) atTop
      (𝓝 (∑ S ∈ wickSpanningTrees, ∑ H ∈
        compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, P S H)) := by
    refine tendsto_finsetSum _ fun S hS => tendsto_finsetSum _ fun H hH => ?_
    let H' : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex := ⟨⟨S, hS⟩, ⟨H, hH⟩⟩
    have ha (i : Fin (r+1)) : Even (a.words i).length :=
      firstTreeOccurrenceRelabel_even _ _ (fun i => by
        simpa only [jetKernelOneStepInputFamily, jetKernelOneStepInputWords, List.length_ofFn] using heven i) i
    have hl := nativeUVC3ShellHistoryProduct_tendsto_plane a ha
      (referencePlanar_placedHistory_external_even β κ hc heven) E' u H' L₀ L hside hL
      M h hh root χ ψ f' q' pick (fun _ => rfl) (p'.symm j) F' hFm K hF'b μ ν hvar
    dsimp only at hl
    simpa only [H', T, P, hG', Z, ZT, B, I, volume_pi] using hl
  refine ht.congr' ?_
  filter_upwards [hμ] with k hpin
  have hp' := nativeUVC3PinnedInputPlacement_pair_eq_area_mul_histories
    (L k) (hPos k).out M (h+1 : ℕ) f' q' (μ k) j₀ hpin β κ e t E u j heven hc
    G hGm K hGb root p hp
  have hstep : ((h+1 : ℕ) : ℤ)-1 = (h : ℤ) := by omega
  have he : (∫ᵛ y, G y ∂[B; referenceUV_wrappedCoefficientReanchor (L k) j (V k)]) =
      (L k : ℂ)^2 * ∑ S ∈ wickSpanningTrees, ∑ H ∈
        compatibleContractionHistories S.toList a.blackVertex a.whiteVertex, T S H k := by
    have hsrc : (t : Fin 0 → Σ i, Fin (q' i)) = Fin.elim0 := Subsingleton.elim _ _
    dsimp only at hp'
    simpa only [hstep, T, ZT, G', V, W, D, keep, hsrc] using hp'
  have (i : Fin (r+1)) : IsFiniteMeasure (W k i).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le (L k) (j₀ i) (μ k i))
  let τ := referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient (L k) (W k i))
  have hDc : Continuous (D k) :=
    placedCumulant_continuous (q' := q') (L k) (hPos k).out M
      (-nativeUVC3BandCovariance (L k) (hPos k).out (h : ℤ) (h+1 : ℕ) M) β κ E
      ((monomialBasis d).coord u)
  have hDi : τ.Integrable (D k) := referenceUV_torusRestoreProduct_integrable (L k) (W k) (D k) hDc
  have hVfin : IsFiniteMeasure (V k).variation := by
    refine ⟨?_⟩
    have hmass := referenceUV_weightedVariation_map τ (D k) hDi keep
      (referenceUV_torusRetainedSlots_measurable _ e t) (fun _ => 1) measurable_const
    have hd : (∫⁻ x, ‖D k x‖ₑ ∂τ.variation) < ⊤ := hDi.2
    simp only [mul_one, lintegral_const, one_mul] at hmass
    exact hmass.trans_lt hd
  have : IsFiniteMeasure (referenceUV_wrappedCoefficientReanchor (L k) j (V k)).variation :=
    isFiniteMeasure_of_le _ (referenceUV_wrappedCoefficientReanchor_variation_le (L k) j (V k))
  rw [referenceUV_wrappedCoefficientReanchor_complexPair L₀ j _ F hF K hFb]
  have hpiece (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
      (referenceUV_positiveWrap L₀ j).piecewise
        (F ∘ referenceUV_wrapReanchor L₀ j) (-(F ∘ referenceUV_wrapReanchor L₀ j)) x = G x := by
    by_cases hx : x ∈ referenceUV_positiveWrap L₀ j
    · rw [piecewise_eq_of_mem _ _ _ hx]
      have hs : referenceUV_liftSign (referenceUV_wrapImages L₀ j x) = 1 := hx
      simp only [G, hs, one_mul, Function.comp_apply]
    · rw [piecewise_eq_of_notMem _ _ _ hx]
      have hs : referenceUV_liftSign (referenceUV_wrapImages L₀ j x) = -1 := by
        let a := referenceUV_wrapImages L₀ j x
        have hn : referenceUV_liftSign a ≠ 1 := hx
        have hsq : referenceUV_liftSign a ^ 2 = 1 := by
          rw [pow_two, referenceUV_liftSign, ← Finset.prod_mul_distrib]
          exact Finset.prod_eq_one fun i _ => by
            simpa only [pow_two] using referenceUV_imageSign_sq (a (.inl i))
        have hfactors : (referenceUV_liftSign a - 1) * (referenceUV_liftSign a + 1) = 0 := by
          rw [show _ * _ = (referenceUV_liftSign a)^2 - 1 by ring, hsq, sub_self]
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfactors).resolve_left (sub_ne_zero.mpr hn))
      simp only [G, hs, neg_one_mul, Pi.neg_apply, Function.comp_apply]
  simp_rw [hpiece]
  rw [he, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hPos k).out.ne')),
    one_mul]

end TiltedIsing.Impl.Reference
