-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickChartScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceShellSupport
import TiltedIsing.Impl.RG.JetKernelFlowMajorant
import Mathlib.Tactic

/-! # Determinant scaling through the canonical signed shell series -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Degree (2+n) symbols at conserved, strictly interior adapted
momenta compare with the determinant ratio to power `n / 2`. The
two charts have the same adapted test variables (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
@[expose] def JetKernel.ReferenceSymbolScalingAt
    (D D₀ : AdaptedInfraredCutoffData) (j : ℕ)
    (K : JetKernel D.shell.p) (K₀ : JetKernel D₀.shell.p) : Prop :=
  let T := D₀.A.trans D.A.symm
  let Δ := (|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
    |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ)
  ∀ n (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ),
    (∀ i, momentumNorm (D₀.A (u i)) < 2 * infraredScale D₀.shell j) →
    (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) = 0 →
    K.symbol (n + 1) α (T ∘ u) = (Δ : ℂ) ^ (n / 2) * K₀.symbol (n + 1) α u

/-- Each of the actual canonical color data preserves reference
scaling. Degrees outside its retained sector give zero coefficients,
while nonneutral words vanish by separate flavor conservation. -/
theorem JetKernel.oneStepColorContraction_referenceSymbolScalingAt
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → JetKernel D.shell.p) (K₀ : Fin r → JetKernel D₀.shell.p)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : ∀ v, (K v).FiniteAt κ ρ s) (hK₀ : ∀ v, (K₀ v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hExact₀ : ∀ v, (K₀ v).ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j))
    (hflavor : ∀ v, (K v).ReferenceFlavorNeutral)
    (hflavor₀ : ∀ v, (K₀ v).ReferenceFlavorNeutral)
    (hscale : ∀ v, JetKernel.ReferenceSymbolScalingAt D D₀ j (K v) (K₀ v)) :
    JetKernel.ReferenceSymbolScalingAt D D₀ j
      (JetKernel.oneStepColorContraction
        (sourceRGShellPairing D (criticalComplexShells D z true j)) r d K)
      (JetKernel.oneStepColorContraction
        (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)) r d K₀) := by
  intro n α u hu hret
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let g := sourceRGShellPairing D (criticalComplexShells D z true j)
  let g₀ := sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j)
  let T := D₀.A.trans D.A.symm
  by_cases hα : ∑ i, referenceFlavorCharge (α i) = 0
  · by_cases hdegree : d.external = n + 2
    · let mask (v : Fin r) (b : Fin (d.degree v + 2) → Fin 4) : Prop :=
        ∀ i, (b i).val % 2 = 0 ↔ d.color v i = true
      have hmask :
          (fun (v : Fin r) (c : Fin (d.family.words v).length → JetLeg) =>
            mask v (fun i => (c (Fin.cast (d.length v).symm i)).1)) = d.mask := by
        funext v c
        apply propext
        exact (finCongr (d.length v).symm).forall_congr_left
      have hstep {e : ℕ} (A : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + e))
          (he : 2 ≤ e) (ht : ∀ v, (A.words v).length = d.degree v + 2)
          (heq : e = n + 2) :
          let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
            mask v (fun i => (c (Fin.cast (ht v).symm i)).1)
          (JetKernel.oneStepMaskedContraction g A he (fun v => (ht v).symm ▸ d.even v) M K).symbol
              (n + 1) α (T ∘ u) =
            ((|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
              |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ) ^ (n / 2) *
            (JetKernel.oneStepMaskedContraction g₀ A he (fun v => (ht v).symm ▸ d.even v) M K₀).symbol
              (n + 1) α u := by
        subst e
        exact JetKernel.oneStepMaskedContraction_referenceChartScaling_of_symbols D D₀
          hs hχ z j hz A (fun v => (ht v).symm ▸ d.even v) d.degree ht K K₀ mask
          S S₀ hκ hρ hK hK₀ hExact hExact₀ hflavor hflavor₀ α u hα hret hu
          (fun v => hscale v (d.degree v))
      unfold JetKernel.oneStepColorContraction
      rw [← hmask]
      exact hstep d.family d.nonconstant d.length hdegree
    · have hdegree' : n + 1 + 1 ≠ d.external := by omega
      unfold JetKernelOneStepColorDatum.external at hdegree'
      simp only [JetKernel.symbol, JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
        JetKernel.oneStepSector, dite_eq_right hdegree', zero_mul, tsum_zero, Finset.sum_const_zero,
        mul_zero]
  · rw [(JetKernel.oneStepColorContraction_referenceFlavorNeutral D _ d K hflavor).symbol_eq_zero _ _ hα,
      (JetKernel.oneStepColorContraction_referenceFlavorNeutral D₀ _ d K₀ hflavor₀).symbol_eq_zero _ _ hα,
      mul_zero]

private theorem referenceSymbolScalingAt_tsum
    {I : Type*} {D D₀ : AdaptedInfraredCutoffData} {j : ℕ}
    (K : I → JetKernel D.shell.p) (K₀ : I → JetKernel D₀.shell.p) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (hK₀ : (∑' i, (K₀ i).normAt κ ρ s) < ⊤)
    (hscale : ∀ i, JetKernel.ReferenceSymbolScalingAt D D₀ j (K i) (K₀ i)) :
    JetKernel.ReferenceSymbolScalingAt D D₀ j (JetKernel.tsum K) (JetKernel.tsum K₀) := by
  intro n α u hu hret
  have hsum {p : Fin 2 → ℝ × ℝ} (L : I → JetKernel p)
      (hL : (∑' i, (L i).normAt κ ρ s) < ⊤) (q : Fin (n + 2) → ℝ × ℝ) :
      (JetKernel.tsum L).symbol (n + 1) α q = ∑' i, (L i).symbol (n + 1) α q := by
    apply JetKernel.symbol_tsum_of_pinnedSummable
    intro m
    apply (jetKernelTree_joint_weighted_summable L κ ρ s hρ hs hL n _).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro ix
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  rw [hsum K hK, hsum K₀ hK₀, ← tsum_mul_left]
  exact tsum_congr fun i => hscale i n α u hu hret

private theorem referenceSymbolScalingAt_add
    {D D₀ : AdaptedInfraredCutoffData} {j : ℕ}
    {K L : JetKernel D.shell.p} {K₀ L₀ : JetKernel D₀.shell.p} {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hK₀ : K₀.FiniteAt κ ρ s) (hL₀ : L₀.FiniteAt κ ρ s)
    (hk : JetKernel.ReferenceSymbolScalingAt D D₀ j K K₀)
    (hl : JetKernel.ReferenceSymbolScalingAt D D₀ j L L₀) :
    JetKernel.ReferenceSymbolScalingAt D D₀ j (K.add L) (K₀.add L₀) := by
  intro n α u hu hret
  rw [hK.symbol_add hL hκ hρ hs, hK₀.symbol_add hL₀ hκ hρ hs,
    hk n α u hu hret, hl n α u hu hret, mul_add]

private theorem referenceSymbolScalingAt_smul
    {D D₀ : AdaptedInfraredCutoffData} {j : ℕ}
    {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p}
    (h : JetKernel.ReferenceSymbolScalingAt D D₀ j K K₀) (a : ℂ) :
    JetKernel.ReferenceSymbolScalingAt D D₀ j (K.smul a) (K₀.smul a) := by
  intro n α u hu hret
  simp only [JetKernel.symbol_smul, h n α u hu hret, mul_left_comm a]

private theorem referenceSymbolScalingAt_add_series
    {D D₀ : AdaptedInfraredCutoffData} {j : ℕ}
    {V : JetKernel D.shell.p} {V₀ : JetKernel D₀.shell.p}
    {I : Type*} {J : ℕ → Type*}
    (A : I → JetKernel D.shell.p) (A₀ : I → JetKernel D₀.shell.p)
    (B : (r : ℕ) → J r → JetKernel D.shell.p) (B₀ : (r : ℕ) → J r → JetKernel D₀.shell.p)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hF : V.FiniteAt κ ρ s) (hF₀ : V₀.FiniteAt κ ρ s)
    (hA : (∑' a, (A a).normAt κ ρ s) < ⊤) (hA₀ : (∑' a, (A₀ a).normAt κ ρ s) < ⊤)
    (hB : (∑' r, ∑' a, (B r a).normAt κ ρ s) < ⊤)
    (hB₀ : (∑' r, ∑' a, (B₀ r a).normAt κ ρ s) < ⊤)
    (hVscale : JetKernel.ReferenceSymbolScalingAt D D₀ j V V₀)
    (hAscale : ∀ a, JetKernel.ReferenceSymbolScalingAt D D₀ j (A a) (A₀ a))
    (hBscale : ∀ r a, JetKernel.ReferenceSymbolScalingAt D D₀ j (B r a) (B₀ r a)) :
    JetKernel.ReferenceSymbolScalingAt D D₀ j
      ((V.add (JetKernel.tsum A)).add (JetKernel.tsum fun r => JetKernel.tsum (B r)))
      ((V₀.add (JetKernel.tsum A₀)).add (JetKernel.tsum fun r => JetKernel.tsum (B₀ r))) := by
  have ha := referenceSymbolScalingAt_tsum A A₀ hκ hρ hs hA hA₀ hAscale
  have hb (r : ℕ) : JetKernel.ReferenceSymbolScalingAt D D₀ j
      (JetKernel.tsum (B r)) (JetKernel.tsum (B₀ r)) := by
    have hb₁ := (ENNReal.le_tsum (f := fun r => ∑' a, (B r a).normAt κ ρ s) r).trans_lt hB
    have hb₀ := (ENNReal.le_tsum (f := fun r => ∑' a, (B₀ r a).normAt κ ρ s) r).trans_lt hB₀
    exact referenceSymbolScalingAt_tsum (B r) (B₀ r) hκ hρ hs hb₁ hb₀ (hBscale r)
  have hB' : (∑' r, (JetKernel.tsum (B r)).normAt κ ρ s) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun r => JetKernel.tsum_normAt_le (B r) κ ρ s)).trans_lt hB
  have hB₀' : (∑' r, (JetKernel.tsum (B₀ r)).normAt κ ρ s) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun r => JetKernel.tsum_normAt_le (B₀ r) κ ρ s)).trans_lt hB₀
  have hc := referenceSymbolScalingAt_tsum (fun r => JetKernel.tsum (B r))
    (fun r => JetKernel.tsum (B₀ r)) hκ hρ hs hB' hB₀' hb
  have hfA := (JetKernel.tsum_normAt_le A κ ρ s).trans_lt hA
  have hfA₀ := (JetKernel.tsum_normAt_le A₀ κ ρ s).trans_lt hA₀
  have hfB := (JetKernel.tsum_normAt_le (fun r => JetKernel.tsum (B r)) κ ρ s).trans_lt hB'
  have hfB₀ := (JetKernel.tsum_normAt_le (fun r => JetKernel.tsum (B₀ r)) κ ρ s).trans_lt hB₀'
  have hcarry := referenceSymbolScalingAt_add hκ hρ hs hF hfA hF₀ hfA₀ hVscale ha
  exact referenceSymbolScalingAt_add hκ hρ hs
    (hF.add hfA hs.le) hfB (hF₀.add hfA₀ hs.le) hfB₀ hcarry hc

private theorem referenceGaussianStep_seriesNormBounds
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    {κ ρ s c₁ cΓ x : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.shell.p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) :
    let G := sourceRGIntegration D (criticalComplexShells D z true)
    V.FiniteAt κ ρ (s / 2) ∧
      (∑' a : G.selfDatum j, (G.self j a V).normAt κ ρ (s / 2)) < ⊤ ∧
      (∑' r, ∑' a : G.branchingDatum j (r + 2),
        ((G.branching j (r + 2) a (fun _ => V)).smul
          ((Nat.factorial (r + 2) : ℂ)⁻¹)).normAt κ ρ (s / 2)) < ⊤ := by
  intro G
  have hs := S.scale_pos
  have hVf : V.FiniteAt κ ρ s := hV.trans_lt ENNReal.ofReal_lt_top
  have hA : G.OneStepEstimate j κ ρ s c₁ cΓ jetKernelOneStepSelfConstant 0 1 :=
    S.oneStepEstimate ρ 0 1 hρ (by norm_num)
  have hunit (U : JetKernel D.shell.p) : U.normalize 1 = U := by
    apply JetKernel.ext_value
    funext n a y
    simp [JetKernel.normalize]
  have hpre (U : JetKernel D.shell.p) : U.normAt κ ρ (s / 2) ≤ U.pretrimNorm κ ρ s :=
    U.normAt_half_le_pretrimNorm κ ρ s hκ hs.le
  refine ⟨((hpre V).trans (V.pretrimNorm_le_twice_normAt κ ρ s hρ hs)).trans_lt
    (ENNReal.mul_lt_top (by norm_num) hVf), ?_, ?_⟩
  · have hb := (hA (by simp) hreserve).2 V
    simp only [hunit] at hb
    exact ((ENNReal.tsum_le_tsum (fun a => hpre (G.self j a V))).trans hb).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hVf)
  · have hb := G.branchingDatumSeries_bound_of_oneStepNormEstimate j κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant 0 1 hA (by simp) hreserve V x hx hV
      (div_nonneg S.line_pos.le S.gram_pos.le) hsmall
    simp only [hunit] at hb
    exact (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun _ => hpre _).trans_lt
      (hb.trans_lt ENNReal.ofReal_lt_top)

/-- On the shared adapted region, the complete canonical reference
step transports all incoming symbol comparisons through the carry,
contracted one-input series and factorial-weighted branching series.
The primitive shell bounds justify both series interchanges
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem sourceRGGaussianStep_referenceSymbolScalingAt_of_shellControl
    (D D₀ : AdaptedInfraredCutoffData) (hs : D.shell.dStar = D₀.shell.dStar)
    (hχ : D.shell.chi = D₀.shell.chi) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {κ ρ s c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (S₀ : JetKernelTreeShellControl (sourceRGShellPairing D₀ (criticalComplexShells D₀ z true j))
      κ s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.shell.p) (V₀ : JetKernel D₀.shell.p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x) (hV₀ : V₀.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hExact₀ : V₀.ExactMomentumSupport (jetEnlargedSamplingRadius D₀ j))
    (hflavor : V.ReferenceFlavorNeutral) (hflavor₀ : V₀.ReferenceFlavorNeutral)
    (hscale : JetKernel.ReferenceSymbolScalingAt D D₀ j V V₀) :
    JetKernel.ReferenceSymbolScalingAt D D₀ j
      (sourceRGGaussianStep D (criticalComplexShells D z true) j V)
      (sourceRGGaussianStep D₀ (criticalComplexShells D₀ z true) j V₀) := by
  let G := sourceRGIntegration D (criticalComplexShells D z true)
  let G₀ := sourceRGIntegration D₀ (criticalComplexShells D₀ z true)
  let A (a : JetKernelOneStepCanonicalSelfIndex) := G.self j a V
  let A₀ (a : JetKernelOneStepCanonicalSelfIndex) := G₀.self j a V₀
  let B (r : ℕ) (a : JetKernelOneStepColorDatum (r + 2)) :=
    (G.branching j (r + 2) a (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
  let B₀ (r : ℕ) (a : JetKernelOneStepColorDatum (r + 2)) :=
    (G₀.branching j (r + 2) a (fun _ => V₀)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
  have hs' := half_pos S.scale_pos
  have hdatum {r : ℕ} (a : JetKernelOneStepColorDatum r) :
      JetKernel.ReferenceSymbolScalingAt D D₀ j (G.branching j r a (fun _ => V))
        (G₀.branching j r a (fun _ => V₀)) :=
    JetKernel.oneStepColorContraction_referenceSymbolScalingAt D D₀ hs hχ z j hz a _ _
      S S₀ hκ hρ (fun _ => hV.trans_lt ENNReal.ofReal_lt_top)
      (fun _ => hV₀.trans_lt ENNReal.ofReal_lt_top)
      (fun _ => hExact) (fun _ => hExact₀) (fun _ => hflavor) (fun _ => hflavor₀)
      (fun _ => hscale)
  obtain ⟨hF, hA, hB⟩ := referenceGaussianStep_seriesNormBounds D z j hκ.le hρ S hreserve
    V hx hsmall hV
  obtain ⟨hF₀, hA₀, hB₀⟩ := referenceGaussianStep_seriesNormBounds D₀ z j hκ.le hρ S₀ hreserve
    V₀ hx hsmall hV₀
  change (∑' a, (A a).normAt κ ρ (s / 2)) < ⊤ at hA
  change (∑' a, (A₀ a).normAt κ ρ (s / 2)) < ⊤ at hA₀
  change (∑' r, ∑' a, (B r a).normAt κ ρ (s / 2)) < ⊤ at hB
  change (∑' r, ∑' a, (B₀ r a).normAt κ ρ (s / 2)) < ⊤ at hB₀
  change JetKernel.ReferenceSymbolScalingAt D D₀ j
    ((V.add (JetKernel.tsum A)).add (JetKernel.tsum fun r => JetKernel.tsum (B r)))
    ((V₀.add (JetKernel.tsum A₀)).add (JetKernel.tsum fun r => JetKernel.tsum (B₀ r)))
  exact referenceSymbolScalingAt_add_series A A₀ B B₀ hκ.le hρ hs'
    hF hF₀ hA hA₀ hB hB₀ hscale (fun a => hdatum a.datum)
    (fun r a => referenceSymbolScalingAt_smul (hdatum a) ((Nat.factorial (r + 2) : ℂ)⁻¹))

end TiltedIsing.Impl.RG
