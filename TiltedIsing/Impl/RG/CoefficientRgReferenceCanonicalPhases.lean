-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickSymmetryStep
public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalScaling
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceShellSupport
import Mathlib.Tactic

/-! # Adapted phases through the canonical signed shell series -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The adapted phase is preserved by every canonical color datum, in
all its field sectors (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem JetKernel.oneStepColorContraction_referenceSymbolPhaseAt
    (Q : ReferenceShellSymmetry) (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1) {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → JetKernel D.shell.p) {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hflavor : ∀ v, (K v).ReferenceFlavorNeutral)
    (hphase : ∀ v, JetKernel.ReferenceSymbolPhaseAt Q D j (K v)) :
    JetKernel.ReferenceSymbolPhaseAt Q D j
      (JetKernel.oneStepColorContraction
        (sourceRGShellPairing D (criticalComplexShells D z true j)) r d K) := by
  intro n α u hu hret
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let g := sourceRGShellPairing D (criticalComplexShells D z true j)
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
              (n + 1) (Q.label ∘ α) (Q.momentum D ∘ u) =
            (∏ i, Q.phase (α i)) *
              (JetKernel.oneStepMaskedContraction g A he (fun v => (ht v).symm ▸ d.even v) M K).symbol
                (n + 1) α u := by
        subst e
        exact JetKernel.oneStepMaskedContraction_referenceSymbolPhaseAt Q D z j hz A
          (fun v => (ht v).symm ▸ d.even v) d.degree ht K mask S hκ hρ hK hExact hflavor
          (fun v b => by simp only [mask, Function.comp_apply, Q.parity]) hphase α u hα hret hu
      unfold JetKernel.oneStepColorContraction
      rw [← hmask]
      exact hstep d.family d.nonconstant d.length hdegree
    · have hdegree' : n + 1 + 1 ≠ d.external := by omega
      unfold JetKernelOneStepColorDatum.external at hdegree'
      simp only [JetKernel.symbol, JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
        JetKernel.oneStepSector, dite_eq_right hdegree', zero_mul, tsum_zero, Finset.sum_const_zero,
        mul_zero]
  · have h := JetKernel.oneStepColorContraction_referenceFlavorNeutral D (criticalComplexShells D z true j) d K hflavor
    rw [h.symbol_eq_zero _ _ (mt (Q.flavorNeutral_iff α).mp hα),
      h.symbol_eq_zero _ _ hα, mul_zero]

theorem JetKernel.ReferenceSymbolPhaseAt.smul
    {Q : ReferenceShellSymmetry} {D : AdaptedInfraredCutoffData} {j : ℕ}
    {K : JetKernel D.shell.p} (h : K.ReferenceSymbolPhaseAt Q D j) (a : ℂ) :
    (K.smul a).ReferenceSymbolPhaseAt Q D j := by
  intro n α u hu hret
  simp only [JetKernel.symbol_smul, h n α u hu hret, mul_left_comm a]

theorem JetKernel.ReferenceSymbolPhaseAt.add
    {Q : ReferenceShellSymmetry} {D : AdaptedInfraredCutoffData} {j : ℕ}
    {K L : JetKernel D.shell.p} {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hk : K.ReferenceSymbolPhaseAt Q D j) (hl : L.ReferenceSymbolPhaseAt Q D j) :
    (K.add L).ReferenceSymbolPhaseAt Q D j := by
  intro n α u hu hret
  rw [hK.symbol_add hL hκ hρ hs, hK.symbol_add hL hκ hρ hs,
    hk n α u hu hret, hl n α u hu hret, mul_add]

private theorem referenceSymbolPhaseAt_tsum
    {I : Type*} {Q : ReferenceShellSymmetry} {D : AdaptedInfraredCutoffData} {j : ℕ}
    (K : I → JetKernel D.shell.p) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (hphase : ∀ i, (K i).ReferenceSymbolPhaseAt Q D j) :
    (JetKernel.tsum K).ReferenceSymbolPhaseAt Q D j := by
  intro n α u hu hret
  have hsum (b : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ) :
      (JetKernel.tsum K).symbol (n + 1) b q = ∑' i, (K i).symbol (n + 1) b q := by
    apply JetKernel.symbol_tsum_of_pinnedSummable
    intro m
    apply (jetKernelTree_joint_weighted_summable K κ ρ s hρ hs hK n _).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro ix
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  rw [hsum, hsum, ← tsum_mul_left]
  exact tsum_congr fun i => hphase i n α u hu hret

/-- The Gaussian step transports the adapted reference phases through
the absolutely convergent carry, self and branching contributions.
The series use the actual canonical input and its norm reserve
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem sourceRGGaussianStep_referenceSymbolPhaseAt_of_shellControl
    (Q : ReferenceShellSymmetry) (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {κ ρ s c₁ cΓ x : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true j))
      κ s c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel D.shell.p) (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hExact : V.ExactMomentumSupport (jetEnlargedSamplingRadius D j))
    (hflavor : V.ReferenceFlavorNeutral)
    (hphase : V.ReferenceSymbolPhaseAt Q D j) :
    (sourceRGGaussianStep D (criticalComplexShells D z true) j V).ReferenceSymbolPhaseAt Q D j := by
  let G := sourceRGIntegration D (criticalComplexShells D z true)
  let A (a : JetKernelOneStepCanonicalSelfIndex) := G.self j a V
  let B (r : ℕ) (a : JetKernelOneStepColorDatum (r + 2)) :=
    (G.branching j (r + 2) a (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)
  have hs := half_pos S.scale_pos
  have hdatum {r : ℕ} (a : JetKernelOneStepColorDatum r) :
      (G.branching j r a (fun _ => V)).ReferenceSymbolPhaseAt Q D j :=
    JetKernel.oneStepColorContraction_referenceSymbolPhaseAt Q D z j hz a _ S hκ hρ
      (fun _ => hV.trans_lt ENNReal.ofReal_lt_top) (fun _ => hExact)
      (fun _ => hflavor) (fun _ => hphase)
  obtain ⟨hF, hA, hB⟩ :=
    referenceGaussianStep_seriesNormBounds D z j hκ.le hρ S hreserve V hx hsmall hV
  change (∑' a, (A a).normAt κ ρ (s / 2)) < ⊤ at hA
  change (∑' r, ∑' a, (B r a).normAt κ ρ (s / 2)) < ⊤ at hB
  have ha := referenceSymbolPhaseAt_tsum A hκ.le hρ hs hA (fun a => hdatum a.datum)
  have hb (r : ℕ) : (JetKernel.tsum (B r)).ReferenceSymbolPhaseAt Q D j :=
    referenceSymbolPhaseAt_tsum (B r) hκ.le hρ hs
      ((ENNReal.le_tsum (f := fun r => ∑' a, (B r a).normAt κ ρ (s / 2)) r).trans_lt hB)
      (fun a => (hdatum a).smul ((Nat.factorial (r + 2) : ℂ)⁻¹))
  have hB' : (∑' r, (JetKernel.tsum (B r)).normAt κ ρ (s / 2)) < ⊤ :=
    (ENNReal.tsum_le_tsum (fun r => JetKernel.tsum_normAt_le (B r) κ ρ (s / 2))).trans_lt hB
  have hc := referenceSymbolPhaseAt_tsum (fun r => JetKernel.tsum (B r)) hκ.le hρ hs hB' hb
  have hfA := (JetKernel.tsum_normAt_le A κ ρ (s / 2)).trans_lt hA
  have hfB := (JetKernel.tsum_normAt_le (fun r => JetKernel.tsum (B r)) κ ρ (s / 2)).trans_lt hB'
  change ((V.add (JetKernel.tsum A)).add
    (JetKernel.tsum fun r => JetKernel.tsum (B r))).ReferenceSymbolPhaseAt Q D j
  exact JetKernel.ReferenceSymbolPhaseAt.add hκ.le hρ hs (hF.add hfA hs.le) hfB
    (JetKernel.ReferenceSymbolPhaseAt.add hκ.le hρ hs hF hfA hphase ha) hc

end TiltedIsing.Impl.RG
