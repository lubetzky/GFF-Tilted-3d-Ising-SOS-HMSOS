-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowPhysicalWickStep
import TiltedIsing.Impl.RG.JetKernelOneStepRowTransport
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import Mathlib.Tactic

/-! # Spatial inversion through the signed reference Gaussian step -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- Reindex the internal positions of one signed Wick contraction. The
ordered words, the mask and the contraction signs keep their labels. -/
private theorem contraction_positionEquiv
    {L X : Type*} {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin r) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (e : X ≃ X) (α : Fin n → L) (x : Fin n → X) :
    jetKernelOneStepContraction a g K α (e ∘ x) =
      jetKernelOneStepContraction a
        (fun l m => g (l.1, e l.2) (m.1, e m.2))
        (fun i β y => K i β (e ∘ y)) α x := by
  let E : (Fin (q + q) → L × X) ≃ (Fin (q + q) → L × X) :=
    Equiv.piCongrRight fun _ => Equiv.prodCongr (Equiv.refl L) e
  unfold jetKernelOneStepContraction
  rw [← E.tsum_eq]
  apply tsum_congr
  intro z
  congr 1
  · have hocc (j : Fin (q + q + n)) :
        jetKernelOneStepOccurrences (E z) α (e ∘ x) j =
          ((jetKernelOneStepOccurrences z α x j).1,
            e (jetKernelOneStepOccurrences z α x j).2) := by
      refine Fin.addCases ?_ ?_ j
      · intro j
        simp [E, jetKernelOneStepOccurrences, Prod.map]
      · intro j
        simp [jetKernelOneStepOccurrences]
    unfold jetKernelOneStepInputProduct
    simp only [hocc]
    rfl

/-- The inversion sign combines a white-field sign with a derivative
sign for each spatial derivative of the field (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
@[expose] def coefficientRgInversionPhase (l : JetLeg) : ℂ :=
  (jetLabelSign l.1 : ℂ) * (-1 : ℂ) ^ l.2.order

private theorem inversionPhase_inv (l : JetLeg) :
    (coefficientRgInversionPhase l)⁻¹ = coefficientRgInversionPhase l := by
  have h : ((-1 : ℂ)⁻¹) = -1 := by norm_num
  simp only [coefficientRgInversionPhase, jetLabelSign, mul_inv_rev, ← inv_pow, h]
  split_ifs <;> simp [h]

/-- The coefficientwise symmetry of a differentiated kernel in the
original lattice coordinates. -/
@[expose] def JetKernel.HasReferenceInversion {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : Prop :=
  ∀ (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ),
    K.value n a (fun i => -x i) = (∏ i, coefficientRgInversionPhase (a i)) * K.value n a x

private theorem shellJets_inversion (f : Fin 2 → ℂ → ℂ) (hf : ∀ w q, f w (-q) = -f w q)
    (m m' : JetMultiIndex) (w : Fin 2) (x : ℤ × ℤ) :
    jetShellMultiplierJets f m m' w (-x) =
      -((-1 : ℂ) ^ (m.order + m'.order)) * jetShellMultiplierJets f m m' w x := by
  have hsite : jetShellSite (-x) = -jetShellSite x := by
    apply Complex.ext <;> simp [jetShellSite]
  have hd (α : Fin 4) (a : JetMultiIndex) (q : ℝ × ℝ) :
      jetLegMultiplier α a (-q) = (-1 : ℂ) ^ a.order * jetLegMultiplier α a q := by
    have hn (i : Fin 2) : jetMomentumCoordinate (-q) i = -jetMomentumCoordinate q i := by
      fin_cases i <;> simp [jetMomentumCoordinate]
    have hc (i : Fin 2) :
        Complex.I * ((jetLabelSign α * jetMomentumCoordinate (-q) i : ℝ) : ℂ) =
          (-1 : ℂ) * (Complex.I * ((jetLabelSign α * jetMomentumCoordinate q i : ℝ) : ℂ)) := by
      rw [hn, mul_neg, Complex.ofReal_neg, mul_neg, neg_one_mul]
    simp only [jetLegMultiplier, hc, mul_pow]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rfl
  unfold jetShellMultiplierJets
  rw [← integral_const_mul]
  rw [← integral_neg_eq_self (f := fun q : ℂ =>
    jetShellPhase (jetBlackLabel w) q (jetShellSite (-x)) *
      (jetLegMultiplier (jetBlackLabel w) m (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel w) m' (q.re, q.im) * f w q))]
  apply integral_congr_ae
  filter_upwards with q
  simp only [hsite, jetShellPhase, inner_neg_left, inner_neg_right, neg_neg, hf]
  rw [show ((-q).re, (-q).im) = -(q.re, q.im) by simp, hd, hd, pow_add]
  ring

private theorem sourcePairing_inversion (D : AdaptedInfraredCutoffData)
    (F : Fin 2 → (ℝ × ℝ) → ℂ) (hF : ∀ w q, F w (-q) = -F w q)
    (l m : JetLeg × (ℤ × ℤ)) :
    (sourceRGShellPairing D F).value (l.1, -l.2) (m.1, -m.2) =
      (coefficientRgInversionPhase l.1)⁻¹ * (coefficientRgInversionPhase m.1)⁻¹ *
        (sourceRGShellPairing D F).value l m := by
  let f := fun w => jetShellInverseDensity 1 (F w)
  have hf (w : Fin 2) (q : ℂ) : f w (-q) = -f w q := by
    simp only [f, jetShellInverseDensity]
    rw [show ((-q).re, (-q).im) = -(q.re, q.im) by simp, hF, mul_neg]
  simp only [sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing]
  split_ifs with h
  · rw [show -l.2 - -m.2 = -(l.2 - m.2) by abel, shellJets_inversion f hf,
      inversionPhase_inv, inversionPhase_inv]
    simp only [coefficientRgInversionPhase, jetLabelSign, h.1, h.2.1, ite_true,
      one_ne_zero, ite_false, Complex.ofReal_one, Complex.ofReal_neg, one_mul, neg_one_mul, pow_add]
    ring
  · simp

/-- Position inversion of the literal signed color contraction uses
the same inverse field factors as the original shell pairing. -/
private theorem colorContraction_inversion
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (hg : ∀ l m : JetLeg × (ℤ × ℤ), g.value (l.1, -l.2) (m.1, -m.2) =
      (coefficientRgInversionPhase l.1)⁻¹ * (coefficientRgInversionPhase m.1)⁻¹ * g.value l m)
    (r : ℕ) (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (hK : ∀ i, (K i).HasReferenceInversion) :
    (JetKernel.oneStepColorContraction g r d K).HasReferenceInversion := by
  intro n α x
  by_cases hn : n = d.external
  · subst n
    have : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
    let V := jetKernelOneStepMaskedInput d.family d.mask K
    have hv (i : Fin r) (a : Fin (d.family.words i).length → JetLeg)
        (y : Fin (d.family.words i).length → ℤ × ℤ) :
        V i a (fun j => -y j) = (∏ j, coefficientRgInversionPhase (a j)) * V i a y := by
      unfold V jetKernelOneStepMaskedInput
      split_ifs
      · exact hK i _ a y
      · simp
    have hne (l : JetLeg) : coefficientRgInversionPhase l ≠ 0 := by
      unfold coefficientRgInversionPhase jetLabelSign
      split_ifs <;> simp
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value]
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
      jetKernelOneStepNormalizedContraction
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro π _
    have hf (a : Fin d.external → JetLeg) (y : Fin d.external → ℤ × ℤ) :
        jetKernelOneStepContraction d.family g.value V a (fun j => -y j) =
          (∏ j, coefficientRgInversionPhase (a j)) *
            jetKernelOneStepContraction d.family g.value V a y := by
      have he := contraction_positionEquiv d.family g.value V (Equiv.neg (ℤ × ℤ)) a y
      refine he.trans ?_
      simp only [Function.comp_def, Equiv.neg_apply]
      simp_rw [hg, hv]
      exact jetKernelOneStepContraction_row_transport d.family
        (fun i => (d.length i).symm ▸ d.even i) g.value V coefficientRgInversionPhase hne a y
    let turn : Equiv.Perm (Fin d.external) := π
    let phase := ∏ j, coefficientRgInversionPhase (α j)
    let fac := ((d.external.factorial : ℂ)⁻¹ *
      ((Equiv.Perm.sign turn : ℂ) * jetKernelOneStepDatumNormalization d.family))
    have hterm := hf (α ∘ turn) (x ∘ turn)
    have hp : (∏ j, coefficientRgInversionPhase ((α ∘ turn) j)) = phase :=
      Equiv.prod_comp turn (fun j => coefficientRgInversionPhase (α j))
    rw [hp] at hterm
    let norm := (d.external.factorial : ℂ)⁻¹
    let sign : ℂ := Equiv.Perm.sign turn
    let datum := jetKernelOneStepDatumNormalization d.family
    let F := fun y => jetKernelOneStepContraction d.family g.value V (α ∘ turn) y
    change norm * (sign * (datum * F (fun j => -(x ∘ turn) j))) =
      phase * (norm * (sign * (datum * F (x ∘ turn))))
    calc
      _ = fac * F (fun j => -(x ∘ turn) j) := by
        change norm * (sign * (datum * F _)) = (norm * (sign * datum)) * F _
        ac_rfl
      _ = fac * (phase * F (x ∘ turn)) := congrArg (fac * ·) hterm
      _ = _ := by
        change (norm * (sign * datum)) * (phase * F _) = phase * (norm * (sign * (datum * F _)))
        ac_rfl
  · simp only [JetKernelOneStepColorDatum.external] at hn
    unfold JetKernel.oneStepColorContraction JetKernel.oneStepMaskedContraction
    simp only [JetKernel.oneStepSector, dite_eq_right hn, mul_zero]

/-- Every literal Gaussian term and the uncontracted carry preserve
inversion when the shell multiplier is odd. No absolute summation
premise is needed for this identity of kernel values. -/
theorem sourceRGGaussianStep_referenceInversion_of_odd
    (D : AdaptedInfraredCutoffData) (j : ℕ) (shells : SourceRGNormalizedShells)
    (hodd : ∀ w q, shells j w (-q) = -shells j w q)
    (V : JetKernel D.shell.p) (hV : V.HasReferenceInversion) :
    (sourceRGGaussianStep D shells j V).HasReferenceInversion := by
  intro n a x
  let g := sourceRGShellPairing D (shells j)
  let P := ∏ i, coefficientRgInversionPhase (a i)
  have hc (r : ℕ) (d : JetKernelOneStepColorDatum r) :
      (JetKernel.oneStepColorContraction g r d (fun _ => V)).value n a (fun i => -x i) =
        P * (JetKernel.oneStepColorContraction g r d (fun _ => V)).value n a x :=
    colorContraction_inversion g (sourcePairing_inversion D (shells j) hodd) r d _
      (fun _ => hV) n a x
  simp only [sourceRGGaussianStep, sourceRGIntegration, JetKernelIntegration.integration,
    JetKernel.add, JetKernelIntegration.selfPart, JetKernelIntegration.branchingPart,
    JetKernel.tsum, JetKernel.smul, jetKernelCanonicalIntegration, JetKernel.oneStepCanonicalSelf]
  change (V.value n a (fun i => -x i) + _) + _ = P * (V.value n a x + _ + _)
  simp only [hV n a x, mul_add]
  congr 1
  · congr 1
    rw [← tsum_mul_left]
    exact tsum_congr fun d => hc _ d.datum
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro r
    rw [← tsum_mul_left]
    apply tsum_congr
    intro d
    calc
      _ = ((r + 2).factorial : ℂ)⁻¹ *
          (P * (JetKernel.oneStepColorContraction g (r + 2) d (fun _ => V)).value n a x) :=
        congrArg (((r + 2).factorial : ℂ)⁻¹ * ·) (hc (r + 2) d)
      _ = _ := by dsimp only [g, sourceRGShellPairing]; ring

end TiltedIsing.Impl.RG
