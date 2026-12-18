-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedFreshTransport
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedDatumTransport
public import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedReceivingSymbol
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpoint
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryNorm
import Mathlib.Tactic

/-! # Separate flavor charge through the folded receiving step -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped BigOperators

private theorem foldedTaylorFlavorNeutral_smul {p : Fin 2 → Momentum} {K : JetKernel p}
    (hK : K.ReferenceFlavorNeutral) (c : ℂ) : (K.smul c).ReferenceFlavorNeutral := by
  intro n a x h
  change c * K.value n a x = 0
  rw [hK n a x h, mul_zero]

/-- The sum of the inherited addresses keeps the separate flavor charges. -/
theorem foldedTaylorFlavorNeutral_sum {p : Fin 2 → Momentum} {I : Type*} (K : I → JetKernel p)
    (hK : ∀ i, (K i).ReferenceFlavorNeutral) : (JetKernel.tsum K).ReferenceFlavorNeutral := by
  intro n a x h
  change (∑' i, (K i).value n a x) = 0
  simp only [fun i => hK i n a x h, tsum_zero]

private theorem foldedTaylorFlavorNeutral_relativeQuadratic (p : Fin 2 → Momentum)
    (f : (n : ℕ) → (Fin (n + 1) → JetLeg) → RGAnchoredPositionTuple n → ℂ)
    (hf : ∀ n a x, f n a x ≠ 0 → ∃ (h : n = 1) (w : Fin 2),
      a ∘ Fin.cast (congrArg (· + 1) h).symm = jetQuadraticWord w JetMultiIndex.zero) :
    (JetKernel.ofRelative p f).ReferenceFlavorNeutral := by
  intro n a x h
  apply JetKernel.ofRelative_support_pred _ _
    (fun {_} a => ∑ i, referenceFlavorCharge (a i).1 = 0)
    (fun _ a π => by
      change (∑ i, (fun k => referenceFlavorCharge (a k).1) (π i)) = 0 ↔ _
      rw [Equiv.sum_comp π (fun i => referenceFlavorCharge (a i).1)]) ?_ n a x h
  intro n a x ha
  by_contra hne
  obtain ⟨h, w, hw⟩ := hf n a x hne
  subst n
  apply ha
  rw [show a = jetQuadraticWord w JetMultiIndex.zero from hw]
  funext chirality
  fin_cases w <;> fin_cases chirality <;> decide

private theorem foldedTaylorFlavorNeutral_row (F : Fin 2 → Position → ℂ) :
    (preparedParentQuadraticRow F).ReferenceFlavorNeutral := by
  unfold preparedParentQuadraticRow
  apply foldedTaylorFlavorNeutral_relativeQuadratic
  intro n a z h
  rcases n with _ | _ | n
  · exact (h rfl).elim
  · refine ⟨rfl, ?_⟩
    by_contra hn
    apply h
    apply Finset.sum_eq_zero
    intro w _
    rw [ite_eq_right]
    intro ha
    exact hn ⟨w, ha⟩
  · exact (h rfl).elim

private theorem foldedTaylorFlavorNeutral_sineSlope (p : Fin 2 → Momentum) (w i : Fin 2) :
    (sineSlope p w i).ReferenceFlavorNeutral := by
  unfold sineSlope
  apply foldedTaylorFlavorNeutral_relativeQuadratic
  intro n a z h
  rcases n with _ | _ | n
  · exact (h rfl).elim
  · by_cases hz : a = jetQuadraticWord w JetMultiIndex.zero
    · exact ⟨rfl, w, hz⟩
    · exact (h (ite_eq_right hz)).elim
  · exact (h rfl).elim

private theorem foldedTaylorFlavorNeutral_embed (D : KernelChart) (l : ℕ) (c : JetLocalCoefficients) :
    (D.embed l c).ReferenceFlavorNeutral := by
  unfold KernelChart.embed
  split
  · exact JetKernel.localize_referenceFlavorNeutral _ _ _
  · exact referenceFlavorNeutral_add (JetKernel.localize_referenceFlavorNeutral _ _ _)
      (referenceFlavorNeutral_finSum _ (fun a =>
        foldedTaylorFlavorNeutral_smul (foldedTaylorFlavorNeutral_sineSlope D.p a.1 a.2) _))

private theorem foldedTaylorFlavorNeutral_carry (E : InfraredShellData) (l : ℕ) (u : ℂ) :
    (preparedParentCarryKernel (chartCellSamplingRadius E l) u).ReferenceFlavorNeutral := by
  have hL : (jetLocalQuartic chartCellFermi (u / 2)).ReferenceFlavorNeutral := by
    apply referenceFlavorNeutral_onsite
    funext w
    fin_cases w <;> decide
  intro n a x h
  have hK := preparedParentPrintedQuarticKernel_referenceFlavorNeutral E l u n a x h
  change (jetLocalQuartic chartCellFermi (u / 2)).value n a x + _ = 0 at hK
  rwa [hL n a x h, zero_add] at hK

private theorem foldedTaylorFlavorNeutral_rem (A : KernelChart) (l : ℕ)
    (K : JetKernel A.p) (hK : K.ReferenceFlavorNeutral) : (A.rem l K).ReferenceFlavorNeutral := by
  let _ : JetSamplingKernel := A.sampler
  unfold KernelChart.rem
  split
  · exact hK.trim A.shell l
  · exact (referenceFlavorNeutral_add hK (foldedTaylorFlavorNeutral_smul
      (foldedTaylorFlavorNeutral_embed A l (K.localReadout (infraredScale A.shell l))) (-1))).trim A.shell l

private theorem foldedTaylorFlavorNeutral_quadraticCorrection (E : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) : (printedPreparedQuadraticCorrection E l K).ReferenceFlavorNeutral := by
  let _ : JetSamplingKernel := chartCellSampler
  let A := chartTwoStartUnitCandidate E
  let t := infraredScale E l
  let v := K.localReadout t
  have hJ : (preparedParentPrintedQuadraticStencil E l
      (fun w => (t : ℂ) * v.nu w) v.slope).ReferenceFlavorNeutral := by
    unfold preparedParentPrintedQuadraticStencil
    exact foldedTaylorFlavorNeutral_row _
  unfold printedPreparedQuadraticCorrection
  split_ifs
  · exact fun _ _ _ _ => rfl
  · exact (referenceFlavorNeutral_add (foldedTaylorFlavorNeutral_embed A l ⟨v.nu, v.slope, 0⟩)
      (foldedTaylorFlavorNeutral_smul hJ (-1))).trim E l

private theorem foldedTaylorFlavorNeutral_prepared (E : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) (hK : K.ReferenceFlavorNeutral) :
    (printedPreparedReceivingRepresentative E l K).ReferenceFlavorNeutral := by
  let _ : JetSamplingKernel := chartCellSampler
  have hR := foldedTaylorFlavorNeutral_rem (chartTwoStartUnitCandidate E) l K hK
  have hC : (preparedParentInheritedQuarticMark E l K).ReferenceFlavorNeutral := by
    unfold preparedParentInheritedQuarticMark
    exact (foldedTaylorFlavorNeutral_carry E l (-(2 * (K.localReadout (infraredScale E l)).quartic))).trim E l
  exact referenceFlavorNeutral_add (referenceFlavorNeutral_add hR hC)
    (foldedTaylorFlavorNeutral_quadraticCorrection E l K)

private theorem foldedTaylorFlavorNeutral_projectionSeed (E : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) : (preparedParentProjectionSeed E l K).ReferenceFlavorNeutral := by
  let _ : JetSamplingKernel := chartCellSampler
  have h : (preparedParentProjectionKernel E l K).ReferenceFlavorNeutral := by
    unfold preparedParentProjectionKernel
    exact foldedTaylorFlavorNeutral_row _
  exact h.trim E l

/-- Preparing a charge-neutral raw contraction preserves the charge
restriction coefficientwise, including the two signed local marks.
The conclusion is valid for the actual folded preparation at every cut. -/
theorem printedFixedRatioFolded_prepare_referenceFlavorNeutral (E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh line cut l : ℕ)
    (K : JetKernel chartCellFermi) (hK : K.ReferenceFlavorNeutral) :
    ((printedFixedRatioFoldedProjectionCut E a w z false fresh line cut).prepare l K).ReferenceFlavorNeutral := by
  have h := foldedTaylorFlavorNeutral_prepared E l K hK
  change (if l < cut then printedPreparedReceivingRepresentative E l K -
    foldedReceivingMark E false l K else printedPreparedReceivingRepresentative E l K).ReferenceFlavorNeutral
  split_ifs
  · have hmark : (foldedReceivingMark E false l K).ReferenceFlavorNeutral := by
      change ((preparedParentProjectionSeed E l K).add (JetKernel.zero chartCellFermi)).ReferenceFlavorNeutral
      exact referenceFlavorNeutral_add (foldedTaylorFlavorNeutral_projectionSeed E l K) (fun _ _ _ _ => rfl)
    exact referenceFlavorNeutral_add h (foldedTaylorFlavorNeutral_smul hmark (-1))
  · exact h

private theorem foldedTaylorFlavorNeutral_normalize {p : Fin 2 → Momentum} {K : JetKernel p}
    (hK : K.ReferenceFlavorNeutral) (ζ : ℂ) : (K.normalize ζ).ReferenceFlavorNeutral := by
  intro n a x h
  change ζ⁻¹ ^ (n / 2) * K.value n a x = 0
  rw [hK n a x h, mul_zero]

private theorem foldedTaylorPairing_referenceFlavorCharge (E : InfraredShellData) (w z : ℕ → ℝ)
    (l : ℕ) (θ : ℂ) (a b : JetLeg × Position)
    (h : (printedFixedRatioFoldedLine E w z l θ).value a b ≠ 0) :
    referenceFlavorCharge a.1.1 + referenceFlavorCharge b.1.1 = 0 := by
  have hc : a.1.1.val % 2 = 0 ∧ b.1.1.val % 2 = 1 ∧
      infraredLabelFlavor a.1.1 = infraredLabelFlavor b.1.1 := by
    by_contra hn
    apply h
    simp only [printedFixedRatioFoldedLine, JetKernelOneStepPairingData.perturb, printedFoldedPairing,
      printedFixedRatioReceivingPair, KernelChart.pair, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing, ite_eq_right hn, mul_zero, add_zero]
  ext f
  by_cases hw : infraredLabelFlavor b.1.1 = f <;>
    simp [referenceFlavorCharge, jetKernelOneStepFlavorCharge, hc.1, hc.2.1, hc.2.2, hw, Pi.add_apply]

private theorem foldedTaylorFlavorNeutral_color
    {p : Fin 2 → Momentum} {g : JetKernelOneStepPairingData p}
    (hg : ∀ l m, g.value l m ≠ 0 → referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (hK : ∀ v, (K v).ReferenceFlavorNeutral) :
    (JetKernel.oneStepColorContraction g r d K).ReferenceFlavorNeutral := by
  let _ : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  intro n a x h
  by_cases hn : n = d.external
  · subst n
    rw [JetKernel.oneStepColorContraction_value]
    apply jetKernelOneStepAlternating_charge_support _ (fun l : JetLeg => referenceFlavorCharge l.1)
    · intro b y hb
      unfold jetKernelOneStepNormalizedContraction
      rw [jetKernelOneStepContraction_charge_support d.family
        (fun i => (d.length i).symm ▸ d.even i) _
        (fun l : JetLeg => referenceFlavorCharge l.1) hg
        _ (fun v c q hc => by
          by_contra hz
          exact hc (by simp [jetKernelOneStepMaskedInput, hK v _ c q hz])) b y hb, mul_zero]
    · exact h
  · simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction, JetKernel.oneStepSector]
    exact dite_eq_right (show n ≠ _ from hn)

/-- With zero upper endpoint, each actual recursively inherited
address of the phased folded schedule preserves the two separate
flavor charges. This holds for every depth and both arbitrary cuts. -/
theorem printedFixedRatioFolded_inherit_referenceFlavorNeutral (E : InfraredShellData)
    (w z : ℕ → ℝ) (hz : |z 1| ≤ 1 / 96) (line cut : ℕ) :
    let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
    let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
    ∀ j : ℕ, ∀ i, ((S.inherit ζ j).term i).ReferenceFlavorNeutral := by
  intro S ζ j
  induction j with
  | zero =>
    intro i
    let I := printedPreparedShellOneSeed E 0 (z 1)
    let i' : I.Ix := i
    change (I.term i').ReferenceFlavorNeutral
    exact (printedPreparedShellOneSeed_term_zero E (z 1) hz i').symm ▸ (fun _ _ _ _ => rfl)
  | succ j ih =>
    let V := S.input ζ j
    have hV (i : V.Ix) : (V.term i).ReferenceFlavorNeutral := by
      rcases i with _ | i
      · change (S.fresh (j + 1)).ReferenceFlavorNeutral
        have h : ¬ j + 1 < 1 := by omega
        simp only [S, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
          printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, ite_eq_right h]
        exact preparedParentPrintedQuarticKernel_referenceFlavorNeutral E (j + 1) _
      · exact ih i
    have hp (l m : JetLeg × Position) (h : (S.pair (j + 1)).value l m ≠ 0) :
        referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 :=
      foldedTaylorPairing_referenceFlavorCharge E w z (j + 1) _ l m h
    rintro (i | (i | i))
    · exact foldedTaylorFlavorNeutral_normalize (ih i) _
    · apply printedFixedRatioFolded_prepare_referenceFlavorNeutral E 0 w z 1 line cut (j + 2)
      exact foldedTaylorFlavorNeutral_normalize (foldedTaylorFlavorNeutral_color hp i.1.datum
        (fun _ => V.term i.2) (fun _ => hV i.2)) _
    · apply printedFixedRatioFolded_prepare_referenceFlavorNeutral E 0 w z 1 line cut (j + 2)
      exact foldedTaylorFlavorNeutral_normalize (foldedTaylorFlavorNeutral_smul
        (foldedTaylorFlavorNeutral_color hp i.2.1 (fun k => V.term (i.2.2 k))
          (fun k => hV (i.2.2 k))) _) _

/-- Each full color contraction with the positive-shell folded Taylor line
conserves ordinary momentum, including in the unbounded-valence branch. -/
theorem foldedTaylorColorContraction_exactMomentumSupport
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (w z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel chartCellFermi)
    {κ b s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E w z j 1) κ s c₁ cΓ)
    (hκ : 0 < κ) (hb : 0 < b) (hK : ∀ v, (K v).FiniteAt κ b s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E j)) :
    (JetKernel.oneStepColorContraction (printedFixedRatioFoldedLine E w z j 1) r d K).ExactMomentumSupport
      (chartCellSamplingRadius E j) := by
  let _ : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  let mask (v : Fin r) (a : Fin (d.degree v + 2) → Fin 4) :=
    ∀ i, (a i).val % 2 = 0 ↔ d.color v i = true
  have hmasked {e : ℕ} (A : GaussianOccurrenceFamily (Fin r) (d.pairs + d.pairs + e))
      (he : 2 ≤ e) (ht : ∀ v, (A.words v).length = d.degree v + 2) :
      let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
        mask v (fun i => (c (Fin.cast (ht v).symm i)).1)
      let hEven v := (ht v).symm ▸ d.even v
      JetKernel.ExactMomentumSupport
        (JetKernel.oneStepMaskedContraction (printedFixedRatioFoldedLine E w z j 1) A he hEven M K)
        (chartCellSamplingRadius E j) := by
    obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 := ⟨e - 2, by omega⟩
    exact foldedTaylorMaskedContraction_exactMomentumSupport D E w z hz hj hguard A
      (fun v => (ht v).symm ▸ d.even v) d.degree ht K mask S hκ hb hK hExact
  have hmask :
      (fun (v : Fin r) (c : Fin (d.family.words v).length → JetLeg) =>
        mask v (fun i => (c (Fin.cast (d.length v).symm i)).1)) = d.mask := by
    funext v c
    apply propext
    exact (finCongr (d.length v).symm).forall_congr_left
  unfold JetKernel.oneStepColorContraction
  rw [← hmask]
  exact hmasked d.family d.nonconstant d.length

end TiltedIsing.Impl.Reference.GMT17Printed
