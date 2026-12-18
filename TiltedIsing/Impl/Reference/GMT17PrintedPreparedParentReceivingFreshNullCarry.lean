-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshAddress
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInduction
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticRemainder
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
import TiltedIsing.Impl.RG.JetKernelLowClassReadout
import TiltedIsing.Impl.RG.JetKernelOneStepWickIntegrationClasses
import Mathlib.Tactic

/-! # The zero class of a fresh fast-unary address after receiving preparation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem receiving_zero_irrelevant :
    (JetKernel.zero chartCellFermi).IsIrrelevant :=
  ⟨fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem receiving_zero_readout (t : ℝ) :
    (JetKernel.zero chartCellFermi).localReadout t = ⟨0, 0, 0⟩ := by
  simp [JetKernel.localReadout, JetKernel.symbol, JetKernel.zero, Pi.zero_def]

private theorem receivingRepresentative_eq_trim_of_zero_readout
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi)
    (hread : K.localReadout (infraredScale D l) = ⟨0, 0, 0⟩) :
    printedPreparedReceivingRepresentative D l K = @JetKernel.trim chartCellSampler _ K D l := by
  let A := chartTwoStartUnitCandidate D
  let I := JetKernel.zero chartCellFermi
  let t := infraredScale D l
  have he : A.embed l ⟨0, 0, 0⟩ = I := by
    apply JetKernel.ext_value
    funext n a x
    simp [KernelChart.embed, show A.loc = .sine from rfl, I, JetKernel.add,
      JetKernel.smul, JetKernel.finSum, JetKernel.localize, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite, JetKernel.zero]
  have hK0 : K.add (I.smul (-1)) = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [I, JetKernel.add, JetKernel.smul, JetKernel.zero]
  have hR : A.rem l K = @JetKernel.trim chartCellSampler _ K D l := by
    change @JetKernel.trim chartCellSampler _ (K.add ((A.embed l (K.localReadout t)).smul (-1))) D l = _
    rw [hread, he, hK0]
  have hM : preparedParentInheritedQuarticMark D l K = I := by
    have hz := preparedParentInheritedQuarticMark_eq_zero_of_irrelevant D l receiving_zero_irrelevant
    unfold preparedParentInheritedQuarticMark at hz
    rw [receiving_zero_readout] at hz
    unfold preparedParentInheritedQuarticMark
    rw [hread]
    exact hz
  have hQ : printedPreparedQuadraticCorrection D l K = I := by
    unfold printedPreparedQuadraticCorrection
    split_ifs
    · rfl
    · let v := K.localReadout t
      change @JetKernel.trim chartCellSampler _
        ((A.embed l ⟨v.nu, v.slope, 0⟩).add ((preparedParentPrintedQuadraticStencil D l
          (fun w => (t : ℂ) * v.nu w) v.slope).smul (-1))) D l = I
      rw [show v = ⟨0, 0, 0⟩ from hread]
      have hJ : preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * (0 : Fin 2 → ℂ) w)
          0 = I := by
        rw [show (fun w => (t : ℂ) * (0 : Fin 2 → ℂ) w) = 0 from
          funext (fun w => by simp)]
        exact quadraticStencil_zero D l
      change @JetKernel.trim chartCellSampler _
        ((A.embed l ⟨0, 0, 0⟩).add ((preparedParentPrintedQuadraticStencil D l
          (fun w => (t : ℂ) * (0 : Fin 2 → ℂ) w) 0).smul (-1))) D l = I
      rw [he, hJ]
      have hz : I.add (I.smul (-1)) = I := by
        apply JetKernel.ext_value
        funext n a x
        simp [I, JetKernel.add, JetKernel.smul, JetKernel.zero]
      exact (congrArg (fun U : JetKernel chartCellFermi => @JetKernel.trim chartCellSampler _ U D l)
        hz).trans (@JetKernel.IsIrrelevant.trim_eq chartCellSampler _ _
          receiving_zero_irrelevant D l)
  unfold printedPreparedReceivingRepresentative
  rw [show (chartTwoStartUnitCandidate D).rem l K = _ from hR, hM, hQ]
  apply JetKernel.ext_value
  funext n a x
  simp [JetKernel.add, I, JetKernel.zero]

/-- On an already irrelevant carry, preparation leaves the normalized
kernel unchanged, including on the original receiving addresses. -/
theorem printedPreparedReceivingRepresentative_eq_of_irrelevant
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) {κ b s : ℝ}
    (hI : K.IsIrrelevant) (hK : K.FiniteAt κ b s)
    (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) :
    printedPreparedReceivingRepresentative D l K = K := by
  rw [receivingRepresentative_eq_trim_of_zero_readout D l K
    (hI.localReadout_eq_zero hK hκ hb hs (infraredScale D l))]
  exact @JetKernel.IsIrrelevant.trim_eq chartCellSampler _ K hI D l

/-- The receiving preparation preserves a zero low-form class. Its
ordinary readout and both corrections vanish on that class; on the
receiver plateau only the native trim of the original representative
remains. -/
theorem printedPreparedReceivingRepresentative_lowEquivalent_zero_of_finiteAt
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) {κ b s : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) (hK : K.FiniteAt κ b s)
    (h0 : K.LowEquivalent (chartCellSamplingRadius D l) (JetKernel.zero chartCellFermi)) :
    (printedPreparedReceivingRepresentative D l K).LowEquivalent
      (chartCellSamplingRadius D l) (JetKernel.zero chartCellFermi) := by
  let I := JetKernel.zero chartCellFermi
  let t := infraredScale D l
  have hI : I.FiniteAt κ b s := by
    simp [I, JetKernel.FiniteAt, JetKernel.zero_normAt]
  have hread := h0.localReadout_eq_of_finiteAt (chartCellPhysicalWindow D l 0)
    (chartCellSamplingRadius_lt D l) hK hI hκ.le hb hs t
  change K.localReadout t = I.localReadout t at hread
  rw [show I.localReadout t = ⟨0, 0, 0⟩ from receiving_zero_readout t] at hread
  have hK0 : K.add (I.smul (-1)) = K := by
    apply JetKernel.ext_value
    funext n a x
    simp [I, JetKernel.add, JetKernel.smul, JetKernel.zero]
  rw [receivingRepresentative_eq_trim_of_zero_readout D l K hread]
  have htrim := chartCellTrim_subtraction_lowEquivalent_of_finiteAt D l hK hκ hb hs
  have hz : JetKernel.localize chartCellFermi t (K.localReadout t) = I := by
    rw [hread]
    apply JetKernel.ext_value
    funext n a x
    simp [I, JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, jetLocalQuartic,
      JetKernel.onsite, JetKernel.zero]
  rw [hz, hK0] at htrim
  exact htrim.trans h0

/-- A cancelled fresh fast-unary address still represents zero after
the outgoing field division and the receiving preparation. This is the
actual kernel inserted at its inherited address in the next family. -/
theorem printedPreparedFreshSelf_nextRepresentative_lowEquivalent_zero_of_finiteAt
    (D : InfraredShellData) (l : ℕ) (hl : 1 ≤ l) (h : Hist l)
    (hz : ‖KernelChart.z h‖ ≤ 1 / 2) (w ζ : ℂ) (i : JetKernelOneStepCanonicalSelfIndex)
    {κ b s : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s) :
    let K := (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h) i
      (preparedParentPrintedQuarticKernel D l w)).normalize ζ
    K.FiniteAt κ b s →
    (printedPreparedReceivingRepresentative D (l + 1) K).LowEquivalent
      (chartCellSamplingRadius D (l + 1)) (JetKernel.zero chartCellFermi) := by
  intro K hK
  have h0 := (printedPreparedFreshSelf_lowEquivalent_zero D l hl h hz w i).normalize_form ζ
  have hz0 : (JetKernel.zero chartCellFermi).normalize ζ = JetKernel.zero chartCellFermi := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.normalize, JetKernel.zero]
  have hK0 : @JetKernel.LowEquivalent chartCellFermi (chartCellSamplingRadius D l)
      K (JetKernel.zero chartCellFermi) := by
    intro n φ hφ
    exact (h0 n φ hφ).trans (congrArg (fun V : JetKernel chartCellFermi => V.lowForm n φ) hz0)
  exact printedPreparedReceivingRepresentative_lowEquivalent_zero_of_finiteAt D (l + 1) K
    hκ hb hs hK (hK0.mono (receivingSamplingRadius_succ_le D l hl))

/-- In the addressed receiving recursion, a freshly born fast-unary
address has zero class at the next receiver. The bound controls its
normalized raw representative with the same incoming degree reserve. -/
theorem printedPreparedReceivingRoots_freshSelf_lowEquivalent_zero_of_shellControl
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (j : ℕ)
    (Q : JetKernelTreeNormParameters) {c₁ cΓ : ℝ} (hκ : 0 < Q.κ)
    (hz : |z (j + 1)| ≤ 1 / 2) (hout : |z (j + 2)| ≤ 1 / 96)
    (hreserve : (2 * ‖(1 : ℂ) + (z (j + 2) : ℂ)‖) ^ (-(1 / 2 : ℝ)) +
      4 * (Real.sqrt cΓ / Q.ρ) ≤ 1)
    (S : let s : ShellHistory (j + 1) := fun i => (w i, z i)
      JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair
        (preparedParentCellFiniteHistory s)) Q.κ Q.s c₁ cΓ)
    (hFresh : (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1))).FiniteAt Q.κ Q.ρ Q.s)
    (i : JetKernelOneStepCanonicalSelfIndex) :
    let R := printedPreparedReceivingRoots D a w z (j + 1)
    let address : R.Ix := .inr (.inl (i, .inl ()))
    (R.term address).LowEquivalent (chartCellSamplingRadius D (j + 2))
      (JetKernel.zero chartCellFermi) := by
  intro R address
  let s : ShellHistory (j + 1) := fun r => (w r, z r)
  let h := preparedParentCellFiniteHistory s
  let g := (chartTwoStartUnitCandidate D).pair h
  let ζ : ℂ := 1 + (z (j + 2) : ℂ)
  let F := preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1))
  let K := (JetKernel.oneStepCanonicalSelf g i F).normalize ζ
  let G := jetKernelCanonicalIntegration (fun _ => g)
  have hA : G.OneStepEstimate 0 Q.κ Q.ρ Q.s c₁ cΓ jetKernelOneStepSelfConstant (1 / 96) ζ :=
    S.oneStepEstimate Q.ρ _ ζ Q.rho_pos le_rfl
  have hzNorm : ‖KernelChart.z h‖ ≤ 1 / 2 := by
    change ‖(z (j + 1) : ℂ)‖ ≤ 1 / 2
    rwa [Complex.norm_real, Real.norm_eq_abs]
  have houtNorm : ‖ζ - 1‖ ≤ 1 / 96 := by
    simpa only [ζ, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs] using hout
  have hmass := (hA houtNorm hreserve).2 F
  change (∑' k : JetKernelOneStepCanonicalSelfIndex,
    ((JetKernel.oneStepCanonicalSelf g k F).normalize ζ).pretrimNorm Q.κ Q.ρ Q.s) ≤ _ at hmass
  have hK : K.FiniteAt Q.κ Q.ρ (Q.s / 2) :=
    (K.normAt_half_le_pretrimNorm Q.κ Q.ρ Q.s hκ.le Q.scale_pos.le).trans_lt
      ((ENNReal.le_tsum i).trans_lt (hmass.trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFresh)))
  change (printedPreparedReceivingRepresentative D (j + 2) K).LowEquivalent _ _
  exact printedPreparedFreshSelf_nextRepresentative_lowEquivalent_zero_of_finiteAt D (j + 1)
    (Nat.succ_le_succ (Nat.zero_le j)) h hzNorm (w (j + 1)) ζ i
    hκ Q.rho_pos (half_pos Q.scale_pos) hK

end TiltedIsing.Impl.Reference.GMT17Printed
