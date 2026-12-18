-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixLinear
import TiltedIsing.Impl.RG.JetKernelTrimScalar
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # Signed addition through the actual printed receiving preparation -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem carryKernel_smul_unit (d : ℝ) (w : ℂ) :
    preparedParentCarryKernel d w = (preparedParentCarryKernel d 1).smul w := by
  unfold preparedParentCarryKernel
  rw [← JetKernel.ofRelative_smul chartCellFermi (preparedParentCarryRelative d 1) w]
  congr 1
  funext n a x
  rcases n with _ | _ | _ | _ | n <;> simp only [preparedParentCarryRelative, mul_zero]
  split_ifs <;> simp only [preparedParentCarryPairRow, mul_zero]
  ring

private theorem receivingCarry_add (D : InfraredShellData) (l : ℕ)
    {K L : JetKernel chartCellFermi} {κ b : ℝ}
    (hκ : 0 < κ) (hb : 0 < b) (hK : K.FiniteAt κ b (infraredScale D l))
    (hL : L.FiniteAt κ b (infraredScale D l)) :
    preparedParentInheritedQuarticMark D l (K.add L) =
      (preparedParentInheritedQuarticMark D l K).add (preparedParentInheritedQuarticMark D l L) := by
  have ht : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
  let sampler : JetSamplingKernel := chartCellSampler
  unfold preparedParentInheritedQuarticMark
  rw [hK.localReadout_add hL hκ hb ht]
  let d := chartCellSamplingRadius D l
  let x := (K.localReadout (infraredScale D l)).quartic
  let y := (L.localReadout (infraredScale D l)).quartic
  change (preparedParentCarryKernel d (-(2 * (x + y)))).trim D l =
    ((preparedParentCarryKernel d (-(2 * x))).trim D l).add
      ((preparedParentCarryKernel d (-(2 * y))).trim D l)
  rw [carryKernel_smul_unit d (-(2 * (x + y))), carryKernel_smul_unit d (-(2 * x)),
    carryKernel_smul_unit d (-(2 * y))]
  simp only [JetKernel.trim_smul]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.smul, JetKernel.add]
  ring

private theorem receivingStencil_add (D : InfraredShellData) (l : ℕ)
    (c d : Fin 2 → ℂ) (u v : Fin 2 → Fin 2 → ℂ) :
    preparedParentPrintedQuadraticStencil D l (c + d) (u + v) =
      (preparedParentPrintedQuadraticStencil D l c u).add
        (preparedParentPrintedQuadraticStencil D l d v) := by
  unfold preparedParentPrintedQuadraticStencil
  rw [← preparedParentQuadraticRow_add]
  congr 1
  funext w x
  simp only [Pi.add_apply, preparedParentPrintedSineRow]
  ring

private noncomputable def receivingQuadraticPolynomial
    (D : InfraredShellData) (l : ℕ) (v : JetLocalCoefficients) :
    JetKernel chartCellFermi :=
  ((chartTwoStartUnitCandidate D).embed l ⟨v.nu, v.slope, 0⟩).add
    ((preparedParentPrintedQuadraticStencil D l
      (fun w => (infraredScale D l : ℂ) * v.nu w) v.slope).smul (-1))

private theorem receivingQuadraticPolynomial_add
    (D : InfraredShellData) (l : ℕ) (v w : JetLocalCoefficients) :
    receivingQuadraticPolynomial D l (v.add w) =
      (receivingQuadraticPolynomial D l v).add (receivingQuadraticPolynomial D l w) := by
  unfold receivingQuadraticPolynomial
  have he : (⟨(v.add w).nu, (v.add w).slope, 0⟩ : JetLocalCoefficients) =
      (⟨v.nu, v.slope, 0⟩ : JetLocalCoefficients).add ⟨w.nu, w.slope, 0⟩ := by
    simp [JetLocalCoefficients.add]
  have hs : (fun u => (infraredScale D l : ℂ) * (v.add w).nu u) =
      (fun u => (infraredScale D l : ℂ) * v.nu u) +
        (fun u => (infraredScale D l : ℂ) * w.nu u) := by
    funext u
    simp [JetLocalCoefficients.add, mul_add]
  rw [he, KernelChart.item4_embed_add, hs,
    show (v.add w).slope = v.slope + w.slope from rfl, receivingStencil_add]
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.add, JetKernel.smul]
  ring

private theorem receivingQuadraticPolynomial_zero (D : InfraredShellData) (l : ℕ) :
    receivingQuadraticPolynomial D l ⟨0, 0, 0⟩ = JetKernel.zero chartCellFermi := by
  let v : JetLocalCoefficients := ⟨0, 0, 0⟩
  have h : v.add v = v := by simp [v, JetLocalCoefficients.add, Pi.zero_def]
  have he := receivingQuadraticPolynomial_add D l v v
  rw [h] at he
  apply JetKernel.ext_value
  funext n a x
  have hv := congrArg (fun K : JetKernel chartCellFermi => K.value n a x) he
  change (receivingQuadraticPolynomial D l v).value n a x = 0
  change (receivingQuadraticPolynomial D l v).value n a x =
    (receivingQuadraticPolynomial D l v).value n a x +
      (receivingQuadraticPolynomial D l v).value n a x at hv
  linear_combination -hv

private theorem receivingQuadratic_trim_polynomial (D : InfraredShellData) (l : ℕ)
    {K : JetKernel chartCellFermi} {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b)
    (hK : K.FiniteAt κ b (infraredScale D l)) :
    printedPreparedQuadraticCorrection D l K =
      @JetKernel.trim chartCellSampler _ (receivingQuadraticPolynomial D l
        (K.localReadout (infraredScale D l))) D l := by
  classical
  by_cases h : K.IsIrrelevant
  · have ht : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
    rw [printedPreparedQuadraticCorrection_eq_zero_of_irrelevant D l h,
      h.localReadout_eq_zero hK hκ hb ht, receivingQuadraticPolynomial_zero]
    let sampler : JetSamplingKernel := chartCellSampler
    symm
    exact (JetKernel.zero chartCellFermi).trim_eq_zero_of_onsite_quadratic_zeroJets
      (fun _ _ _ _ => rfl) (fun _ _ _ hz => (hz rfl).elim) D l
  · simp only [printedPreparedQuadraticCorrection, ite_eq_right h, receivingQuadraticPolynomial]

/-- The printed receiving map distributes over signed addition on the
finite-norm carrier. The quadratic correction reads the summed kernel,
including when the sum is irrelevant. -/
theorem printedPreparedReceivingRepresentative_add_of_finiteAt :
    ∃ cap : ℝ, 0 < cap ∧ ∀ (D : InfraredShellData) (l : ℕ) {κ b : ℝ},
      0 < κ → κ ≤ cap → 0 < b →
      ∀ (K L : JetKernel chartCellFermi),
        K.FiniteAt κ b (infraredScale D l) →
        L.FiniteAt κ b (infraredScale D l) →
          printedPreparedReceivingRepresentative D l (K.add L) =
            (printedPreparedReceivingRepresentative D l K).add
              (printedPreparedReceivingRepresentative D l L) := by
  obtain ⟨cap, hc, H⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  refine ⟨cap, hc, ?_⟩
  intro D l κ b hκ hcap hb K L hK hL
  let A := chartTwoStartUnitCandidate D
  let t := infraredScale D l
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let sampler : JetSamplingKernel := chartCellSampler
  have hV (v : JetLocalCoefficients) : (receivingQuadraticPolynomial D l v).FiniteAt κ b t := by
    obtain ⟨C, _, hC⟩ := A.sineEmbed_normAt_le_at_scale rfl l κ b
    let w : JetLocalCoefficients := ⟨v.nu, v.slope, 0⟩
    have he : (A.embed l w).FiniteAt κ b t := (hC w).trans_lt ENNReal.ofReal_lt_top
    exact he.add ((H D l κ b hκ.le hcap _ _).smul _) ht.le
  have hQ : printedPreparedQuadraticCorrection D l (K.add L) =
      (printedPreparedQuadraticCorrection D l K).add (printedPreparedQuadraticCorrection D l L) := by
    rw [receivingQuadratic_trim_polynomial D l hκ hb (hK.add hL ht.le),
      receivingQuadratic_trim_polynomial D l hκ hb hK, receivingQuadratic_trim_polynomial D l hκ hb hL,
      hK.localReadout_add hL hκ hb ht, receivingQuadraticPolynomial_add]
    exact JetKernel.trim_add_of_finiteAt (hV _) (hV _) hκ hb ht D l (chartCellSampler_valid D l)
  let rem (U : JetKernel chartCellFermi) : JetKernel chartCellFermi := A.rem l U
  have hR : rem (K.add L) = (rem K).add (rem L) :=
    A.item4_rem_add_of_finiteAt hK hL hκ hb l rfl (chartCellSampler_valid D l)
  have hC := receivingCarry_add D l hκ hb hK hL
  let carry := preparedParentInheritedQuarticMark D l
  let quad := printedPreparedQuadraticCorrection D l
  change ((rem (K.add L)).add (carry (K.add L))).add (quad (K.add L)) =
    (((rem K).add (carry K)).add (quad K)).add (((rem L).add (carry L)).add (quad L))
  have hC' : carry (K.add L) = (carry K).add (carry L) := hC
  have hQ' : quad (K.add L) = (quad K).add (quad L) := hQ
  rw [hR, hC', hQ']
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernel.add]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
