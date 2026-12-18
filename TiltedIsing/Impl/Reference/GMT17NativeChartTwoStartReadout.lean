-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartTwoStartLine
public import TiltedIsing.Impl.RG.JetKernelFiniteInputSpace
public import TiltedIsing.Impl.Reference.GMT17NativeChartOutgoingDivisor
public import TiltedIsing.Impl.Reference.GMT17NativeChartSecondPreparation
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import Mathlib.Tactic

/-! # Local readouts with the full two-start subtraction

The second-shell probe uses the common chart input and line, and
changes the centered kinetic subtraction to the two-start native
symbol. The signed correction is present in every branching term.
This probe isolates the full insertion's contribution independently
of reassembly of the native grouped packets.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem chartFoldedKinetic_value_of_degree_ne (z : ℂ) (n : ℕ) (hn : n ≠ 2)
    (a : Fin n → JetLeg) (x : Fin n → Position) :
    (chartFoldedKinetic z).value n a x = 0 := by
  have h (ω : Fin 2) : (chartFoldedKineticComponent ω z).value n a x = 0 := by
    change jetAntisymmetrize _ n a x = _
    rcases n with _ | _ | _ | n <;> simp_all [jetAntisymmetrize, jetRestoreRelative]
  simp [chartFoldedKinetic, JetKernel.finSum, h]

/-- The full subtraction adds the other physical start to the
one-start symbol, before normalization of the prepared kernel. -/
noncomputable def chartSecondTwoStartInput (h : Hist 1) (V : JetKernel chartCellFermi) :
    JetKernel chartCellFermi :=
  let z := KernelChart.z h
  ((V.add ((chartFoldedKinetic z).smul (-2))).normalize (1 + z)).add
    (jetLocalQuartic chartCellFermi (h (Fin.last 1)).1.2.2)

/-- The signed defect between the centered prepared input and the
two-start prepared input. The factor two is the one checked by
`chartCellMultiplier_oldUnits_mul_native_kinetic`. -/
noncomputable def chartSecondTwoStartDefect (D : InfraredShellData) (z : ℂ) :
    JetKernel chartCellFermi :=
  (chartSecondInputDefect D z).add ((chartFoldedKinetic z).normalize (1 + z))

/-- An exact input identity including the additional physical start. -/
theorem chartRestart_input_eq_twoStarts_add_defect (D : InfraredShellData)
    (h : Hist 1) (V : JetKernel chartCellFermi) :
    (chartCellCandidate D).input h V =
      (chartSecondTwoStartInput h V).add (chartSecondTwoStartDefect D (KernelChart.z h)) := by
  rw [chartSecondInput_eq_folded_add_defect]
  apply JetKernel.ext_value
  funext n l x
  simp only [chartSecondFoldedInput, chartSecondTwoStartInput, chartSecondTwoStartDefect,
    JetKernel.add, JetKernel.normalize, JetKernel.smul]
  ring

private theorem chartTwoStartDefect_value_of_degree_ne (D : InfraredShellData) (z : ℂ)
    (n : ℕ) (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Position) :
    (chartSecondTwoStartDefect D z).value n a x = 0 := by
  simp [chartSecondTwoStartDefect, JetKernel.add, JetKernel.normalize,
    chartSecondInputDefect_value_eq_zero_of_degree_ne _ _ _ hn,
    chartFoldedKinetic_value_of_degree_ne _ _ hn]

/-- The full defect's exact direct contribution to the ratio and the
quartic in the normalized input. -/
theorem chartTwoStartDefect_readouts_of_finiteAt (D : InfraredShellData) (z : ℂ)
    {κ b s : ℝ} (hκ : 0 < κ) (hb : 0 < b) (hs : 0 < s)
    (hf : (chartFoldedKinetic z).FiniteAt κ b s)
    (hc : ((chartCellCandidate D).kin 1 z).FiniteAt κ b s)
    (hE : (chartSecondInputDefect D z).FiniteAt κ b s)
    (hN : ((chartFoldedKinetic z).normalize (1 + z)).FiniteAt κ b s) :
    let E := chartSecondTwoStartDefect D z
    (E.localReadout s).slope 0 0 / chartCellUnit 0 0 = z / (1 + z) ∧
      (E.localReadout s).quartic = 0 := by
  intro E
  constructor
  · have h0 := chartSecondInputDefect_slope_of_finiteAt D z hκ hb hs hf hc 0 0
    have hd := congrArg (fun v : JetFlowLocalVector => v.2.1 0 0)
      ((chartFoldedKinetic z).localReadout_normalize (1 + z) s)
    change (((chartFoldedKinetic z).normalize (1 + z)).localReadout s).slope 0 0 =
      (1 + z)⁻¹ * ((chartFoldedKinetic z).localReadout s).slope 0 0 at hd
    change (((chartSecondInputDefect D z).add
      ((chartFoldedKinetic z).normalize (1 + z))).localReadout s).slope 0 0 /
        chartCellUnit 0 0 = _
    rw [hE.localReadout_add hN hκ hb hs]
    change (((chartSecondInputDefect D z).localReadout s).slope 0 0 +
      (((chartFoldedKinetic z).normalize (1 + z)).localReadout s).slope 0 0) /
        chartCellUnit 0 0 = _
    rw [h0, zero_add, hd]
    rw [mul_div_assoc, chartFoldedKinetic_readRatio, div_eq_mul_inv, mul_comm]
  · change E.symbol 3 id 0 = 0
    simp [JetKernel.symbol, E, chartTwoStartDefect_value_of_degree_ne _ _ _ (by decide : 4 ≠ 2)]

/-- The two preparations give exactly the same unary contraction with
positive retained degree. The vertex weights agree before the position,
color and selected-occurrence sums. -/
theorem chartTwoStartDefect_selfPart (D : InfraredShellData)
    (h : Hist 1) (V : JetKernel chartCellFermi) :
    let G := jetKernelCanonicalIntegration (fun _ => (chartCellCandidate D).pair h)
    G.selfPart 1 ((chartCellCandidate D).input h V) =
      G.selfPart 1 (chartSecondTwoStartInput h V) := by
  intro G
  have he (n : ℕ) (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Position) :
      ((chartCellCandidate D).input h V).value n a x =
        (chartSecondTwoStartInput h V).value n a x := by
    rw [chartRestart_input_eq_twoStarts_add_defect]
    change (chartSecondTwoStartInput h V).value n a x +
      (chartSecondTwoStartDefect D (KernelChart.z h)).value n a x = _
    rw [chartTwoStartDefect_value_of_degree_ne _ _ _ hn, add_zero]
  apply JetKernel.ext_value
  funext n a x
  apply tsum_congr
  intro i
  let g := (chartCellCandidate D).pair h
  let d := i.datum
  have hd : (d.family.words 0).length ≠ 2 := by
    have ht := d.total_degree
    simp only [Fin.sum_univ_one] at ht
    rw [d.length]
    have hp : 0 < d.pairs := i.pairs_pos
    have hx : 2 ≤ d.external := d.nonconstant
    omega
  let P : Fin 1 → JetKernel chartCellFermi := fun _ => (chartCellCandidate D).input h V
  let Q : Fin 1 → JetKernel chartCellFermi := fun _ => chartSecondTwoStartInput h V
  have hm : jetKernelOneStepMaskedInput d.family d.mask P =
      jetKernelOneStepMaskedInput d.family d.mask Q := by
    funext k β y
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    unfold jetKernelOneStepMaskedInput
    split_ifs
    · exact he _ hd β y
    · rfl
  change (JetKernel.oneStepColorContraction g 1 d P).value n a x =
    (JetKernel.oneStepColorContraction g 1 d Q).value n a x
  by_cases hn : n = d.external
  · subst n
    calc
      _ = jetKernelOneStepAlternatingContraction d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask P) a x :=
        JetKernel.oneStepColorContraction_value g 1 d P a x
      _ = jetKernelOneStepAlternatingContraction d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask Q) a x := by rw [hm]
      _ = _ := (JetKernel.oneStepColorContraction_value g 1 d Q a x).symm
  · exact (jetCanonicalSelf_value_eq_zero_of_ne g i (P 0) n a x hn).trans
      (jetCanonicalSelf_value_eq_zero_of_ne g i (Q 0) n a x hn).symm

/-- Difference of the two measured readouts on the same second-shell
input and the same line. In the ratio residual the full preparation
contributes exactly `z / (1 + z)`. In the raw quartic only branching
can contribute. The beta test uses the outgoing ratio on each branch. -/
theorem chartTwoStartStep_readouts_of_finiteAt (D : InfraredShellData)
    (h : Hist 1) (V : JetKernel chartCellFermi)
    {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b) :
    let C := chartCellCandidate D
    let t := infraredScale D 2
    let z := KernelChart.z h
    let E := chartSecondInputDefect D z
    let F := chartFoldedKinetic z
    let P := C.input h V
    let P' : JetKernel C.p := chartSecondTwoStartInput h V
    let G := jetKernelCanonicalIntegration (fun _ => C.pair h)
    let T := G.branchingPart 1 P
    let T' := G.branchingPart 1 P'
    let r := C.read h (C.step h V)
    let r' := C.read h (G.integration 1 P')
    F.FiniteAt κ b t → (C.kin 1 z).FiniteAt κ b t →
      E.FiniteAt κ b t → (F.normalize (1 + z)).FiniteAt κ b t →
      P'.FiniteAt κ b t → (G.selfPart 1 P').FiniteAt κ b t →
      T.FiniteAt κ b t → T'.FiniteAt κ b t →
      let d := ((T.localReadout t).slope 0 0 - (T'.localReadout t).slope 0 0) /
        chartCellUnit 0 0
      let e := (T.localReadout t).quartic - (T'.localReadout t).quartic
      r.2.1 - r'.2.1 = z / (1 + z) + d ∧
      r.1.quartic - r'.1.quartic = e ∧
      (‖r.2.1‖ ≤ 1 / 2 → ‖r'.2.1‖ ≤ 1 / 2 →
        ‖r.2.2 / 2 - r'.2.2 / 2‖ ≤ 2 * ‖e‖ +
          8 * ‖r'.1.quartic‖ * ‖z / (1 + z) + d‖) := by
  intro C t z E F P P' G T T' r r' hf hc hE hN hP' hS hT hT' d e
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let E' : JetKernel C.p := chartSecondTwoStartDefect D z
  have he : E'.FiniteAt κ b t := hE.add hN ht.le
  have he₀ : @JetKernel.FiniteAt C.p E' κ b t := he
  have hP : P = P'.add E' := chartRestart_input_eq_twoStarts_add_defect D h V
  have hPf : P.FiniteAt κ b t := hP.symm ▸ hP'.add he ht.le
  have hself : G.selfPart 1 P = G.selfPart 1 P' := chartTwoStartDefect_selfPart D h V
  let S := G.selfPart 1 P'
  have hh : r.1 = ((P.add S).add T).localReadout t := by
    change ((P.add (G.selfPart 1 P)).add T).localReadout t = _
    rw [hself]
  have hh' : r'.1 = ((P'.add S).add T').localReadout t := rfl
  rw [(hPf.add hS ht.le).localReadout_add hT hκ hb ht,
    hPf.localReadout_add hS hκ hb ht, hP, hP'.localReadout_add he hκ hb ht] at hh
  rw [(hP'.add hS ht.le).localReadout_add hT' hκ hb ht,
    hP'.localReadout_add hS hκ hb ht] at hh'
  obtain ⟨hEz, hEq⟩ := chartTwoStartDefect_readouts_of_finiteAt D z hκ hb ht hf hc hE hN
  change (E'.localReadout t).slope 0 0 / chartCellUnit 0 0 = z / (1 + z) at hEz
  change (E'.localReadout t).quartic = 0 at hEq
  have hz : r.2.1 - r'.2.1 = z / (1 + z) + d := by
    change r.1.slope 0 0 / chartCellUnit 0 0 - r'.1.slope 0 0 / chartCellUnit 0 0 = _
    rw [hh, hh', ← hEz]
    simp only [JetLocalCoefficients.add, d]
    ring
  have hq : r.1.quartic - r'.1.quartic = e := by
    rw [hh, hh']
    simp only [JetLocalCoefficients.add, hEq, add_zero, e]
    ring
  refine ⟨hz, hq, fun hzr hzr' => ?_⟩
  let u := (h (Fin.last 1)).1.2.2
  have hbnd := chartQuarticIncrement_sub_le_of_outgoingRatios r.1.quartic r'.1.quartic
    r.2.1 r'.2.1 u hzr hzr'
  change ‖r.2.2 - r'.2.2‖ ≤ _ at hbnd
  rw [hz, hq] at hbnd
  rw [← sub_div, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  exact (div_le_div_of_nonneg_right hbnd (by norm_num)).trans_eq (by ring)

end TiltedIsing.Impl.Reference.GMT17Native
