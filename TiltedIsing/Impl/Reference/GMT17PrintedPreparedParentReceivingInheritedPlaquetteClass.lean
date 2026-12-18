-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuadraticSeed
import TiltedIsing.Impl.Reference.GMT17NativeChartInnerSupport
import TiltedIsing.Impl.Reference.GMT17NativeChartShellMultiplier
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CoefficientRgSampledExteriorWickIntegration
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import TiltedIsing.Impl.RG.JetKernelTruncation
import TiltedIsing.Impl.RG.JetKernelUntrimmedSeries
import Mathlib.Tactic

/-! # The inherited plaquette's quartic subtraction in its next contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal ContDiff

private noncomputable def quarticPart (K : JetKernel chartCellFermi) : JetKernel chartCellFermi where
  value n a x := if n = 4 then K.value n a x else 0
  antisymmetric n a x π := by by_cases h : n = 4 <;> simp [h, K.antisymmetric]
  support n a h x := by by_cases hn : n = 4 <;> simp [hn, K.support n a h x]
  translate n a x z := by by_cases h : n = 4 <;> simp [h, K.translate]

private theorem quarticPart_finiteAt {K : JetKernel chartCellFermi} {κ b s : ℝ}
    (h : K.FiniteAt κ b s) : (quarticPart K).FiniteAt κ b s := by
  change (quarticPart K).normAt κ b s < ⊤
  have hle : (quarticPart K).normAt κ b s ≤ K.normAt κ b s := by
    rw [JetKernel.normAt_eq_coefficientMass, JetKernel.normAt_eq_coefficientMass]
    apply ENNReal.tsum_le_tsum
    intro i
    by_cases hn : i.1 + 2 = 4
    · simp [JetKernel.coefficientNormMass, quarticPart, hn]
    · simp [JetKernel.coefficientNormMass, quarticPart, hn]
  exact hle.trans_lt h

private theorem onePair_quarticPart_lowForm (g : JetKernelOneStepPairingData chartCellFermi)
    (K : JetKernel chartCellFermi) (i : PrintedPreparedPlaquetteOnePair)
    {R : ℝ} (φ : JetLowFamily R 2) :
    (JetKernel.oneStepCanonicalSelf g i.val (quarticPart K)).lowForm 0 φ =
      (JetKernel.oneStepCanonicalSelf g i.val K).lowForm 0 φ := by
  let d := i.val.datum
  have hd : d.external = 2 := (plaquetteOnePair_degrees i).2
  have hp : d.pairs = 1 := (plaquetteOnePair_degrees i).1
  have hn : (d.family.words 0).length = 4 := by
    rw [jetKernelOneStep_single_word_length d.family]
    change d.pairs + d.pairs + d.external = 4
    rw [hp, hd]
  have hM :
      jetKernelOneStepMaskedInput d.family d.mask (fun _ => quarticPart K) =
        jetKernelOneStepMaskedInput d.family d.mask (fun _ => K) := by
    funext a b y
    have ha : a = 0 := Fin.eq_zero a
    subst a
    unfold jetKernelOneStepMaskedInput
    split
    · exact if_pos hn
    · rfl
  have hV (a : Fin d.external → JetLeg) (x : Fin d.external → Position) :
      (JetKernel.oneStepCanonicalSelf g i.val (quarticPart K)).value d.external a x =
        (JetKernel.oneStepCanonicalSelf g i.val K).value d.external a x := by
    change (JetKernel.oneStepColorContraction g 1 d (fun _ => quarticPart K)).value _ a x =
      (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value _ a x
    rw [JetKernel.oneStepColorContraction_value, JetKernel.oneStepColorContraction_value, hM]
  have hV' : (JetKernel.oneStepCanonicalSelf g i.val (quarticPart K)).value 2 =
      (JetKernel.oneStepCanonicalSelf g i.val K).value 2 := by
    exact Eq.ndrec (motive := fun n =>
      (JetKernel.oneStepCanonicalSelf g i.val (quarticPart K)).value n =
        (JetKernel.oneStepCanonicalSelf g i.val K).value n)
      (funext fun a => funext fun x => hV a x) hd
  simp only [JetKernel.lowForm, Nat.zero_add, hV']

private theorem inheritedPlaquette_prepared_quartic_class
    (D : InfraredShellData) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (K : JetKernel chartCellFermi) (hK : K.FiniteAt (Real.sqrt 2 * κ) b (infraredScale D 1))
    (hJ : (preparedParentPrintedQuarticKernel D 1
        (-(2 * (K.localReadout (infraredScale D 1)).quartic))).FiniteAt κ b (infraredScale D 1)) :
    (quarticPart (printedPreparedReceivingRepresentative D 1 K)).LowEquivalent
      (chartCellSamplingRadius D 1)
      (quarticPart (K.add (preparedParentPrintedQuarticKernel D 1
        (-(2 * (K.localReadout (infraredScale D 1)).quartic))))) := by
  let s := infraredScale D 1
  let w := -(2 * (K.localReadout s).quartic)
  let J := preparedParentPrintedQuarticKernel D 1 w
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hκ' : κ ≤ Real.sqrt 2 * κ := by
    have h : (1 : ℝ) ≤ Real.sqrt 2 := by norm_num
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h hκ.le
  have hK' : K.FiniteAt κ b s :=
    (K.normAt_le_of_spatialWeight_le (ρ := b) hs.le hκ').trans_lt hK
  intro n φ hφ
  by_cases hn : n = 2
  · subst n
    let A := chartTwoStartUnitCandidate D
    let M := preparedParentInheritedQuarticMark D 1 K
    have hleft : (printedPreparedReceivingRepresentative D 1 K).value 4 =
        ((A.rem 1 K).add M).value 4 := by
      funext a x
      simp only [printedPreparedReceivingRepresentative, JetKernel.add,
        receivingQuadratic_value_eq_zero_of_ne_two D 1 K 4 (by decide), add_zero, A, M]
    have H := preparedParentInheritedQuartic_lowForm_of_finiteAt_rate κ hκ D 1 le_rfl
      b hb K hK le_rfl φ hφ
    change ((A.rem 1 K).add M).lowForm 2 φ = K.lowForm 2 φ + J.lowForm 2 φ at H
    rw [← hK'.lowForm_add hJ hκ.le (zero_lt_one.trans_le hb) hs 2 φ hφ] at H
    simp only [JetKernel.lowForm, quarticPart, show 2 + 2 = 4 by decide, if_true, hleft] at H ⊢
    exact H
  · have hfour : n + 2 ≠ 4 := by omega
    simp only [JetKernel.lowForm, quarticPart, hfour, if_false]

private theorem chartInner_onePair_quarticClass (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {κ b c₁ cΓ : ℝ} (hb : 0 < b)
    (G : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h)
      κ (infraredScale D j) c₁ cΓ)
    (K L : JetKernel chartCellFermi) (hK : K.FiniteAt κ b (infraredScale D j))
    (hL : L.FiniteAt κ b (infraredScale D j))
    (hclass : (quarticPart K).LowEquivalent (chartCellSamplingRadius D j) (quarticPart L))
    (i : PrintedPreparedPlaquetteOnePair) (q : Probe (j + 1) 2) :
    (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h) i.val K).lowForm 0
        (preparedParentCellProbe D q) =
      (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h) i.val L).lowForm 0
        (preparedParentCellProbe D q) := by
  let R := chartCellSamplingRadius D j
  let z := KernelChart.z h
  let F (w : Fin 2) := chartCellMultiplier j z w
  have hz' : 1 + z ≠ 0 := by
    intro he
    have hh : z = -1 := by linear_combination he
    change ‖z‖ < 1 at hz
    simp [hh] at hz
  have hF (w : Fin 2) : ContDiff ℝ ∞ (F w) := by
    have he : F w = fun q => chartOldUnitMultiplier j z w q * (1 + z) := by
      funext q
      simp [F, chartOldUnitMultiplier, mul_assoc, hz']
    rw [he]
    exact (chartOldUnitMultiplier_contDiff j hz w).mul contDiff_const
  have hR : R < Real.pi := (chartCellSamplingRadius_lt D j).trans
    (by linarith [Real.pi_pos])
  have hsupp (w : Fin 2) (q : ℂ) (hq : F w (q.re, q.im) ≠ 0) :
      q ∈ Metric.closedBall (0 : ℂ) R := by
    rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq]
    change momentumNorm (q.re, q.im) ≤ chartCellSamplingRadius D j
    exact chartCellMultiplier_inner_on_plateau D hj z w hq
  have H := jetWickCanonicalDatum_lowEquivalentOn (r := 0) hR (isCompact_closedBall 0 R)
    (fun q hq => by simpa only [Metric.mem_closedBall, dist_zero_right] using hq)
    F hF hsupp hb G i.val.datum (fun _ => quarticPart K) (fun _ => quarticPart L)
    (fun _ => quarticPart_finiteAt hK) (fun _ => quarticPart_finiteAt hL)
    (fun _ => JetKernel.lowEquivalentOn_closedBall_iff.mpr hclass)
  have hForm := ((JetKernel.lowEquivalentOn_closedBall_iff.mp H).mono
    (receivingSamplingRadius_succ_le D j hj)) 0 (preparedParentCellProbe D q)
    (preparedParentCellProbe_summableFirst D (by omega) q)
  change (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h) i.val
      (quarticPart K)).lowForm 0 _ =
    (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h) i.val
      (quarticPart L)).lowForm 0 _ at hForm
  let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
  let φ := preparedParentCellProbe D q
  exact (onePair_quarticPart_lowForm g K i φ).symm.trans
    (hForm.trans (onePair_quarticPart_lowForm g L i φ))

private theorem chartInner_self_dropLocal (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ ≤ 1 / 2)
    {κ b c₁ cΓ : ℝ} (hb : 0 < b)
    (G : JetKernelTreeShellControl ((chartTwoStartUnitCandidate D).pair h)
      κ (infraredScale D j) c₁ cΓ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / b) ≤ 1)
    (K : JetKernel chartCellFermi) (hK : K.FiniteAt κ b (infraredScale D j))
    (w : ℂ) (hJ : (preparedParentPrintedQuarticKernel D j w).FiniteAt κ b (infraredScale D j))
    (i : JetKernelOneStepCanonicalSelfIndex) (q : Probe (j + 1) 2) :
    let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
    let J := preparedParentPrintedQuarticKernel D j w
    (JetKernel.oneStepCanonicalSelf g i (K.add J)).lowForm 0 (preparedParentCellProbe D q) =
      (JetKernel.oneStepCanonicalSelf g i K).lowForm 0 (preparedParentCellProbe D q) := by
  intro g J
  let s := infraredScale D j
  let S : JetKernelTreeShellControl g κ s c₁ cΓ := G
  let Q : JetKernelTreeNormParameters := ⟨κ, b, s, hb, S.scale_pos⟩
  let C := JetKernel.oneStepCanonicalSelf (p := chartCellFermi) g i
  let φ := preparedParentCellProbe D q
  have hφ := preparedParentCellProbe_summableFirst D (by omega : 1 ≤ j + 1) q
  have hadd := S.vertex_update_add b hb i.datum (fun _ => K) (0 : Fin 1) K J
    (fun _ => hK) hK hJ
  have hu (X : JetKernel chartCellFermi) :
      Function.update (fun _ : Fin 1 => K) 0 X = fun _ => X := by
    funext k
    rw [Fin.eq_zero k, Function.update_self]
  simp only [hu] at hadd
  change C (K.add J) = (C K).add (C J) at hadd
  have hnorm (U : JetKernel chartCellFermi) (hU : U.FiniteAt κ b s) :
      (C U).FiniteAt κ b (s / 2) := by
    let V : JetKernelFiniteInputSpace chartCellFermi Q := ⟨U, hU⟩
    have H := S.selfNormalized_pretrim_le Q 0 1 (by norm_num) (by simp)
      hreserve i (fun _ => V)
    rw [S.vertexNormalized_unary_apply Q i.datum 1 V] at H
    have hOne : (C U).normalize 1 = C U := by
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.normalize]
    change ((C U).normalize 1).pretrimNorm κ b s ≤ _ at H
    rw [hOne] at H
    exact (C U).finiteAt_half_of_pretrimNorm_lt_top S.kappa_nonneg S.scale_pos.le
      (H.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by simp)))
  have hJzero := ((printedPreparedFreshSelf_lowEquivalent_zero D j hj h hz w i).mono
    (receivingSamplingRadius_succ_le D j hj)) 0 φ hφ
  have hzero : (JetKernel.zero chartCellFermi).lowForm 0 φ = 0 := by
    simp [JetKernel.lowForm, JetKernel.zero]
  have hJtest : (C J).lowForm 0 φ = 0 := hJzero.trans hzero
  change (C (K.add J)).lowForm 0 φ = (C K).lowForm 0 φ
  rw [hadd, (hnorm K hK).lowForm_add (hnorm J hJ) S.kappa_nonneg hb (half_pos S.scale_pos)
    0 φ hφ, hJtest, add_zero]

private theorem onePair_normalize_lowForm (g : JetKernelOneStepPairingData chartCellFermi)
    (K : JetKernel chartCellFermi) (z : ℝ) (i : PrintedPreparedPlaquetteOnePair)
    {R : ℝ} (φ : JetLowFamily R 2) :
    (JetKernel.oneStepCanonicalSelf g i.val (K.normalize (1 + (z : ℂ)))).lowForm 0 φ =
      rescaleEven z 1 * (JetKernel.oneStepCanonicalSelf g i.val K).lowForm 0 φ := by
  have hpart : quarticPart (K.normalize (1 + (z : ℂ))) =
      quarticPart (K.smul (rescaleEven z 1)) := by
    apply JetKernel.ext_value
    funext n a x
    by_cases hn : n = 4
    · subst n
      simp [quarticPart, JetKernel.normalize, JetKernel.smul, rescaleEven, inv_pow, Complex.ofReal_add]
    · simp [quarticPart, hn]
  rw [← onePair_quarticPart_lowForm g (K.normalize (1 + (z : ℂ))) i φ, hpart,
    onePair_quarticPart_lowForm g (K.smul (rescaleEven z 1)) i φ]
  have h := JetKernel.oneStepColorContraction_smul_inputs g i.val.datum
    (fun _ => K) (fun _ => rescaleEven z 1)
  rw [Fin.prod_univ_one] at h
  change JetKernel.oneStepCanonicalSelf g i.val (K.smul (rescaleEven z 1)) =
    (JetKernel.oneStepCanonicalSelf g i.val K).smul (rescaleEven z 1) at h
  rw [h, JetKernel.lowForm_smul]

/-- In the actual finite inherited fast sum, the incoming prepared
four-leg kernel can be evaluated as its normalized bare plaquette and
its signed local quartic subtraction. That subtraction has zero
one-pair test on the outgoing plateau, so only the normalized bare
plaquette contributes. -/
theorem printedPreparedShellOnePlaquette_inheritedFast_replace (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 →
      ∀ (i : PrintedPreparedPlaquetteOnePair) (q : Probe 2 2),
      let R := printedPreparedShellOneSeed D a z
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let B := printedPreparedBareTerm a .plaquette
      (JetKernel.oneStepCanonicalSelf g i.val (R.term (.inl .plaquette))).lowForm 0
          (preparedParentCellProbe D q) =
        rescaleEven z 1 * (JetKernel.oneStepCanonicalSelf g i.val B).lowForm 0
          (preparedParentCellProbe D q) := by
  obtain ⟨cap₁, bMin, hcap₁, hbMin, hseed⟩ := printedPreparedShellOneSeed_joinedMass D
  obtain ⟨_, cap₂, _, hcap₂, hJ⟩ := preparedParentPrintedQuarticKernel_normAt_le
  obtain ⟨c₁, cΓ, cap₃, _, _, hcap₃, hShell⟩ := chartTwoStartUnit_sineBranchShellControl D
  let b := max bMin (32 * Real.sqrt (2 * cΓ) + 1)
  have hb : 1 ≤ b := hbMin.trans (le_max_left _ _)
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  have hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 := by
    rw [norm_one, mul_one]
    have ha : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 7 / 8 := by
      rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)), ← Real.sqrt_eq_rpow, ← one_div,
        div_le_iff₀ (by positivity)]
      have h : (8 / 7 : ℝ) ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
      linarith
    have hx : 4 * (Real.sqrt (2 * cΓ) / b) ≤ 1 / 8 := by
      rw [← mul_div_assoc, div_le_iff₀ hb₀]
      have h : 32 * Real.sqrt (2 * cΓ) + 1 ≤ b := le_max_right _ _
      linarith
    linarith
  let κ := min (cap₁ / 2) (min (cap₂ / 2) cap₃)
  let k := κ * Real.sqrt (Real.sqrt 2)
  have hκ : 0 < κ := lt_min (by positivity) (lt_min (by positivity) hcap₃)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkk : k ≤ κ * 2 := by
    have h : Real.sqrt (Real.sqrt 2) ≤ 2 :=
      (Real.sqrt_le_sqrt (show Real.sqrt 2 ≤ 2 by norm_num)).trans (by norm_num)
    exact mul_le_mul_of_nonneg_left h hκ.le
  have hk₁ : k ≤ cap₁ := by
    have h : κ ≤ cap₁ / 2 := min_le_left _ _
    linarith
  have hk₂ : k ≤ cap₂ := by
    have h : κ ≤ cap₂ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  obtain ⟨A, r, _, hr, hseed⟩ := hseed k b hk hk₁ (le_max_left _ _)
  refine ⟨r, hr, ?_⟩
  intro a w z ha hz i q R s g B
  let K := B.normalize (1 + (z : ℂ))
  let t := infraredScale D 1
  let h := preparedParentCellFiniteHistory s
  let wJ := -(2 * (K.localReadout t).quartic)
  let J := preparedParentPrintedQuarticKernel D 1 wJ
  let C := chartTwoStartUnitCandidate D
  let ζ : ℂ := 1 + KernelChart.z h
  have hZ : KernelChart.z h = (z : ℂ) := rfl
  have hguard : ‖KernelChart.z h‖ ≤ 1 / 2 := by
    rw [hZ, Complex.norm_real, Real.norm_eq_abs]
    exact hz.trans (by norm_num)
  have hζ : ζ ≠ 0 := GMT17NativeShell.one_add_ne_zero_of_small hguard
  have hζ₂ : ‖ζ‖ ≤ 2 := by
    have hh := norm_add_le (1 : ℂ) (KernelChart.z h)
    rw [norm_one] at hh
    change ‖ζ‖ ≤ 2
    linarith
  obtain ⟨S⟩ := hShell hκ.le ((min_le_right _ _).trans (min_le_right _ _))
    (by decide : 1 ≤ 1) h hguard
  have G := rescalePairing_shellControl S.shell ζ 2 (by norm_num) hζ₂
  rw [C.rescale_oldUnitPair h hζ] at G
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let i₀ : R.Ix := .inl .plaquette
  let U := R.term i₀
  let N (i : R.Ix) := wickJoinedNormAt (R.term i) k b t
  have hN : (∑' i, N i) < ⊤ := (hseed a z ha hz).2.2.trans_lt ENNReal.ofReal_lt_top
  have hU : U.FiniteAt k b t :=
    (wickNormAt_le_joinedNormAt U k b t hk.le ht.le).trans_lt
      ((ENNReal.le_tsum (f := N) i₀).trans_lt hN)
  have hJ' : J.FiniteAt k b t := (hJ D 1 le_rfl k b hk₂ _).trans_lt ENNReal.ofReal_lt_top
  have hL : (K.add J).FiniteAt k b t :=
    (JetKernel.add_normAt_le K J k b t ht.le).trans_lt
      (ENNReal.add_lt_top.mpr ⟨barePlaquette_normalized_finiteAt a z k b t, hJ'⟩)
  have hClass := inheritedPlaquette_prepared_quartic_class D hk hb K
    (barePlaquette_normalized_finiteAt a z (Real.sqrt 2 * k) b t) hJ'
  have hUclass : (quarticPart U).LowEquivalent (chartCellSamplingRadius D 1) (quarticPart (K.add J)) :=
    hClass
  have hreplace := chartInner_onePair_quarticClass D le_rfl h (hguard.trans_lt (by norm_num))
    hb₀ G U (K.add J) hU hL hUclass i q
  have hdrop := chartInner_self_dropLocal D le_rfl h hguard hb₀ G hreserve K
    (barePlaquette_normalized_finiteAt a z k b t) wJ hJ' i.val q
  exact hreplace.trans (hdrop.trans (onePair_normalize_lowForm g B z i _))

/-- The complete outgoing inherited plaquette fibre in degree two
has its printed carry and a single field-normalization factor times
the finite native one-pair sum of the raw bare vertex. -/
theorem printedPreparedShellOnePlaquette_output_hasSum_carry_add_raw (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a w z : ℝ), |a| < r → |z| ≤ 1 / 96 → ∀ q : Probe 2 2,
      let R := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => BareEndpoint.plaquette⟩
      let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
      let past : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
      let K := preparedParentPrintedQuarticKernel D 1 (w : ℂ)
      let g := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
      let O := (R.insert K).contract g
      HasSum (fun i :
        {i : O.Ix // printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)} =>
          (O.term i.val).lowForm 0 (preparedParentCellProbe D q))
        ((printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
            (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)) +
          rescaleEven z 1 * ∑ i : PrintedPreparedPlaquetteOnePair,
            (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a .plaquette)).lowForm 0
              (preparedParentCellProbe D q)) := by
  obtain ⟨r₁, hr₁, H⟩ := printedPreparedShellOnePlaquette_output_hasSum_carry_add_onePair D
  obtain ⟨r₂, hr₂, Hfast⟩ := printedPreparedShellOnePlaquette_inheritedFast_replace D
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro a w z ha hz q R τ s past K g O
  have hrow (i : PrintedPreparedPlaquetteOnePair) :
      (O.term (.inr (.inl (i.val, .inr (.inl .plaquette))))).lowForm 0 (preparedParentCellProbe D q) =
        rescaleEven z 1 *
          (JetKernel.oneStepCanonicalSelf g i.val (printedPreparedBareTerm a .plaquette)).lowForm 0
            (preparedParentCellProbe D q) :=
    Hfast a w z (ha.trans_le (min_le_right _ _)) hz i q
  let P := printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
    ∑' p : τ.Positions 0, torusPairing (preparedParentChargeProbe q γ)
      (TreeWords.symbol ((τ.words a 0 past 0 p).flatMap (prepareWord z)) 0 γ)
  let F (i : {i : O.Ix //
      printedPreparedOutputTree (printedPreparedShellOneTree D a z) i = .inr (.inl τ)}) :=
    (O.term i.val).lowForm 0 (preparedParentCellProbe D q)
  have h : HasSum F (P + ∑ i : PrintedPreparedPlaquetteOnePair,
      (O.term (.inr (.inl (i.val, .inr (.inl .plaquette))))).lowForm 0 (preparedParentCellProbe D q)) :=
    H a w z (ha.trans_le (min_le_left _ _)) hz q
  simp_rw [hrow, ← Finset.mul_sum] at h
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
