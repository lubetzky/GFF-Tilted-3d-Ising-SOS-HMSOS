-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17NativeChartQuarticReinsertion
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineLocalCarry
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineCarryGap
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondUnaryDiagonalFormula
import Mathlib.Tactic

/-! # The signed quadratic correction tested on the receiving plateau -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal BigOperators

/-- The physical stencil reproduces the original cell-coordinate jets.
The factor in the constant is the dimensionless readout convention. -/
theorem preparedParentPrintedQuadraticStencil_localReadout
    (D : InfraredShellData) (l : ℕ) (ν : Fin 2 → ℂ) (v : Fin 2 → Fin 2 → ℂ) :
    let t := infraredScale D l
    (preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * ν w) v).localReadout t =
      ⟨ν, v, 0⟩ := by
  intro t
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  let d := chartCellSamplingRadius D l
  have hd : 0 < d := chartCellSamplingRadius_pos D l
  let c w := (t : ℂ) * ν w
  let J := preparedParentPrintedQuadraticStencil D l c v
  change J.localReadout t = _
  unfold JetKernel.localReadout
  congr 1
  · funext w
    rw [show (0 : Fin 2 → Momentum) = (fun _ => 0) from rfl,
      preparedParentPrintedQuadraticStencil_symbol D l c v w 0 (by simpa [momentumNorm] using hd.le),
      preparedParentPrintedQuadraticLocal_zero]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast ht.ne')
  · funext w a
    have hh := preparedParentPrintedQuadraticLocal_hasDerivAt (c w) (v w 0) (v w 1) a
    have hw : (if a = 0 then v w 0 else v w 1) = v w a := by fin_cases a <;> simp
    rw [hw] at hh
    refine (hh.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with r hr
    have hr' : |r| < d := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    have hm : momentumNorm (r • jetMomentumBasis a) = |r| := by
      fin_cases a <;> simp [jetMomentumBasis, momentumNorm, Prod.smul_def, Real.sqrt_sq_eq_abs]
    apply preparedParentPrintedQuadraticStencil_symbol D l c v w
    rw [hm]
    exact hr'.le
  · unfold JetKernel.symbol
    have h4 (a : Fin 4 → JetLeg) (x : Fin 4 → Position) : J.value 4 a x = 0 :=
      preparedParentQuadraticRow_value_of_ne_two _ 4 (by decide) a x
    simp only [h4, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- The signed change from the centered subtraction to the printed
subtraction has zero readout. The native trim therefore represents
that very signed change on all slow tests covered by the plateau. -/
theorem printedPreparedQuadraticCorrection_lowEquivalent_of_finiteAt
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) {κ b : ℝ}
    (hκ : 0 < κ) (hb : 1 ≤ b) :
    let t := infraredScale D l
    let v := K.localReadout t
    let A := chartTwoStartUnitCandidate D
    let S : JetKernel chartCellFermi := A.embed l ⟨v.nu, v.slope, 0⟩
    let J := preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * v.nu w) v.slope
    K.FiniteAt κ b t → J.FiniteAt κ b t →
      (printedPreparedQuadraticCorrection D l K).LowEquivalent (chartCellSamplingRadius D l)
        (S.add (J.smul (-1))) := by
  classical
  intro t v A S J hK hJ
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hrJ : J.localReadout t = ⟨v.nu, v.slope, 0⟩ :=
    preparedParentPrintedQuadraticStencil_localReadout D l v.nu v.slope
  have hS : S.FiniteAt κ b t := by
    obtain ⟨C, hC, h⟩ := A.sineEmbed_normAt_le_at_scale rfl l κ b
    exact (h ⟨v.nu, v.slope, 0⟩).trans_lt ENNReal.ofReal_lt_top
  have hrS : S.localReadout t = ⟨v.nu, v.slope, 0⟩ :=
    A.sineEmbed_localReadout rfl l _
  let X : JetKernel chartCellFermi := S.add (J.smul (-1))
  have hX : X.FiniteAt κ b t := hS.add (hJ.smul (-1)) ht.le
  have hr : X.localReadout t = ⟨0, 0, 0⟩ := by
    unfold X
    have hneg := congrArg jetFlowLocalDecode (J.localReadout_smul (-1) t)
    change (J.smul (-1)).localReadout t =
      jetFlowLocalDecode ((-1 : ℂ) • jetFlowLocalEncode (J.localReadout t)) at hneg
    rw [hS.localReadout_add (hJ.smul (-1)) hκ hb' ht, hneg, hrS, hrJ]
    simp [JetLocalCoefficients.add, jetFlowLocalEncode, jetFlowLocalDecode]
    exact ⟨rfl, rfl⟩
  by_cases hI : K.IsIrrelevant
  · have hv : v = ⟨0, 0, 0⟩ := hI.localReadout_eq_zero hK hκ hb' ht t
    have he : X = JetKernel.zero chartCellFermi := by
      dsimp only [X, S, J]
      rw [hv]
      apply JetKernel.ext_value
      funext n a x
      have hJ₀ : preparedParentPrintedQuadraticStencil D l (fun _ => 0) 0 =
          JetKernel.zero chartCellFermi := by
        unfold preparedParentPrintedQuadraticStencil preparedParentQuadraticRow
        apply JetKernel.ofRelative_eq_zero
        intro n a x
        rcases n with _ | _ | n <;> simp [preparedParentPrintedSineRow]
      simp [show A.loc = .sine from rfl, KernelChart.embed, hJ₀, JetKernel.add, JetKernel.finSum, JetKernel.smul,
        JetKernel.localize, jetLocalQuadratic, jetLocalQuartic, JetKernel.onsite, JetKernel.zero]
    change (printedPreparedQuadraticCorrection D l K).LowEquivalent _ X
    rw [printedPreparedQuadraticCorrection_eq_zero_of_irrelevant D l hI, he]
    exact JetKernel.LowEquivalent.refl _ _
  · have h := chartCellTrim_subtraction_lowEquivalent_of_finiteAt D l hX hκ hb' ht
    have hz : JetKernel.localize chartCellFermi t ⟨0, 0, 0⟩ = JetKernel.zero chartCellFermi := by
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
        jetLocalQuartic, JetKernel.onsite, JetKernel.zero]
    rw [show infraredScale D l = t from rfl, hr, hz] at h
    have he : X.add ((JetKernel.zero chartCellFermi).smul (-1)) = X := by
      apply JetKernel.ext_value
      funext n a x
      simp [JetKernel.add, JetKernel.smul, JetKernel.zero]
    rw [he] at h
    unfold printedPreparedQuadraticCorrection
    rw [ite_eq_right hI]
    change (@JetKernel.trim chartCellSampler _ X D l).LowEquivalent _ X
    exact h

/-- In one oriented assignment of an actual printed quadratic word,
the subtracted second leg is the physical sine stencil of (6.10).
The first leg and both original colors are retained. -/
theorem preparedParentPrintedQuadraticWord_subtraction
    (w : Fin 2) (x y : Position) (γ δ : Fin 4) (q : Momentum) :
    let c := chartMajoranaInverseEntry γ (jetBlackLabel w) *
      chartMajoranaInverseEntry δ (jetWhiteLabel w)
    let r := y - x
    let W (α : Fin 4) : PlaneField →ₗ[ℂ] ℂ :=
      Finsupp.linearCombination ℂ fun v : Leg =>
        chartNativeSlowWave (fun _ => q) v.1 v.2 α
    W (jetBlackLabel w) (planeFieldAt (x, γ)) * W (jetWhiteLabel w) (planeFieldJet x y δ) =
      preparedParentPrintedQuadraticLocal c
        (Complex.I * c * (1 - (r.1 : ℂ) - (r.2 : ℂ)) / 2)
        (Complex.I * c * (1 - (r.1 : ℂ) + (r.2 : ℂ)) / 2) q := by
  intro c r W
  let p := chartCellMomentum q
  let B := chartMajoranaInverseEntry γ (jetBlackLabel w)
  let A := chartMajoranaInverseEntry δ (jetWhiteLabel w)
  have hb : jetLabelSign (jetBlackLabel w) = 1 := by fin_cases w <;> rfl
  have hw : jetLabelSign (jetWhiteLabel w) = -1 := by fin_cases w <;> rfl
  have hb₀ : chartCellSite (jetBlackLabel w) 0 = 0 := by fin_cases w <;> rfl
  have hw₀ : chartCellSite (jetWhiteLabel w) 0 = e₁ := by fin_cases w <;> rfl
  have hB : W (jetBlackLabel w) (planeFieldAt (x, γ)) = B * positionCharacter p x := by
    simp [B, W, planeFieldAt, chartNativeSlowWave, chartSignedPhysicalMomentum, p, hb, hb₀]
  have hA (z : Position) : W (jetWhiteLabel w) (planeFieldAt (z, δ)) =
      A * positionCharacter (-p) (z - e₁) := by
    simp [A, W, planeFieldAt, chartNativeSlowWave, chartSignedPhysicalMomentum, p, hw, hw₀]
  have hfield (z : Position) : positionCharacter (-p) (z - e₁) =
      positionCharacter (-p) z * Complex.exp ((p.1 : ℂ) * Complex.I) := by
    rw [char_sub_position]
    simp [positionCharacter, e₁, mul_comm]
  have hslot :
      W (jetWhiteLabel w) (planeFieldJet x y δ) =
        A * Complex.exp ((p.1 : ℂ) * Complex.I) * fieldSymbol δ p (planeFieldJet x y δ) := by
    simp only [planeFieldJet, planeFieldGradient, planeFieldDifference, map_add, map_smul, map_sub,
      smul_eq_mul, hA, hfield, fieldSymbol_at, ite_true]
    ring
  have hz (r : ℝ) :
      Complex.exp (-(r : ℂ) * Complex.I) - Complex.exp ((r : ℂ) * Complex.I) =
        -2 * Complex.I * (Real.sin r : ℂ) := by
    have he := Complex.two_sin (r : ℂ)
    rw [← Complex.ofReal_sin] at he
    calc
      _ = (Complex.exp (-(r : ℂ) * Complex.I) - Complex.exp ((r : ℂ) * Complex.I)) *
          (Complex.I * (-Complex.I)) := by simp [Complex.I_mul_I]
      _ = _ := by rw [← mul_assoc, ← he]; ring
  have h₁ : diagonalWave p e₁ = -2 * Complex.I * (Real.sin p.1 : ℂ) := by
    simpa [diagonalWave, positionCharacter, e₁] using hz p.1
  have h₂ : diagonalWave p e₂ = -2 * Complex.I * (Real.sin p.2 : ℂ) := by
    simpa [diagonalWave, positionCharacter, e₂] using hz p.2
  rw [hB, hslot, fieldSymbol_jet_eq, ite_eq_left rfl,
    preparedParentPrintedQuadraticLocal_of_displacement]
  rw [h₁, h₂]
  have hp := char_pair p x
  let E := Complex.exp ((p.1 : ℂ) * Complex.I)
  let Y := 1 + (r.1 : ℂ) * (-2 * Complex.I * (Real.sin p.1 : ℂ) / 2) +
    (r.2 : ℂ) * (-2 * Complex.I * (Real.sin p.2 : ℂ) / 2)
  change B * positionCharacter p x * (A * E * (positionCharacter (-p) x * Y)) =
    c * E * (1 - Complex.I * ((r.1 : ℂ) * (Real.sin p.1 : ℂ) +
      (r.2 : ℂ) * (Real.sin p.2 : ℂ)))
  rw [show B * positionCharacter p x * (A * E * (positionCharacter (-p) x * Y)) =
    (positionCharacter p x * positionCharacter (-p) x) * (B * A * E * Y) by ring, hp, one_mul]
  dsimp only [c, B, A, Y]
  ring

private theorem quadraticSineEmbed_value_two (D : KernelChart) (hD : D.loc = .sine)
    (k : ℕ) (v : JetLocalCoefficients) (a : Fin 2 → JetLeg) (x : Fin 2 → Position) :
    (D.embed k v).value 2 a x = (D.embed k ⟨v.nu, v.slope, 0⟩).value 2 a x := by
  simp [KernelChart.embed, hD, JetKernel.add, JetKernel.localize, jetLocalQuartic, JetKernel.onsite]

private theorem nativeSineRem_lowEquivalent_of_finiteAt (D : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 1 ≤ b)
    (hK : K.FiniteAt κ b (infraredScale D l)) :
    let A := chartTwoStartUnitCandidate D
    (A.rem l K).LowEquivalent (chartCellSamplingRadius D l)
      (K.add ((A.embed l (K.localReadout (infraredScale D l))).smul (-1))) := by
  intro A
  let t := infraredScale D l
  let U : JetKernel chartCellFermi := A.embed l (K.localReadout t)
  let V := K.add (U.smul (-1))
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' := zero_lt_one.trans_le hb
  have hU : U.FiniteAt κ b t := by
    obtain ⟨C, _, h⟩ := A.sineEmbed_normAt_le_at_scale rfl l κ b
    exact (h _).trans_lt ENNReal.ofReal_lt_top
  have hV : V.FiniteAt κ b t := hK.add (hU.smul (-1)) ht.le
  have hUread : U.localReadout t = K.localReadout t := A.sineEmbed_localReadout rfl l _
  have hneg := congrArg jetFlowLocalDecode (U.localReadout_smul (-1) t)
  change (U.smul (-1)).localReadout t =
    jetFlowLocalDecode ((-1 : ℂ) • jetFlowLocalEncode (U.localReadout t)) at hneg
  rw [hUread] at hneg
  have hzero : V.localReadout t = ⟨0, 0, 0⟩ := by
    unfold V
    rw [hK.localReadout_add (hU.smul (-1)) hκ hb' ht, hneg]
    simp [jetFlowLocalDecode, jetFlowLocalEncode, JetLocalCoefficients.add]
    exact ⟨rfl, rfl⟩
  have h := chartCellTrim_subtraction_lowEquivalent_of_finiteAt D l hV hκ hb' ht
  have hz : JetKernel.localize chartCellFermi t ⟨0, 0, 0⟩ = JetKernel.zero chartCellFermi := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite, JetKernel.zero]
  have he : V.add ((JetKernel.zero chartCellFermi).smul (-1)) = V := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero]
  change (@JetKernel.trim chartCellSampler _ V D l).LowEquivalent _ V
  rw [show infraredScale D l = t from rfl, hzero, hz, he] at h
  exact h

/-- The receiving bound and signed identity use the same raw
contraction and the same quadratic representative. The degree
reserve and depth follow the choice of the bound. -/
theorem printedPreparedReceivingQuadratic (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ B : ℝ, 0 < B ∧ ∀ (b : ℝ), 1 ≤ b → ∀ (j : ℕ) (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let t := infraredScale D (j + 1)
        let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
        let Q := printedPreparedQuadraticCorrection D (j + 1) K
        let v := K.localReadout t
        let J := preparedParentPrintedQuadraticStencil D (j + 1)
          (fun w => (t : ℂ) * v.nu w) v.slope
        N < ⊤ →
          Q.IsIrrelevant ∧
          wickJoinedNormAt Q κ b t ≤ ENNReal.ofReal B * N ∧
          ∀ (φ : JetLowFamily (chartCellSamplingRadius D (j + 1)) 2), φ.SummableFirst →
            (((chartTwoStartUnitCandidate D).rem (j + 1) K).add Q).lowForm 0 φ =
              K.lowForm 0 φ - J.lowForm 0 φ := by
  let A := chartTwoStartUnitCandidate D
  obtain ⟨c₁, hc₁, hbound⟩ := printedPreparedQuadraticCorrection_joinedNormAt_le D
  obtain ⟨c₂, hc₂, hRbound⟩ := A.sineRem_joinedNormAt_le_joinedPretrim_of_finiteAt rfl
  obtain ⟨c₃, hc₃, hJ⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  let cap := min c₁ (min c₂ c₃)
  refine ⟨cap, lt_min hc₁ (lt_min hc₂ hc₃), ?_⟩
  intro κ hκ hcap
  obtain ⟨B, hB, hQ⟩ := hbound κ hκ (hcap.trans (min_le_left _ _))
  obtain ⟨C, hC, hR⟩ := hRbound κ hκ (hcap.trans ((min_le_right _ _).trans (min_le_left _ _)))
  refine ⟨B, hB, ?_⟩
  intro b hb j K s t N Q v J hN
  let k := j + 1
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hst : t = s / 2 := infraredScale_succ D j
  have hb' := zero_lt_one.trans_le hb
  have hQb := hQ b hb j K hN
  refine ⟨printedPreparedQuadraticCorrection_irrelevant D k K, hQb, ?_⟩
  have hKn : wickJoinedNormAt K κ b t ≤ N := by
    rw [hst]
    exact wickJoinedNormAt_half_le_reweight_pretrim K κ b s hκ.le hs
  have hK : K.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt K κ b t hκ.le ht.le).trans_lt (hKn.trans_lt hN)
  have hJfin : J.FiniteAt κ b t :=
    hJ D k κ b hκ.le (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))) _ _
  have hQfin : Q.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt Q κ b t hκ.le ht.le).trans_lt
      (hQb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN))
  let V : JetKernel chartCellFermi := A.rem k K
  have hRfin : V.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt V κ b t hκ.le ht.le).trans_lt
      ((hR b hb j (chartCellSampler_valid D k) K hN).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN))
  let U : JetKernel chartCellFermi := A.embed k v
  let S : JetKernel chartCellFermi := A.embed k ⟨v.nu, v.slope, 0⟩
  have hU : U.FiniteAt κ b t := by
    obtain ⟨C', _, h⟩ := A.sineEmbed_normAt_le_at_scale rfl k κ b
    exact (h v).trans_lt ENNReal.ofReal_lt_top
  have hS : S.FiniteAt κ b t := by
    obtain ⟨C', _, h⟩ := A.sineEmbed_normAt_le_at_scale rfl k κ b
    exact (h ⟨v.nu, v.slope, 0⟩).trans_lt ENNReal.ofReal_lt_top
  let R := K.add (U.smul (-1))
  let X : JetKernel chartCellFermi := S.add (J.smul (-1))
  have hR' : R.FiniteAt κ b t := hK.add (hU.smul (-1)) ht.le
  have hX : X.FiniteAt κ b t := hS.add (hJfin.smul (-1)) ht.le
  have hEqR : V.LowEquivalent (chartCellSamplingRadius D k) R :=
    nativeSineRem_lowEquivalent_of_finiteAt D k K hκ hb hK
  have hEqQ : Q.LowEquivalent (chartCellSamplingRadius D k) X :=
    printedPreparedQuadraticCorrection_lowEquivalent_of_finiteAt D k K hκ hb hK hJfin
  have hEq := hEqR.add_of_finiteAt hEqQ hRfin hR' hQfin hX hκ.le hb' ht
  intro φ hφ
  change (V.add Q).lowForm 0 φ = _
  rw [hEq 0 φ hφ, hR'.lowForm_add hX hκ.le hb' ht 0 φ hφ]
  unfold R X
  rw [hK.lowForm_add (hU.smul (-1)) hκ.le hb' ht 0 φ hφ,
    hS.lowForm_add (hJfin.smul (-1)) hκ.le hb' ht 0 φ hφ,
    JetKernel.lowForm_smul, JetKernel.lowForm_smul]
  have he : U.lowForm 0 φ = S.lowForm 0 φ := by
    simp only [JetKernel.lowForm, U, S, quadraticSineEmbed_value_two A rfl k v]
  rw [he]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
