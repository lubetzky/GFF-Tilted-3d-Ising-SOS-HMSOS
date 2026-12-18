-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBound
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquetteQuarticSeed
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshSelf
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
import TiltedIsing.Impl.RG.JetKernelLowClassReadout
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedOutputMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import Mathlib.Tactic

/-! # The full printed subtraction in the receiving low-form class -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The actual trimmed child is equivalent on the receiver plateau to
the raw kernel minus its printed quadratic and two-start quartic
localizations. The same raw kernel supplies both readouts. -/
theorem printedPreparedReceivingRepresentative_lowEquivalent_subtraction_of_joinedPretrim
    (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b : ℝ), 1 ≤ b → ∀ (j : ℕ) (K : JetKernel chartCellFermi),
        let s := infraredScale D j
        let l := j + 1
        let t := infraredScale D l
        let v := K.localReadout t
        let J := preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * v.nu w) v.slope
        let L := preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ →
        (printedPreparedReceivingRepresentative D l K).LowEquivalent
          (chartCellSamplingRadius D l) ((K.add (J.smul (-1))).add L) := by
  obtain ⟨cR, hcR, hR⟩ := printedPreparedReceivingRepresentative_joinedNormAt_le D
  obtain ⟨cJ, hcJ, hJ⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  obtain ⟨_, cL, _, hcL, hL⟩ := preparedParentPrintedQuarticKernel_normAt_le
  refine ⟨min cR (min cJ cL), lt_min hcR (lt_min hcJ hcL), ?_⟩
  intro κ hκ hcap
  obtain ⟨_, _, hR⟩ := hR κ hκ (hcap.trans (min_le_left _ _))
  intro b hb j K s l t v J L hN
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hl : 1 ≤ l := Nat.succ_pos j
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hKn : wickJoinedNormAt K κ b t ≤ (wickJoinedReweight K κ s).pretrimNorm κ b s := by
    rw [show t = s / 2 from infraredScale_succ D j]
    exact wickJoinedNormAt_half_le_reweight_pretrim K κ b s hκ.le hs
  have hKfin : K.FiniteAt κ b t :=
    (wickNormAt_le_joinedNormAt K κ b t hκ.le ht.le).trans_lt (hKn.trans_lt hN)
  have hJfin : J.FiniteAt κ b t :=
    hJ D l κ b hκ.le (hcap.trans ((min_le_right _ _).trans (min_le_left _ _))) _ _
  have hLfin : L.FiniteAt κ b t :=
    (hL D l hl κ b (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))) _).trans_lt
      ENNReal.ofReal_lt_top
  have hsub := (hR b hb j K hN).2.2
  let c := κ / Real.sqrt 2
  have hc : 0 < c := by positivity
  have hrate : Real.sqrt 2 * c = κ := by
    dsimp only [c]
    field_simp
  have hKfin' : K.FiniteAt (Real.sqrt 2 * c) b t := by rwa [hrate]
  let V := (K.add (J.smul (-1))).add L
  have htest (n : ℕ) (φ : JetLowFamily (chartCellSamplingRadius D l) (n + 2))
      (hφ : φ.SummableFirst) : V.lowForm n φ = K.lowForm n φ - J.lowForm n φ + L.lowForm n φ := by
    change ((K.add (J.smul (-1))).add L).lowForm n φ = _
    rw [(hKfin.add (hJfin.smul (-1)) ht.le).lowForm_add hLfin hκ.le hb' ht n φ hφ,
      hKfin.lowForm_add (hJfin.smul (-1)) hκ.le hb' ht n φ hφ, JetKernel.lowForm_smul]
    ring
  intro n φ hφ
  change (printedPreparedReceivingRepresentative D l K).lowForm n φ = V.lowForm n φ
  rw [htest n φ hφ]
  rcases n with _ | _ | n
  · have hzero : L.lowForm 0 φ = 0 := by
      simp [JetKernel.lowForm, L, freshQuartic_degree D l _ 2 _ _ (by decide : 2 ≠ 4)]
    rw [hzero, add_zero]
    exact hsub φ hφ
  · have hz (U : JetKernel chartCellFermi) : U.lowForm 1 φ = 0 := by
      have hzero (α : Fin 3 → JetLeg) (x : Fin 3 → Position) : U.value 3 α x = 0 :=
        U.support 3 α (fun h => (by decide : ¬ Even (3 : ℕ)) h.2.1) x
      simp only [JetKernel.lowForm, show 1 + 2 = 3 by decide, hzero, zero_mul, tsum_zero,
        Finset.sum_const_zero, mul_zero]
    simp only [hz, sub_zero, add_zero]
  · cases n with
    | zero =>
      have hJ₀ (α : Fin 4 → JetLeg) (x : Fin 4 → Position) : J.value 4 α x = 0 :=
        preparedParentQuadraticRow_value_of_ne_two _ 4 (by decide) α x
      have hzero : J.lowForm 2 φ = 0 := by
        simp only [JetKernel.lowForm, show 2 + 2 = 4 by decide, hJ₀, zero_mul, tsum_zero,
          Finset.sum_const_zero, mul_zero]
      have hrem :
          (printedPreparedReceivingRepresentative D l K).lowForm 2 φ =
            (((chartTwoStartUnitCandidate D).rem l K).add
              (preparedParentInheritedQuarticMark D l K)).lowForm 2 φ := by
        simp only [printedPreparedReceivingRepresentative, JetKernel.lowForm, JetKernel.add,
          show 2 + 2 = 4 by decide,
          receivingQuadratic_value_eq_zero_of_ne_two D l K 4 (by decide), add_zero]
      rw [hzero, sub_zero, hrem]
      exact preparedParentInheritedQuartic_lowForm_of_finiteAt_rate c hc D l hl b hb K
        hKfin' le_rfl φ hφ
    | succ n =>
      have hn₄ : 4 < n + 1 + 1 + 1 + 2 := by omega
      have hJ₀ (α) (x) : J.value (n + 1 + 1 + 1 + 2) α x = 0 :=
        preparedParentQuadraticRow_value_of_ne_two _ _ (by omega) α x
      have hL₀ (α) (x) : L.value (n + 1 + 1 + 1 + 2) α x = 0 :=
        freshQuartic_degree D l _ _ α x (by omega)
      simp only [JetKernel.lowForm, receivingPlaquette_value_eq_of_four_lt D l K _ hn₄,
        hJ₀, hL₀, zero_mul, tsum_zero, Finset.sum_const_zero, mul_zero, sub_zero, add_zero]

/-- The receiving preparation descends to the common low-form class at
each positive receiver. Two representatives with the same class have
the same two local readouts and therefore the same printed subtractions. -/
theorem printedPreparedReceivingRepresentative_lowEquivalent_congr_of_joinedPretrim
    (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b : ℝ), 1 ≤ b → ∀ (j : ℕ) (K L : JetKernel chartCellFermi),
        let s := infraredScale D j
        let l := j + 1
        let R := chartCellSamplingRadius D l
        (wickJoinedReweight K κ s).pretrimNorm κ b s < ⊤ →
        (wickJoinedReweight L κ s).pretrimNorm κ b s < ⊤ →
        K.LowEquivalent R L →
        (printedPreparedReceivingRepresentative D l K).LowEquivalent R
          (printedPreparedReceivingRepresentative D l L) := by
  obtain ⟨cR, hcR, hR⟩ := printedPreparedReceivingRepresentative_lowEquivalent_subtraction_of_joinedPretrim D
  obtain ⟨cJ, hcJ, hJ⟩ := preparedParentPrintedQuadraticStencil_finiteAt
  obtain ⟨_, cV, _, hcV, hV⟩ := preparedParentPrintedQuarticKernel_normAt_le
  refine ⟨min cR (min cJ cV), lt_min hcR (lt_min hcJ hcV), ?_⟩
  intro κ hκ hcap b hb j K L s l R hK hL hKL
  let t := infraredScale D l
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have hl : 1 ≤ l := Nat.succ_pos j
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hfin (A : JetKernel chartCellFermi)
      (hA : (wickJoinedReweight A κ s).pretrimNorm κ b s < ⊤) :
      A.FiniteAt κ b t := by
    have hm := wickJoinedNormAt_half_le_reweight_pretrim A κ b s hκ.le hs
    rw [← show t = s / 2 from infraredScale_succ D j] at hm
    exact (wickNormAt_le_joinedNormAt A κ b t hκ.le ht.le).trans_lt (hm.trans_lt hA)
  have hKfin := hfin K hK
  have hLfin := hfin L hL
  have hRead := hKL.localReadout_eq_of_finiteAt (chartCellPhysicalWindow D l 0)
    (chartCellSamplingRadius_lt D l) hKfin hLfin hκ.le hb' ht t
  let v := K.localReadout t
  let J := preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * v.nu w) v.slope
  let V := preparedParentPrintedQuarticKernel D l (-(2 * v.quartic))
  have hJfin : J.FiniteAt κ b t :=
    hJ D l κ b hκ.le (hcap.trans ((min_le_right _ _).trans (min_le_left _ _))) _ _
  have hVfin : V.FiniteAt κ b t :=
    (hV D l hl κ b (hcap.trans ((min_le_right _ _).trans (min_le_right _ _))) _).trans_lt
      ENNReal.ofReal_lt_top
  have hS := hR κ hκ (hcap.trans (min_le_left _ _)) b hb j
  have hQK : (printedPreparedReceivingRepresentative D l K).LowEquivalent R
      ((K.add (J.smul (-1))).add V) := hS K hK
  have hQL : (printedPreparedReceivingRepresentative D l L).LowEquivalent R
      ((L.add (J.smul (-1))).add V) := by
    let subtract (v : JetLocalCoefficients) : JetKernel chartCellFermi :=
      (L.add ((preparedParentPrintedQuadraticStencil D l
        (fun w => (t : ℂ) * v.nu w) v.slope).smul (-1))).add
          (preparedParentPrintedQuarticKernel D l (-(2 * v.quartic)))
    have h : (printedPreparedReceivingRepresentative D l L).LowEquivalent R
        (subtract (L.localReadout t)) := hS L hL
    have he : subtract (L.localReadout t) = subtract v := congrArg subtract hRead.symm
    change (printedPreparedReceivingRepresentative D l L).LowEquivalent R (subtract v)
    exact Eq.mp (congrArg ((printedPreparedReceivingRepresentative D l L).LowEquivalent R) he) h
  have hJ' := hJfin.smul (-1)
  have hKJ := hKfin.add hJ' ht.le
  have hLJ := hLfin.add hJ' ht.le
  have hAdd := hKL.add_of_finiteAt (JetKernel.LowEquivalent.refl R (J.smul (-1)))
    hKfin hLfin hJ' hJ' hκ.le hb' ht
  have hAdd' := hAdd.add_of_finiteAt (JetKernel.LowEquivalent.refl R V)
    hKJ hLJ hVfin hVfin hκ.le hb' ht
  exact hQK.trans (hAdd'.trans hQL.symm)

end TiltedIsing.Impl.Reference.GMT17Printed
