-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
import TiltedIsing.Impl.RG.JetKernelFlowLocalReadout
import TiltedIsing.Impl.RG.JetKernelQuarticReadoutAssembly
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Quartic Taylor subtraction on the reference slow carrier -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

/-- The localized quartic symbol is constant for every ordered label word,
including repeated labels. The onsite support removes the spatial phase
and the exterior word delta selects the undifferentiated jet
(§5.4.1 [`sec:infrared-scales`]). -/
theorem JetKernel.localize_quartic_symbol_eq_origin
    (p : Fin 2 → ℝ × ℝ) (s : ℝ) (l : JetLocalCoefficients)
    (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) :
    (JetKernel.localize p s l).symbol 3 α q = (JetKernel.localize p s l).symbol 3 α 0 := by
  have h (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
      (JetKernel.localize p s l).value 4 a x = (jetLocalQuartic p l.quartic).value 4 a x := by
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic, JetKernel.onsite]
  simp only [JetKernel.symbol, h]
  apply Finset.sum_congr rfl
  intro m _
  by_cases hm : m = fun _ => JetMultiIndex.zero
  · subst m
    simp only [jetWordMultiplier, jetLegMultiplier_zero, Finset.prod_const_one, mul_one]
    apply tsum_congr
    intro x
    by_cases hx : ∀ i, x.val i = 0
    · simp [hx, momentumPairing, rgIntegerDisplacement]
    · have hz : ¬ ∀ i j, x.val i = x.val j :=
        fun hEq => hx (fun i => (hEq i 0).trans x.property)
      simp [jetLocalQuartic, JetKernel.onsite_value, hz]
  · have hdelta : jetWordDelta jetQuarticWord (fun i => (α i, m i)) = 0 := by
      by_contra hn
      obtain ⟨π, hπ⟩ := jetWordDelta_nonzero _ _ hn
      apply hm
      funext i
      simpa only [Function.comp_apply, π.apply_symm_apply, jetQuarticWord] using
        (congrArg Prod.snd (congrFun hπ (π.symm i)))
    simp [jetLocalQuartic, JetKernel.onsite_value, hdelta]

/-- The literal Taylor remainder subtracts the true constant quartic
symbol in each conserving label sector. Both sides use the same
orientation and order of external legs (§5.4.1 [`sec:infrared-scales`]). -/
theorem JetKernel.FiniteAt.quartic_remainder_symbol_sub_origin
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ)
    (hc : InfraredReciprocalMomentum (jetWordMomentum p (fun i => (α i, JetMultiIndex.zero)))) :
    (sourceRGRemainder s K).symbol 3 α q = K.symbol 3 α q - K.symbol 3 α 0 := by
  let L := JetKernel.localize p s (K.localReadout s)
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt p κ ρ s _
  change (K.add (L.smul (-1))).symbol 3 α q = _
  rw [hK.symbol_add (hL.smul (-1)) hκ hρ hs 2, L.symbol_smul,
    JetKernel.localize_quartic_symbol_eq_origin, K.localize_quartic_symbol_zero_eq s α
      (by simpa [jetQuasiMomentum] using hc)]
  ring

/-- The actual quartic trim has the constant-subtracted symbol on
the enlarged slow circle. An interior occurrence suffices for the
symbol comparison and the conservation condition is retained
(§5.4.1 [`sec:infrared-scales`]). -/
theorem coefficientRgSampledTrim_quartic_symbol_sub_origin_of_interior
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (α : Fin 4 → Fin 4) (q : Fin 4 → ℝ × ℝ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let s := infraredScale D.shell j
    let r := jetEnlargedSamplingRadius D j
    (K.trim D.shell j).FiniteAt κ ρ s →
    JetPhysicalCarrier D.shell.p r α q → (∃ i, momentumNorm (q i) < r) →
    InfraredReciprocalMomentum (jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero))) →
    (K.trim D.shell j).symbol 3 α q = K.symbol 3 α q - K.symbol 3 α 0 := by
  intro sampling s r htrim hq hi hc
  let _ : JetSamplingKernel := sampling
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hr := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hπ : r < Real.pi := by change jetEnlargedSamplingRadius D j < Real.pi; linarith [hr.2, Real.pi_pos]
  have hcomp : (sourceRGRemainder s K).LowEquivalent r (K.trim D.shell j) :=
    sourceRGRemainder_lowEquivalent_sampledTrim D j hκ hρ hK hK (fun _ _ _ => rfl)
  let z (i : Fin 4) : ℂ := ⟨(q i).1, (q i).2⟩
  have he : (sourceRGRemainder s K).symbol 3 α q = (K.trim D.shell j).symbol 3 α q :=
    hcomp.symbol_eq_of_interior hr.1 hπ (sourceRGRemainder_finiteAt_of_finiteAt hs hK)
      htrim hκ.le hρ hs 2 α z hq
      (by simpa only [z, jetComplexCoordinates_norm] using hi)
  rw [← he]
  exact hK.quartic_remainder_symbol_sub_origin hκ.le hρ hs α q hc

/-- Reference covariance of a quartic row is preserved by the actual
 subtraction. The two row tests may differ by a linear momentum
change and an occurrence permutation. Their signed origin identity is
subtracted in the same order as the full momentum identity
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgSampledTrim_quartic_symbolPhase_of_inputPhase
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K : JetKernel D.shell.p} {κ ρ : ℝ}
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (α β : Fin 4 → Fin 4) (q u : Fin 4 → ℝ × ℝ) (c : ℂ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    let U := K.trim D.shell j
    let r := jetEnlargedSamplingRadius D j
    U.FiniteAt κ ρ (infraredScale D.shell j) →
    JetPhysicalCarrier D.shell.p r α q → (∃ i, momentumNorm (q i) < r) →
    JetPhysicalCarrier D.shell.p r β u → (∃ i, momentumNorm (u i) < r) →
    InfraredReciprocalMomentum (jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero))) →
    InfraredReciprocalMomentum (jetWordMomentum D.shell.p (fun i => (β i, JetMultiIndex.zero))) →
    K.symbol 3 β u = c * K.symbol 3 α q →
    K.symbol 3 β 0 = c * K.symbol 3 α 0 →
    U.symbol 3 β u = c * U.symbol 3 α q := by
  intro sampling U r hU hq hqi hu hui hα hβ hphase hzero
  rw [coefficientRgSampledTrim_quartic_symbol_sub_origin_of_interior D j hκ hρ hK β u hU hu hui hβ,
    coefficientRgSampledTrim_quartic_symbol_sub_origin_of_interior D j hκ hρ hK α q hU hq hqi hα,
    hphase, hzero, mul_sub]

end TiltedIsing.Impl.RG
