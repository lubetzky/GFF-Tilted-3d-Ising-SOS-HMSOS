-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalPhases
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceQuarticSymbolPhase
import TiltedIsing.Impl.RG.CoefficientRgReferenceTaylorPhases
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # The adapted phases of the Taylor remainder -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

theorem ReferenceShellSymmetry.quadraticLabels (Q : ReferenceShellSymmetry) (w : Fin 2) :
    Q.label ∘ jetQuadraticLabels w = jetQuadraticLabels (Q.flavor w) := by
  funext i
  fin_cases i
  · exact Q.black w
  · exact Q.white w

theorem referenceQuadratic_physicalMomentum_eq_zero (D : AdaptedInfraredCutoffData)
    (w : Fin 2) (q : ℝ × ℝ) :
    ∑ i, infraredPhysicalMomenta D.shell.p (jetQuadraticLabels w) (fun _ => q) i = 0 := by
  rw [jetPhysicalMomentum_sum]
  have hz : ∑ i, referenceFlavorCharge (jetQuadraticLabels w i) = 0 := by fin_cases w <;> decide
  rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hz, zero_add]
  fin_cases w <;> simp [jetQuasiMomentum, Fin.sum_univ_two, jetQuadraticLabels,
    jetLabelSign, jetBlackLabel, jetWhiteLabel]

theorem referenceAdaptedNorm_eventually_lt (D : AdaptedInfraredCutoffData) (j : ℕ) :
    ∀ᶠ q in 𝓝 (0 : ℝ × ℝ), momentumNorm (D.A q) < 2 * infraredScale D.shell j := by
  have hcont : Continuous (fun q => momentumNorm (D.A q)) :=
    (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D.A.continuous
  exact hcont.continuousAt.eventually_lt continuousAt_const (by
    rw [map_zero, show momentumNorm (0 : ℝ × ℝ) = 0 by simp [momentumNorm]]
    exact mul_pos (by norm_num) (div_pos D.shell.dStar.property (by positivity)))

/-- The complete trim preserves the incoming adapted phase.
The quadratic Taylor polynomial transforms by differentiating at
the origin. The quartic subtraction keeps the ordered origin value,
and at higher degrees the localized symbol is zero
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem JetKernel.ReferenceSymbolPhaseAt.trim
    {Q : ReferenceShellSymmetry} {D : AdaptedInfraredCutoffData}
    {j : ℕ} {K : JetKernel D.shell.p}
    (hphase : K.ReferenceSymbolPhaseAt Q D j) (hflavor : K.ReferenceFlavorNeutral)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j)) :
    let U := @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j
    U.FiniteAt κ ρ (infraredScale D.shell j) →
      U.ReferenceSymbolPhaseAt Q D j := by
  intro U hU n α u hu hret
  let T := Q.momentum D
  let b := Q.label ∘ α
  let v := T ∘ u
  have hF : U.ReferenceFlavorNeutral := @JetKernel.ReferenceFlavorNeutral.trim
    (jetF54SamplingKernel D) _ K hflavor D.shell j
  change U.symbol (n + 1) b v = (∏ i, Q.phase (α i)) * U.symbol (n + 1) α u
  by_cases hα : ∑ i, referenceFlavorCharge (α i) = 0
  · have hv := Q.momentum_sum_eq_zero D α u hα hret
    have hn (i : Fin (n + 2)) : momentumNorm (D.A (v i)) < 2 * infraredScale D.shell j :=
      (Q.momentum_norm D (u i)).symm ▸ hu i
    have hi i := momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hu i)
    have hi' i := momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D j _ (hn i)
    have hcar : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u :=
      ⟨fun i => (hi i).le, hret ▸ reference_zero_reciprocal⟩
    have hcar' : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) b v :=
      ⟨fun i => (hi' i).le, hv ▸ reference_zero_reciprocal⟩
    rcases n with _ | _ | _ | n
    · obtain ⟨w, π, rfl⟩ := referenceQuadraticLabels_cases α hα
      let a := jetQuadraticLabels w
      let a' := jetQuadraticLabels (Q.flavor w)
      let x := u ∘ π.symm
      have hx : x ∘ π = u := by simp [x, Function.comp_assoc]
      have hsum : ∑ i, infraredPhysicalMomenta D.shell.p a x i = 0 := by
        rw [← Equiv.sum_comp π (infraredPhysicalMomenta D.shell.p a x)]
        convert hret using 1
        apply Finset.sum_congr rfl
        intro i _
        simp [infraredPhysicalMomenta, x, a]
      have hconst := referenceQuadraticMomenta_eq w x hsum
      let q := x 0
      let c := ∏ i, Q.phase (a i)
      have ha' : Q.label ∘ a = a' := Q.quadraticLabels w
      have hpoint (k : ℝ × ℝ) (hk : momentumNorm (D.A k) < 2 * infraredScale D.shell j) :
          K.symbol 1 a' (fun _ => T k) = c * K.symbol 1 a (fun _ => k) := by
        have h := hphase 0 a (fun _ => k) (fun _ => hk)
          (referenceQuadratic_physicalMomentum_eq_zero D w k)
        rwa [ha'] at h
      have hnear : (fun k => K.symbol 1 a' (fun _ => T k)) =ᶠ[𝓝 0]
          (fun k => c * K.symbol 1 a (fun _ => k)) :=
        (referenceAdaptedNorm_eventually_lt D j).mono hpoint
      have hcomp := coefficientRgSampledTrim_quadratic_symbolPhase_of_inputPhase D j
        hκ hρ hK (Q.flavor w) w T.toContinuousLinearMap c hU hnear q
        (hi (π.symm 0)) (hi' (π.symm 0)) (hpoint q (hu (π.symm 0)))
      change U.symbol 1 a' (fun _ => T q) = c * U.symbol 1 a (fun _ => q) at hcomp
      have huconst : u = fun _ => q := by rw [← hx, hconst]; rfl
      have hqc (f : Fin 2) (k : ℝ × ℝ) :
          InfraredReciprocalMomentum
            (jetWordMomentum D.shell.p (fun i => (jetQuadraticLabels f i, JetMultiIndex.zero)) +
              jetQuasiMomentum (jetQuadraticLabels f) (fun _ => k)) := by
        rw [← jetPhysicalMomentum_sum, referenceQuadratic_physicalMomentum_eq_zero]
        exact reference_zero_reciprocal
      have hb : b = a' ∘ π := by
        change Q.label ∘ (a ∘ π) = _
        rw [← Function.comp_assoc, ha']
      have hvconst : v = (fun _ : Fin 2 => T q) ∘ π := by
        change T ∘ u = _
        rw [huconst]
        rfl
      have hc : (∏ i, Q.phase ((a ∘ π) i)) = c := Equiv.prod_comp π (Q.phase ∘ a)
      rw [hb, hvconst, huconst, hc, U.symbol_permute 1 a' _ (hqc _ _) π,
        show (fun _ : Fin 2 => q) = (fun _ => q) ∘ π from rfl,
        U.symbol_permute 1 a _ (hqc _ _) π, hcomp, mul_left_comm]
    · have hz (a : Fin 3 → Fin 4) (m : Fin 3 → ℝ × ℝ) :
          U.symbol 2 a m = 0 := by
        have hh (l : Fin 3 → JetLeg) (y : Fin 3 → ℤ × ℤ) : U.value 3 l y = 0 :=
          U.support 3 l (fun h => (by decide : ¬ Even 3) h.2.1) y
        simp only [JetKernel.symbol, hh, zero_mul, tsum_zero, Finset.sum_const_zero]
      rw [hz, hz, mul_zero]
    · have hc (a : Fin 4 → Fin 4) (ha : ∑ i, referenceFlavorCharge (a i) = 0) :
          InfraredReciprocalMomentum (jetWordMomentum D.shell.p (fun i => (a i, JetMultiIndex.zero))) := by
        rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ ha]
        exact reference_zero_reciprocal
      have hz : ∑ i, infraredPhysicalMomenta D.shell.p α 0 i = 0 := by
        rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα, zero_add]
        simp [jetQuasiMomentum]
      have hzero := hphase 2 α 0 (fun _ => by
        change momentumNorm (D.A 0) < _
        rw [map_zero, show momentumNorm (0 : ℝ × ℝ) = 0 by simp [momentumNorm]]
        exact mul_pos (by norm_num) (div_pos D.shell.dStar.property (by positivity))) hz
      rw [show Q.momentum D ∘ (0 : Fin 4 → ℝ × ℝ) = 0 from funext fun _ => T.map_zero] at hzero
      exact coefficientRgSampledTrim_quartic_symbolPhase_of_inputPhase D j hκ hρ hK _ _ _ _ _ hU
        hcar ⟨0, hi 0⟩ hcar' ⟨0, hi' 0⟩ (hc α hα) (hc b ((Q.flavorNeutral_iff α).mpr hα))
        (hphase 2 α u hu hret) hzero
    · rw [referenceSampledTrim_symbol_eq_of_four_lt D j _ (by omega) hκ hρ hK b v hcar' hi' hU,
        referenceSampledTrim_symbol_eq_of_four_lt D j _ (by omega) hκ hρ hK α u hcar hi hU]
      exact hphase _ α u hu hret
  · rw [hF.symbol_eq_zero _ _ (mt (Q.flavorNeutral_iff α).mp hα),
      hF.symbol_eq_zero _ _ hα, mul_zero]

end TiltedIsing.Impl.RG
