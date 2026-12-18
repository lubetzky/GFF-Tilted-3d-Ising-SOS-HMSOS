-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceDilationShell
import all TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalTrimScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceWickTaylorScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Preservation of reference dilation through the trim -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3

/-- The trim preserves the dyadic symbol scaling on the
strictly interior conserved momenta of both cutoffs. The low-degree
terms subtract their transported Taylor polynomials. -/
theorem ReferenceDyadicSymbolScalingAt.trim
    {D₀ : AdaptedInfraredCutoffData}
    {j : ℕ} {K : JetKernel (criticalHalfCutoff D₀).shell.p} {K₀ : JetKernel D₀.shell.p}
    (hscale : ReferenceDyadicSymbolScalingAt D₀ j K K₀) :
    let D := criticalHalfCutoff D₀
    ∀ (hflavor : K.ReferenceFlavorNeutral) (hflavor₀ : K₀.ReferenceFlavorNeutral)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hK₀ : K₀.FiniteAt κ ρ (infraredScale D₀.shell j)),
    let U := @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j
    let U₀ := @JetKernel.trim (jetF54SamplingKernel D₀) _ K₀ D₀.shell j
    U.FiniteAt κ ρ (infraredScale D.shell j) →
    U₀.FiniteAt κ ρ (infraredScale D₀.shell j) →
    ReferenceDyadicSymbolScalingAt D₀ j U U₀ := by
  intro D hflavor hflavor₀ κ ρ hκ hρ hK hK₀ U U₀ hU hU₀ n α u hu hret
  let T : (ℝ × ℝ) →L[ℝ] ℝ × ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)
  change U.symbol (n + 1) α (T ∘ u) = ((2 : ℂ) ^ (n / 2) / 2) * U₀.symbol (n + 1) α u
  have hFU : U.ReferenceFlavorNeutral := @JetKernel.ReferenceFlavorNeutral.trim
    (jetF54SamplingKernel D) _ K hflavor D.shell j
  have hFU₀ : U₀.ReferenceFlavorNeutral := @JetKernel.ReferenceFlavorNeutral.trim
    (jetF54SamplingKernel D₀) _ K₀ hflavor₀ D₀.shell j
  by_cases hα : ∑ i, referenceFlavorCharge (α i) = 0
  · have hret' : (∑ i, infraredPhysicalMomenta D.shell.p α (T ∘ u) i) = 0 := by
      rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
        zero_add] at hret ⊢
      change (∑ i, jetLabelSign (α i) • T (u i)) = 0
      simp only [← T.map_smul, ← map_sum T, show (∑ i, jetLabelSign (α i) • u i) = 0 from hret,
        map_zero]
    have hrec : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D.shell.p α (T ∘ u) i) :=
      hret' ▸ reference_zero_reciprocal
    have hrec₀ : InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta D₀.shell.p α u i) :=
      hret ▸ reference_zero_reciprocal
    have hc : InfraredReciprocalMomentum
        (jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero))) := by
      rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα]
      exact reference_zero_reciprocal
    have hc₀ : InfraredReciprocalMomentum
        (jetWordMomentum D₀.shell.p (fun i => (α i, JetMultiIndex.zero))) := by
      rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα]
      exact reference_zero_reciprocal
    have hi (i : Fin (n + 2)) : momentumNorm ((T ∘ u) i) < jetEnlargedSamplingRadius D j := by
      apply momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt
      change momentumNorm (D₀.A ((1 / 2 : ℝ) • u i)) <
        2 * infraredScale (criticalHalfCutoff D₀).shell j
      rw [map_smul, criticalHalfCutoff_scale, infraredScale_succ]
      change momentumNorm ((1 / 2 : ℝ) * (D₀.A (u i)).1, (1 / 2 : ℝ) * (D₀.A (u i)).2) < _
      rw [momentumNorm_scale _ _ (by norm_num)]
      linarith [hu i]
    have hi₀ (i : Fin (n + 2)) : momentumNorm (u i) < jetEnlargedSamplingRadius D₀ j :=
      momentumNorm_lt_jetEnlargedSamplingRadius_of_adaptedNorm_lt D₀ j _ (hu i)
    have hcarrier : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α (T ∘ u) :=
      ⟨fun i => (hi i).le, hrec⟩
    have hcarrier₀ : JetPhysicalCarrier D₀.shell.p (jetEnlargedSamplingRadius D₀ j) α u :=
      ⟨fun i => (hi₀ i).le, hrec₀⟩
    rcases n with _ | _ | _ | n
    · obtain ⟨w, π, rfl⟩ := referenceQuadraticLabels_cases α hα
      let b := jetQuadraticLabels w
      let v := u ∘ π.symm
      have hv : v ∘ π = u := by simp [v, Function.comp_assoc]
      have hb : (∑ i, infraredPhysicalMomenta D₀.shell.p b v i) = 0 := by
        rw [← Equiv.sum_comp π (infraredPhysicalMomenta D₀.shell.p b v)]
        convert hret using 1
        apply Finset.sum_congr rfl
        intro i _
        simp [infraredPhysicalMomenta, v, b]
      have hvconst := referenceQuadraticMomenta_eq w v hb
      let q := v 0
      have hq : momentumNorm (D₀.A q) < 2 * infraredScale D₀.shell j := hu (π.symm 0)
      have hq' : momentumNorm (T q) < jetEnlargedSamplingRadius D j := hi (π.symm 0)
      have hq₀ : momentumNorm q < jetEnlargedSamplingRadius D₀ j := hi₀ (π.symm 0)
      have hmass (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ) :
          (∑ i, infraredPhysicalMomenta p b (fun _ => k) i) = 0 := by
        rw [jetPhysicalMomentum_sum]
        have hz : ∑ i, referenceFlavorCharge (b i) = 0 := by fin_cases w <;> decide
        rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hz, zero_add]
        fin_cases w <;> simp [b, jetQuasiMomentum, Fin.sum_univ_two, jetQuadraticLabels,
          jetLabelSign, jetBlackLabel, jetWhiteLabel]
      have hnear : (fun k => K.symbol 1 b (fun _ => T k)) =ᶠ[𝓝 0]
          (fun k => (1 / 2 : ℂ) * K₀.symbol 1 b (fun _ => k)) := by
        have hcont : Continuous (fun k => momentumNorm (D₀.A k)) :=
          (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D₀.A.continuous
        have hs₀ : 0 < infraredScale D₀.shell j := div_pos D₀.shell.dStar.property (by positivity)
        have hh : ∀ᶠ k in 𝓝 (0 : ℝ × ℝ), momentumNorm (D₀.A k) < 2 * infraredScale D₀.shell j :=
          hcont.continuousAt.eventually_lt continuousAt_const (by
            rw [map_zero]; simpa [momentumNorm] using mul_pos (by norm_num : (0 : ℝ) < 2) hs₀)
        filter_upwards [hh] with k hk
        have he := hscale 0 b (fun _ => k) (fun _ => hk) (hmass _ k)
        change K.symbol 1 b (fun _ => T k) = ((2 : ℂ) ^ (0 : ℕ) / 2) * K₀.symbol 1 b (fun _ => k) at he
        simpa only [pow_zero] using he
      have hat : K.symbol 1 b (fun _ => T q) = (1 / 2 : ℂ) * K₀.symbol 1 b (fun _ => q) := by
        have he := hscale 0 b (fun _ => q) (fun _ => hq) (hmass _ q)
        change K.symbol 1 b (fun _ => T q) = ((2 : ℂ) ^ (0 : ℕ) / 2) * K₀.symbol 1 b (fun _ => q) at he
        simpa only [pow_zero] using he
      have hcomp := coefficientRgSampledTrim_quadratic_symbolScaling_of_inputScaling D D₀ j
        hκ hρ hK hK₀ w q T (1/2) hU hU₀ hq' hq₀ hnear hat
      change U.symbol 1 b (fun _ => T q) = (1 / 2 : ℂ) * U₀.symbol 1 b (fun _ => q) at hcomp
      have huv : u = fun _ => q := by rw [← hv, hvconst]; rfl
      rw [huv, show (T ∘ (fun _ : Fin 2 => q)) = (fun _ => T q) from rfl]
      have hqc (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ) :
          InfraredReciprocalMomentum (jetWordMomentum p (fun i => (b i, JetMultiIndex.zero)) +
            jetQuasiMomentum b (fun _ => k)) := by
        rw [← jetPhysicalMomentum_sum, hmass]
        exact reference_zero_reciprocal
      rw [show (fun _ : Fin 2 => T q) = (fun _ => T q) ∘ π from rfl,
        show (fun _ : Fin 2 => q) = (fun _ => q) ∘ π from rfl,
        U.symbol_permute 1 b _ (hqc _ _) π, U₀.symbol_permute 1 b _ (hqc _ _) π,
        pow_zero]
      rw [hcomp]
      ring
    · have hz (p : Fin 2 → ℝ × ℝ) (L : JetKernel p) (m : Fin 3 → ℝ × ℝ) :
          L.symbol 2 α m = 0 := by
        have hh (b : Fin 3 → JetLeg) (x : Fin 3 → ℤ × ℤ) : L.value 3 b x = 0 :=
          L.support 3 b (fun h => (by decide : ¬ Even 3) h.2.1) x
        simp only [JetKernel.symbol, hh, zero_mul, tsum_zero, Finset.sum_const_zero]
      change U.symbol 2 α (T ∘ u) = _ * U₀.symbol 2 α u
      rw [hz _ U, hz _ U₀, mul_zero]
    · have hz : ∑ i, infraredPhysicalMomenta D₀.shell.p α 0 i = 0 := by
        rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
          zero_add]
        simp [jetQuasiMomentum]
      have hzero := hscale 2 α 0 (fun _ => by
        have hpos : 0 < infraredScale D₀.shell j := div_pos D₀.shell.dStar.property (by positivity)
        simpa [momentumNorm] using mul_pos (by norm_num : (0 : ℝ) < 2) hpos) hz
      have he := hscale 2 α u hu hret
      change K.symbol 3 α (T ∘ u) =
        ((2 : ℂ) ^ (1 : ℕ) / 2) * K₀.symbol 3 α u at he
      change K.symbol 3 α (T ∘ (0 : Fin 4 → ℝ × ℝ)) =
        ((2 : ℂ) ^ (1 : ℕ) / 2) * K₀.symbol 3 α 0 at hzero
      rw [show T ∘ (0 : Fin 4 → ℝ × ℝ) = 0 from funext fun _ => T.map_zero] at hzero
      change U.symbol 3 α (T ∘ u) = ((2 : ℂ) ^ (1 : ℕ) / 2) * U₀.symbol 3 α u
      have hFactor : (2 : ℂ) ^ (1 : ℕ) / 2 = 1 := by norm_num
      rw [hFactor]
      exact coefficientRgSampledTrim_quartic_symbolScaling_of_inputScaling D D₀ j hκ hρ hK hK₀
        α u T 1 hU hU₀ hcarrier ⟨0, hi 0⟩ hcarrier₀ ⟨0, hi₀ 0⟩ hc hc₀
        (by simpa only [hFactor] using he) (by simpa only [hFactor] using hzero)
    · rw [referenceSampledTrim_symbol_eq_of_four_lt D j _ (by omega) hκ hρ hK α (T ∘ u)
        hcarrier hi hU, referenceSampledTrim_symbol_eq_of_four_lt D₀ j _ (by omega) hκ hρ hK₀ α u
        hcarrier₀ hi₀ hU₀]
      exact hscale _ α u hu hret
  · rw [hFU.symbol_eq_zero _ _ hα, hFU₀.symbol_eq_zero _ _ hα, mul_zero]

end TiltedIsing.Impl.RG.Packet3
