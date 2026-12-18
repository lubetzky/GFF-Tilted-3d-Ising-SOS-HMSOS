-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalScaling
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickTaylorScaling
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorHistory
import TiltedIsing.Impl.RG.JetKernelLowSymbolInterior
import Mathlib.Tactic

/-! # Reference chart scaling through the trim -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

private theorem reference_zero_reciprocal : InfraredReciprocalMomentum (0 : ℝ × ℝ) :=
  ⟨0, 0, by simp only [Int.cast_zero, mul_zero]; exact Prod.ext rfl rfl⟩

private theorem referencePhysicalMomentum_eq_zero_rechart
    (D D₀ : AdaptedInfraredCutoffData) {n : ℕ} (α : Fin n → Fin 4)
    (u : Fin n → ℝ × ℝ) (hα : ∑ i, referenceFlavorCharge (α i) = 0)
    (hu : ∑ i, infraredPhysicalMomenta D₀.shell.p α u i = 0) :
    ∑ i, infraredPhysicalMomenta D.shell.p α (D₀.A.trans D.A.symm ∘ u) i = 0 := by
  let T := (D₀.A.trans D.A.symm).toContinuousLinearMap
  rw [jetPhysicalMomentum_sum, referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hα,
    zero_add] at hu ⊢
  change (∑ i, jetLabelSign (α i) • T (u i)) = 0
  simp only [← T.map_smul, ← map_sum T, show (∑ i, jetLabelSign (α i) • u i) = 0 from hu,
    map_zero]

private theorem referenceQuadraticLabels_cases
    (α : Fin 2 → Fin 4) (hα : ∑ i, referenceFlavorCharge (α i) = 0) :
    ∃ w : Fin 2, ∃ π : Equiv.Perm (Fin 2), α = jetQuadraticLabels w ∘ π := by
  have hcheck : ∀ a b : Fin 4, referenceFlavorCharge a + referenceFlavorCharge b = 0 →
      ∃ w : Fin 2, ![a, b] = jetQuadraticLabels w ∨
        ![a, b] = jetQuadraticLabels w ∘ Equiv.swap 0 1 := by decide
  obtain ⟨w, hw | hw⟩ := hcheck (α 0) (α 1) (by simpa only [Fin.sum_univ_two] using hα)
  · refine ⟨w, Equiv.refl _, ?_⟩
    change α = jetQuadraticLabels w
    rw [← hw]
    ext i
    fin_cases i <;> rfl
  · refine ⟨w, Equiv.swap 0 1, ?_⟩
    rw [← hw]
    ext i
    fin_cases i <;> rfl

private theorem referenceQuadraticMomenta_eq {p : Fin 2 → ℝ × ℝ}
    (w : Fin 2) (u : Fin 2 → ℝ × ℝ)
    (h : ∑ i, infraredPhysicalMomenta p (jetQuadraticLabels w) u i = 0) :
    u = fun _ => u 0 := by
  have hq : u 0 - u 1 = 0 := by
    rw [jetPhysicalMomentum_sum] at h
    have hcharge : ∑ i, referenceFlavorCharge (jetQuadraticLabels w i) = 0 := by
      fin_cases w <;> decide
    rw [referenceWordMomentum_eq_zero_of_flavorNeutral _ _ hcharge, zero_add] at h
    fin_cases w <;> simpa [jetQuasiMomentum, Fin.sum_univ_two, jetQuadraticLabels,
      jetLabelSign, jetBlackLabel, jetWhiteLabel, sub_eq_add_neg] using h
  funext i
  fin_cases i
  · rfl
  · exact (sub_eq_zero.mp hq).symm

private theorem referenceSampledTrim_symbol_eq_of_four_lt
    (D : AdaptedInfraredCutoffData) (j n : ℕ) (hn : 4 < n + 2)
    {K : JetKernel D.shell.p} {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j)) (α : Fin (n + 2) → Fin 4)
    (u : Fin (n + 2) → ℝ × ℝ)
    (hq : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u)
    (hi : ∀ i, momentumNorm (u i) < jetEnlargedSamplingRadius D j)
    (hU : (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j).FiniteAt κ ρ
      (infraredScale D.shell j)) :
    (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j).symbol (n + 1) α u =
      K.symbol (n + 1) α u := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell j
  let r := jetEnlargedSamplingRadius D j
  let L := JetKernel.localize D.shell.p s (K.localReadout s)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hr := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hπ : r < Real.pi := by
    change jetEnlargedSamplingRadius D j < Real.pi
    linarith [hr.2, Real.pi_pos]
  have hrel := sourceRGRemainder_lowEquivalent_sampledTrim D j hκ hρ hK hK
    (fun _ _ _ => rfl)
  let z (i : Fin (n + 2)) : ℂ := ⟨(u i).1, (u i).2⟩
  have hz := hrel.symbol_eq_of_interior hr.1 hπ (sourceRGRemainder_finiteAt_of_finiteAt hs hK)
    hU hκ.le hρ hs n α z hq
    ⟨0, by simpa only [z, jetComplexCoordinates_norm] using hi 0⟩
  rw [← hz]
  change (K.add (L.smul (-1))).symbol (n + 1) α u = _
  have hL : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
  have hLzero : L.symbol (n + 1) α u = 0 := by
    simp only [JetKernel.symbol, L, JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hn,
      zero_mul, tsum_zero, Finset.sum_const_zero]
  rw [hK.symbol_add (hL.smul (-1)) hκ.le hρ hs, L.symbol_smul, hLzero, mul_zero, add_zero]

/-- The exact trims preserve the determinant scaling in all
positive field sectors. The two- and four-leg Taylor polynomials
transform on the shared adapted interior. At degree above four the
localized symbol vanishes (the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem JetKernel.ReferenceSymbolScalingAt.trim
    {D D₀ : AdaptedInfraredCutoffData} (hs : D.shell.dStar = D₀.shell.dStar)
    {j : ℕ} {K : JetKernel D.shell.p} {K₀ : JetKernel D₀.shell.p}
    (hscale : JetKernel.ReferenceSymbolScalingAt D D₀ j K K₀)
    (hflavor : K.ReferenceFlavorNeutral) (hflavor₀ : K₀.ReferenceFlavorNeutral)
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hK₀ : K₀.FiniteAt κ ρ (infraredScale D₀.shell j)) :
    let U := @JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j
    let U₀ := @JetKernel.trim (jetF54SamplingKernel D₀) _ K₀ D₀.shell j
    U.FiniteAt κ ρ (infraredScale D.shell j) →
    U₀.FiniteAt κ ρ (infraredScale D₀.shell j) →
    JetKernel.ReferenceSymbolScalingAt D D₀ j U U₀ := by
  intro U U₀ hU hU₀ n α u hu hret
  let T := D₀.A.trans D.A.symm
  let Δ : ℂ := ((|LinearMap.det D.A.toLinearEquiv.toLinearMap| /
    |LinearMap.det D₀.A.toLinearEquiv.toLinearMap| : ℝ) : ℂ)
  change U.symbol (n + 1) α (T ∘ u) = Δ ^ (n / 2) * U₀.symbol (n + 1) α u
  have hFU : U.ReferenceFlavorNeutral := @JetKernel.ReferenceFlavorNeutral.trim
    (jetF54SamplingKernel D) _ K hflavor D.shell j
  have hFU₀ : U₀.ReferenceFlavorNeutral := @JetKernel.ReferenceFlavorNeutral.trim
    (jetF54SamplingKernel D₀) _ K₀ hflavor₀ D₀.shell j
  by_cases hα : ∑ i, referenceFlavorCharge (α i) = 0
  · have hret' := referencePhysicalMomentum_eq_zero_rechart D D₀ α u hα hret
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
      simpa only [T, Function.comp_apply, ContinuousLinearEquiv.trans_apply, D.A.apply_symm_apply,
        infraredScale, hs] using hu i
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
          (fun k => (1 : ℂ) * K₀.symbol 1 b (fun _ => k)) := by
        have hcont : Continuous (fun k => momentumNorm (D₀.A k)) :=
          (by fun_prop [momentumNorm] : Continuous momentumNorm).comp D₀.A.continuous
        have hs₀ : 0 < infraredScale D₀.shell j := div_pos D₀.shell.dStar.property (by positivity)
        have hh : ∀ᶠ k in 𝓝 (0 : ℝ × ℝ), momentumNorm (D₀.A k) < 2 * infraredScale D₀.shell j :=
          hcont.continuousAt.eventually_lt continuousAt_const (by
            rw [map_zero]; simpa [momentumNorm] using mul_pos (by norm_num : (0 : ℝ) < 2) hs₀)
        filter_upwards [hh] with k hk
        have he := hscale 0 b (fun _ => k) (fun _ => hk) (hmass _ k)
        change K.symbol 1 b (fun _ => T k) = Δ ^ (0 : ℕ) * K₀.symbol 1 b (fun _ => k) at he
        simpa only [pow_zero] using he
      have hat : K.symbol 1 b (fun _ => T q) = 1 * K₀.symbol 1 b (fun _ => q) := by
        have he := hscale 0 b (fun _ => q) (fun _ => hq) (hmass _ q)
        change K.symbol 1 b (fun _ => T q) = Δ ^ (0 : ℕ) * K₀.symbol 1 b (fun _ => q) at he
        simpa only [pow_zero] using he
      have hcomp := coefficientRgSampledTrim_quadratic_symbolScaling_of_inputScaling D D₀ j
        hκ hρ hK hK₀ w q T.toContinuousLinearMap 1 hU hU₀ hq' hq₀ hnear hat
      change U.symbol 1 b (fun _ => T q) = 1 * U₀.symbol 1 b (fun _ => q) at hcomp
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
        pow_zero, one_mul]
      exact congrArg ((Equiv.Perm.sign π : ℂ) * ·) (by simpa only [one_mul] using hcomp)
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
      change K.symbol 3 α (T.toContinuousLinearMap ∘ u) =
        Δ ^ (1 : ℕ) * K₀.symbol 3 α u at he
      change K.symbol 3 α (T ∘ (0 : Fin 4 → ℝ × ℝ)) =
        Δ ^ (1 : ℕ) * K₀.symbol 3 α 0 at hzero
      rw [show T ∘ (0 : Fin 4 → ℝ × ℝ) = 0 from funext fun _ => T.map_zero] at hzero
      change U.symbol 3 α (T.toContinuousLinearMap ∘ u) = Δ ^ (1 : ℕ) * U₀.symbol 3 α u
      rw [pow_one]
      exact coefficientRgSampledTrim_quartic_symbolScaling_of_inputScaling D D₀ j hκ hρ hK hK₀
        α u T.toContinuousLinearMap Δ hU hU₀ hcarrier ⟨0, hi 0⟩ hcarrier₀ ⟨0, hi₀ 0⟩ hc hc₀
        (by simpa only [pow_one] using he) (by simpa only [pow_one] using hzero)
    · rw [referenceSampledTrim_symbol_eq_of_four_lt D j _ (by omega) hκ hρ hK α (T ∘ u)
        hcarrier hi hU, referenceSampledTrim_symbol_eq_of_four_lt D₀ j _ (by omega) hκ hρ hK₀ α u
        hcarrier₀ hi₀ hU₀]
      exact hscale _ α u hu hret
  · rw [hFU.symbol_eq_zero _ _ hα, hFU₀.symbol_eq_zero _ _ hα, mul_zero]

end TiltedIsing.Impl.RG
