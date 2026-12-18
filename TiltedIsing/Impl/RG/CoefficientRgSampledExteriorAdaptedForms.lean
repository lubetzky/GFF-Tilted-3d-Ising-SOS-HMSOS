-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourceClasses
public import TiltedIsing.Impl.RG.JetKernelOneStepWickRegionClasses
public import TiltedIsing.Impl.RG.JetKernelOneStepF54Sampling
public import TiltedIsing.Impl.RG.JetKernelLowFourierSupport
import TiltedIsing.Impl.RG.JetKernelOneStepEnlargedSamplingGeometry
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import TiltedIsing.Impl.RG.JetKernelSymbolLowCongruence
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Low-form comparison on the adapted region of the sampled first step -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ContDiff

private theorem jetAdapted_signedCoordinates_norm
    (D : AdaptedInfraredCutoffData) (α : Fin 4) (q : ℂ) :
    momentumNorm (D.A (jetSignedCoordinates α q)) = momentumNorm (D.A (q.re, q.im)) := by
  have hneg : D.A (-q.re, -q.im) = -D.A (q.re, q.im) := map_neg D.A (q.re, q.im)
  fin_cases α <;> simp [jetSignedCoordinates, jetLabelSign, hneg, momentumNorm]

/-- The summable anchor detects the adapted spectral region even when its
spectral measure is singular. The central-chart filter supplies a periodic
Fourier series, while a second filter separates the excluded adapted
momentum from the support of the field. -/
theorem JetLowFunction.latticeFourier_eq_zero_of_outside_adaptedRegion
    (D : AdaptedInfraredCutoffData) (j : ℕ) {α : Fin 4}
    (φ : JetLowFunction (jetEnlargedSamplingRadius D j) α)
    (hφ : Summable (fun x : ℤ × ℤ => ‖φ.latticeValue x‖))
    (hSupport : ∀ᵐ q ∂φ.spectralMeasure, q ∈ jetAdaptedLowRegion D j)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi)
    (hOff : 2 * infraredScale D.shell j < momentumNorm (D.A q)) :
    jetLatticeFourier φ.latticeValue q = 0 := by
  let R := jetEnlargedSamplingRadius D j
  let s := infraredScale D.shell j
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hChart := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hRπ : R < Real.pi := by dsimp [R]; linarith [hChart.2, Real.pi_pos]
  have hsR : 2 * s ≤ R := by
    change 2 * s ≤ max 1 ‖jetAdaptedMomentumInverse D‖ * (2 * s)
    exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  obtain ⟨v, hRv, hvπ⟩ := exists_between hRπ
  obtain ⟨F, hF, hFace, hFone, _⟩ := jetLow_smoothCutoff R v hChart.1 hRv hvπ
  obtain ⟨u, hsu, hu⟩ := exists_between (lt_min hOff (hsR.trans_lt hRπ))
  obtain ⟨G, hG, _, hGone, hGzero⟩ :=
    jetLow_smoothCutoff (2 * s) u (by positivity) hsu (hu.trans_le (min_le_right _ _))
  let f := fun k => F k * G (D.A k)
  have hf : ContDiff ℝ ∞ f := hF.mul (hG.comp D.A.toContinuousLinearMap.contDiff)
  have hz (x : Fin 2 → ℝ) (hx : ∃ i, 1 / 2 ≤ |x i|) : infraredUnitChart f x = 0 := by
    unfold infraredUnitChart f
    rw [show F (2 * Real.pi * x 0, 2 * Real.pi * x 1) = 0 from hFace x hx, zero_mul]
  have hone : ∀ᵐ k ∂φ.spectralMeasure, f (jetSignedCoordinates α k) = 1 := by
    filter_upwards [φ.support, hSupport] with k hk hkS
    have hF' := hFone (jetSignedCoordinates α k) (by rwa [jetSignedCoordinates_euclidean_norm])
    have hG' := hGone (D.A (jetSignedCoordinates α k)) (by
      rw [jetAdapted_signedCoordinates_norm]
      exact hkS)
    simp only [f, hF', hG', mul_one]
  have he := φ.smoothFilter_mul_latticeFourier_eq_self hRπ.le hφ f hf hz hone q hq
  have hG' := hGzero (D.A q) (hu.le.trans (min_le_left _ _))
  simpa only [f, hG', mul_zero, zero_mul] using he.symm

private theorem adaptedSectorFourier_jetSum_eq
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (h : (sourceRGActionSetoid D j).r K L)
    (n : ℕ) (φ : JetLowFamily (jetEnlargedSamplingRadius D j) (n + 1)) (hφ : φ.SummableFirst)
    (hSupport : ∀ i α, ∀ᵐ q ∂(φ i α).spectralMeasure, q ∈ jetAdaptedLowRegion D j)
    (α : Fin (n + 1) → Fin 4) (q : Fin n → ℂ) (hq : ∀ i, q i ∈ jetAdaptedLowRegion D j) :
    (∑ m : Fin (n + 1) → JetMultiIndex,
      K.lowSectorFourier φ (fun i => (α i, m i)) q) =
    (∑ m : Fin (n + 1) → JetMultiIndex,
      L.lowSectorFourier φ (fun i => (α i, m i)) q) := by
  let R := jetEnlargedSamplingRadius D j
  have hR := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
  have hRπ : R < Real.pi := by
    dsimp only [R]
    linarith [(jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).2, Real.pi_pos]
  let P := jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero))
  obtain ⟨k, hkπ, hrec, hfourier⟩ :=
    jetMomentum_centralRepresentative (-(P + jetRestMomentum α q))
  by_cases hk : momentumNorm (D.A k) ≤ 2 * infraredScale D.shell j
  · let qs : Fin (n + 1) → ℂ := Fin.cons (jetUnsignedCoordinates (α 0) k) q
    have hsig : jetSignedCoordinates (α 0) (qs 0) = k :=
      jetSigned_unsignedCoordinates _ _
    have hqs : momentumNorm (D.A ((qs 0).re, (qs 0).im)) ≤ 2 * infraredScale D.shell j := by
      simpa only [← jetAdapted_signedCoordinates_norm D (α 0) (qs 0), hsig] using hk
    have hNorm (z : ℂ) (hz : z ∈ jetAdaptedLowRegion D j) : ‖z‖ ≤ R := by
      have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
      exact (jetShell_norm_le_adaptedMomentumInverse D z).trans
        ((mul_le_mul_of_nonneg_left hz (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    have hkR : momentumNorm k ≤ R := by
      rw [← jetUnsignedCoordinates_norm (α 0) k]
      exact hNorm (qs 0) hqs
    have hqR (i : Fin n) : ‖q i‖ ≤ R := hNorm (q i) (hq i)
    have hqrec : InfraredReciprocalMomentum
        (-(jetWordMomentum D.shell.p (fun i => (α i, JetMultiIndex.zero)) +
          jetRestMomentum α (fun i => qs i.succ)) - jetSignedCoordinates (α 0) (qs 0)) := by
      simpa only [qs, Fin.cons_zero, Fin.cons_succ, jetSigned_unsignedCoordinates] using hrec
    have hAllowed : SourceRGPhysicalMomenta D j α (fun i => ((qs i).re, (qs i).im)) :=
      ⟨fun i => Fin.cases hqs (fun t => hq t) i,
        (jetPhysicalCarrier_selectedAnchor α q k hkR hqR hrec).2⟩
    have hh := h n α _ hAllowed
    have hK := K.lowSectorFourier_jetSum_eq_symbol n φ α qs hR hRπ hφ
      (hsig ▸ hkπ) hqrec
    have hL := L.lowSectorFourier_jetSum_eq_symbol n φ α qs hR hRπ hφ
      (hsig ▸ hkπ) hqrec
    simp only [qs, Fin.cons_succ] at hK hL
    rw [hK, hL, hh]
  · apply Finset.sum_congr rfl
    intro m _
    have hz : jetLatticeFourier (fun x => φ.jetValue 0 (α 0, m 0) x)
        (-(jetWordMomentum D.shell.p (fun i => (α i, m i)) + jetRestMomentum α q)) = 0 := by
      change jetLatticeFourier (fun x => φ.jetValue 0 (α 0, m 0) x)
        (-(P + jetRestMomentum α q)) = 0
      rw [hfourier]
      have hs : ∀ᵐ z ∂((φ 0 (α 0)).jet (m 0)).spectralMeasure,
          z ∈ jetAdaptedLowRegion D j := by
        rw [(jetKernelOneStep_jet_spectrum _ _).1]
        exact hSupport 0 (α 0)
      exact ((φ 0 (α 0)).jet (m 0)).latticeFourier_eq_zero_of_outside_adaptedRegion
        D j (hφ (α 0, m 0)) hs k hkπ (lt_of_not_ge hk)
    simp only [JetKernel.lowSectorFourier, hz, zero_mul]

/-- A finite pair of kernels with equal adapted action classes gives equal
low forms on every test supported in the adapted region. The enclosing
 radius only carries the tests. Their spectra and the conserved anchor
are evaluated in the physical adapted region (§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGAction_lowEquivalentOn_of_finiteAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (h : (sourceRGActionSetoid D j).r K L) {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    K.LowEquivalentOn (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j) L := by
  intro n φ hφ hSupport
  rw [K.lowForm_eq_sum_jetSectors n φ, L.lowForm_eq_sum_jetSectors n φ]
  congr 1
  apply Finset.sum_congr rfl
  intro α _
  rw [K.jetSum_sectorForm_eq_integral (n + 1) φ α
      (fun m => hK.pinned_summable hκ hρ hs n _) hφ,
    L.jetSum_sectorForm_eq_integral (n + 1) φ α
      (fun m => hL.pinned_summable hκ hρ hs n _) hφ]
  let _ : ∀ i : Fin (n + 1), IsFiniteMeasure (φ i.succ (α i.succ)).spectralMeasure :=
    fun i => (φ i.succ (α i.succ)).finite
  have hRest : ∀ᵐ q ∂φ.restMeasure α, ∀ i, q i ∈ jetAdaptedLowRegion D j :=
    ae_all_iff.mpr (fun i => (Measure.quasiMeasurePreserving_eval
      (fun i : Fin (n + 1) => (φ i.succ (α i.succ)).spectralMeasure) i).ae
      (hSupport i.succ (α i.succ)))
  apply integral_congr_ae
  filter_upwards [hRest] with q hq
  exact adaptedSectorFourier_jetSum_eq D j h (n + 1) φ hφ hSupport α q hq

/-- The trim preserves equality on the adapted spectral class. The
two full Taylor subtractions use the same localized coefficients and
each is represented by the sampled trim on the enclosing ball. Only
the adapted tests are needed to compare the two subtractions
(§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGAction_sampledTrim_lowEquivalentOn_of_finiteAt
    (D : AdaptedInfraredCutoffData) (j : ℕ) {K L : JetKernel D.shell.p}
    (h : (sourceRGActionSetoid D j).r K L) {κ ρ : ℝ}
    (hK : K.FiniteAt κ ρ (infraredScale D.shell j))
    (hL : L.FiniteAt κ ρ (infraredScale D.shell j))
    (hκ : 0 < κ) (hρ : 0 < ρ) :
    (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell j).LowEquivalentOn
      (jetEnlargedSamplingRadius D j) (jetAdaptedLowRegion D j)
      (@JetKernel.trim (jetF54SamplingKernel D) _ L D.shell j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let s := infraredScale D.shell j
  let R := jetEnlargedSamplingRadius D j
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := R
      radius_pos := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
      separated := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact jetEnlargedSamplingRadius_separated D j
        · rw [momentumTorusDistance_comm]
          exact jetEnlargedSamplingRadius_separated D j
        · exact (hab rfl).elim }
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hRead := sourceRGAction_localReadout_congr D j h s
  let J := (JetKernel.localize D.shell.p s (K.localReadout s)).smul (-1)
  have hJ : J.FiniteAt κ ρ s := (JetKernel.localize_finiteAt _ _ _ _ _).smul _
  have hsubK : (K.trim D.shell j).LowEquivalent R (K.add J) :=
    jetF54_trim_subtraction D j W hK hκ hρ hs le_rfl
  have hsubL : (L.trim D.shell j).LowEquivalent R (L.add J) := by
    have he := jetF54_trim_subtraction D j W hL hκ hρ hs le_rfl
    change (L.trim D.shell j).LowEquivalent R
      (L.add ((JetKernel.localize D.shell.p s (L.localReadout s)).smul (-1))) at he
    rwa [← hRead] at he
  have hLow := sourceRGAction_lowEquivalentOn_of_finiteAt D j h hK hL hκ.le hρ hs
  intro n φ hφ hS
  refine (hsubK n φ hφ).trans ((?_ : (K.add J).lowForm n φ = (L.add J).lowForm n φ).trans
    (hsubL n φ hφ).symm)
  rw [hK.lowForm_add hJ hκ.le hρ hs n φ hφ,
    hL.lowForm_add hJ hκ.le hρ hs n φ hφ, hLow n φ hφ hS]

end TiltedIsing.Impl.RG
