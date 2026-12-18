-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDatumReplacement
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedCutoff
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticProjectionIdentity
import Mathlib.Tactic

/-! # The zero-momentum coefficient of a replaced marked datum -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory

/-- Tests supported at zero isolate the spatial sum of a single
zero-jet word in the full low-field pairing. -/
theorem sourceRGRaw_zeroJetPositionSum_eq_of_fullLowPairing
    {n : ℕ} (U W : SourceRGRawKernel) {R : ℝ} (hR : 0 ≤ R)
    {S : Set ℂ} (h₀ : 0 ∈ S) (b : Fin n → Fin 4)
    (h : ∀ φ : JetLowFamily R n,
      (∀ i a, ∀ᵐ q ∂(φ i a).spectralMeasure, q ∈ S) →
      (∑ α, ∑' x, U n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W n α x * ∏ l, φ.jetValue l (α l) (x l)) :
    (∑' x, U n (fun i => (b i, JetMultiIndex.zero)) x) =
      ∑' x, W n (fun i => (b i, JetMultiIndex.zero)) x := by
  classical
  let φ : JetLowFamily R n := fun i a => (sourceRGZeroMomentumTest b i a).weaken hR
  have hφ (i : Fin n) (a : Fin 4) : ∀ᵐ q ∂(φ i a).spectralMeasure, q ∈ S := by
    change ∀ᵐ q ∂(sourceRGZeroMomentumTest b i a).spectralMeasure, q ∈ S
    filter_upwards [(sourceRGZeroMomentumTest b i a).support] with q hq
    exact (norm_le_zero_iff.mp hq).symm ▸ h₀
  have hjet (i : Fin n) (a : JetLeg) (x : ℤ × ℤ) :
      φ.jetValue i a x = (sourceRGZeroMomentumTest b).jetValue i a x :=
    (sourceRGZeroMomentumTest b i a.1).weaken_jet_value hR a.2 _
  let α₀ : Fin n → JetLeg := fun i => (b i, JetMultiIndex.zero)
  have hsum (K : SourceRGRawKernel) :
      (∑ α : Fin n → JetLeg, ∑' x, K n α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑' x, K n α₀ x := by
    simp_rw [hjet, sourceRGZeroMomentumTest_prod]
    rw [Finset.sum_eq_single α₀]
    · simp [α₀]
    · intro α _ hne
      simp [α₀] at hne
      simp [hne]
    · simp
  have h' := h φ hφ
  rwa [hsum U, hsum W] at h'

/-- The signed zero-jet position sum is unchanged when the running
marked input is replaced by its full adapted representative.
This applies to the two-field local output with all four flavor
pairs (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledOneSourceColorContraction_zeroJet_eq_of_discMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (U W : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (hW : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖W i.1 i.2.1 i.2.2‖)
    (hPair : ∀ φ : JetLowFamily Real.pi (d.degree root + 2),
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U (d.degree root + 2) α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W (d.degree root + 2) α x * ∏ l, φ.jetValue l (α l) (x l))
    (b : Fin d.external → Fin 4) :
    let g := sourceRGPairing D shells j
    let C (Y : SourceRGRawKernel) :=
      sourceRGRawColorContraction g (r + 1) d (Function.update (fun _ => V.value) root Y)
    (∑' x, C U d.external (fun i => (b i, JetMultiIndex.zero)) x) =
      ∑' x, C W d.external (fun i => (b i, JetMultiIndex.zero)) x := by
  intro g C
  have h₀ : (0 : ℂ) ∈ jetAdaptedLowRegion D (j + 1) := by
    have hp : 0 ≤ infraredScale D.shell (j + 1) := div_nonneg D.shell.dStar.property.le (by positivity)
    have hb : 0 ≤ 2 * infraredScale D.shell (j + 1) := by positivity
    change momentumNorm (D.A (0 : ℝ × ℝ)) ≤ _
    rw [map_zero]
    simpa [momentumNorm] using hb
  apply sourceRGRaw_zeroJetPositionSum_eq_of_fullLowPairing
    (R := Real.pi) (S := jetAdaptedLowRegion D (j + 1)) (C U) (C W) Real.pi_pos.le h₀ b
  intro φ hφ
  exact hmsosSampledOneSourceColorContraction_tested_eq_of_discMass D shells j hρ hs H
    d root V hV U W hU hW hPair le_rfl φ hφ

set_option backward.isDefEq.respectTransparency false in
/-- The local bilinear readout is invariant under adapted replacement
of the marked input in a single signed color datum. A datum outside
the bilinear output sector has zero readout. -/
theorem hmsosSampledOneSourceColorContraction_bilinearReadout_eq_of_discMass
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (hρ : 0 < ρ) (hs : infraredScale D.shell j ≤ 1)
    (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (V : JetKernel D.shell.p) (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (U W : SourceRGRawKernel)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖U i.1 i.2.1 i.2.2‖)
    (hW : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ (infraredScale D.shell j) 0 i * ‖W i.1 i.2.1 i.2.2‖)
    (hPair : ∀ φ : JetLowFamily Real.pi (d.degree root + 2),
      (∀ l a, ∀ᵐ q ∂(φ l a).spectralMeasure, q ∈ jetAdaptedLowRegion D j) →
      (∑ α, ∑' x, U (d.degree root + 2) α x * ∏ l, φ.jetValue l (α l) (x l)) =
        ∑ α, ∑' x, W (d.degree root + 2) α x * ∏ l, φ.jetValue l (α l) (x l))
    (w w' : Fin 2) :
    let g := sourceRGPairing D shells j
    let C (Y : SourceRGRawKernel) :=
      sourceRGRawColorContraction g (r + 1) d (Function.update (fun _ => V.value) root Y)
    sourceRGRawBilinearReadout (C U) w w' = sourceRGRawBilinearReadout (C W) w w' := by
  intro g C
  by_cases hd : d.external = 2
  · let A (Y : SourceRGRawKernel) := jetKernelOneStepAlternatingContraction
      (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawMaskedInput d.family d.mask (Function.update (fun _ => V.value) root Y))
    let b : Fin d.external → Fin 4 := fun i => ![jetBlackLabel w, jetWhiteLabel w'] (Fin.cast hd i)
    have he (Y : SourceRGRawKernel) : sourceRGRawBilinearReadout (C Y) w w' =
        ∑' x, C Y d.external (fun i => (b i, JetMultiIndex.zero)) x := by
      change (∑' x, sourceRGRawSector (A Y) 2 ![(jetBlackLabel w, JetMultiIndex.zero),
        (jetWhiteLabel w', JetMultiIndex.zero)] x) =
          ∑' x, sourceRGRawSector (A Y) d.external (fun i => (b i, JetMultiIndex.zero)) x
      simp only [sourceRGRawSector_bilinear_tsum hd (A Y) w w', b]
      apply tsum_congr
      intro x
      rw [sourceRGRawSector, dite_eq_left rfl]
    rw [he U, he W]
    exact hmsosSampledOneSourceColorContraction_zeroJet_eq_of_discMass D shells j hρ hs H
      d root V hV U W hU hW hPair b
  · have hz (Y : SourceRGRawKernel) α x : C Y 2 α x = 0 := dite_eq_right (Ne.symm hd)
    simp only [sourceRGRawBilinearReadout, hz, tsum_zero]

end TiltedIsing.Impl.RG
