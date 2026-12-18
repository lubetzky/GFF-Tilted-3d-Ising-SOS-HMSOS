-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawShellReserve
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputNonlinearShell
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementNorm
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import TiltedIsing.Impl.RG.ReferenceUVTorusScaleParameters
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian

/-! # Normalized nonlinear change of input in the Ward UV recursion -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

private theorem pinnedInputMass_mono_exponent (T κ δ F : ℝ) [Fact (0 < T)]
    (hκδ : κ ≤ δ) (K : NativeUVC3PinnedCoefficients) (r q f : ℕ) :
    nativeUVC3PinnedInputMass T κ F K r q f ≤ nativeUVC3PinnedInputMass T δ F K r q f := by
  unfold nativeUVC3PinnedInputMass
  split
  · rename_i hf
    letI : Nonempty (Fin f ⊕ Fin q) := ⟨.inl ⟨0, by omega⟩⟩
    exact mul_le_mul' le_rfl (Finset.sum_le_sum fun χ _ => Finset.sum_le_sum fun β _ =>
      lintegral_mono (referenceTorus_torusSteinerWeight_mono T hκδ))
  · exact le_rfl

/-- The change from wrapped plane inputs to torus inputs in the nonlinear
native shell costs at most four times the incoming raw defect in the
lower-scale norm. The constants precede width, period and cutoff. -/
theorem unitNonlinearInput_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∃ R₀ > 0, ∀ κ R : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ R → R ≤ R₀ →
    ∀ (a : ℝ) (hak : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ L → 1 ≤ a*L →
    ∀ (n h : ℕ), h < n →
    ∀ (d : ℕ → ℕ → ℕ) (U : ∀ r q, Finset (Finset (Fin (2*d r q)))),
      (∀ r q, Set.InjOn (Finset.card : Finset (Fin (2*d r q)) → ℕ) ↑(U r q)) →
    ∀ (j : ∀ r q, ∀ u : U r q, Fin u.val.card ⊕ Fin q),
      let T := a*L
      let ht := mul_pos (ha hak) hL
      letI : Fact (0 < T) := ⟨ht⟩
      let C := nativeUVC3PinnedTorusInputs T a ht (ha hak) unitTop (h+1) n
      let P := nativeUVC3PinnedWrappedPlaneInputs T a unitTop (h+1) n
      let V r q := referenceUV_torusSelectedSteinerMass T κ (referenceUV_fermionFugacity ε h) (U r q)
        (fun u χ β => nativeUVC3PinnedInputNonlinearShell (r := r) T ht n (h+1) C χ u.val β (j r q u) -
          nativeUVC3PinnedInputNonlinearShell (r := r) T ht n (h+1) P χ u.val β (j r q u))
      referenceUV_uvNormScale h * (∑' r, ∑' q, (ENNReal.ofReal R)^r * (0 : ℝ≥0∞)^q * V r q) ≤
        4 * D T a ht (ha hak) κ ε R unitTop n (h+1) := by
  obtain ⟨δline, Bline, hδline, hBline, Hline⟩ := nativeUVC3TorusShellEdgeMass_le 1 zero_lt_one
  obtain ⟨δmass, hδmass, R₀, hR₀, N, hN, Hcap⟩ :=
    unitInputCaps_on_compact K hK ha ε he hsmall
  let θ : ℝ := 1/(1+Bline*N)
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ₁ : θ ≤ 1 := by
    unfold θ
    exact div_le_one_of_le₀ (by linarith [mul_nonneg hBline.le hN.le]) (by positivity)
  refine ⟨min δline δmass, lt_min hδline hδmass, θ*R₀, mul_pos hθ hR₀, ?_⟩
  intro κ R hκ hκδ hR hRR a hak L hL hL₁ hT n h hn d U hU j T ht C P V
  letI : Fact (0 < T) := ⟨ht⟩
  let A := referenceUV_fermionFugacity ε (h+1 : ℕ)
  let f := referenceUV_fermionFugacity ε h
  let μ := Bline * (2 : ℝ)^(-((h+1 : ℕ) : ℤ))
  let Γ := 1000 * (2 : ℝ)^(h+1)
  let η := ENNReal.ofReal (μ/Γ)
  let τ := referenceUV_uvNormScale (h+1 : ℕ)
  let B := τ⁻¹ * (ENNReal.ofReal θ * ENNReal.ofReal N)
  let W := fun r q f => nativeUVC3PinnedInputMass T κ A C r q f + nativeUVC3PinnedInputMass T κ A P r q f
  let E := nativeUVC3PinnedInputMass T κ A (fun r q f χ β => C r q f χ β - P r q f χ β)
  let γ := ENNReal.ofReal R
  have hτ₀ : τ ≠ 0 := by
    unfold τ referenceUV_uvNormScale
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hτtop : τ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD := unitInputDefect_le_D a L (ha hak) hL hL₁ κ ε R hR n (h+1) (by omega)
  have hw : referenceUV_uvJointMass γ 0 W ≤ 2*B := by
    have hR' : R/θ ≤ R₀ := (div_le_iff₀ hθ).mpr (by simpa only [mul_comm] using hRR)
    have hc := Hcap (R/θ) (div_nonneg hR hθ.le) hR' (ENNReal.ofReal θ)
      (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hθ₁)
      a hak T ht hT n (h+1) (by omega)
    rw [← ENNReal.ofReal_mul hθ.le, ← mul_div_assoc, mul_div_cancel_left₀ _ hθ.ne'] at hc
    have hle : τ * referenceUV_uvJointMass γ 0 W ≤ ENNReal.ofReal θ * (2 * ENNReal.ofReal N) := by
      refine (mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q =>
        ENNReal.tsum_le_tsum fun f' => mul_le_mul' le_rfl ?_)).trans hc
      exact add_le_add (pinnedInputMass_mono_exponent T κ δmass A (hκδ.trans (min_le_right _ _)) C r q f')
        (pinnedInputMass_mono_exponent T κ δmass A (hκδ.trans (min_le_right _ _)) P r q f')
    have hle' := mul_le_mul' (le_refl τ⁻¹) hle
    rw [← mul_assoc, ENNReal.inv_mul_cancel hτ₀ hτtop, one_mul] at hle'
    exact hle'.trans_eq (by unfold B; ac_rfl)
  have hη : η * B ≤ 1 := by
    have hscale : η = ENNReal.ofReal (Bline/1000) * τ := by
      simpa only [η, μ, Γ, τ, zpow_natCast] using
        referenceUV_shellBranchingParameter_eq_scaled Bline ((h+1 : ℕ) : ℤ)
    rw [hscale, show B = τ⁻¹ * (ENNReal.ofReal θ * ENNReal.ofReal N) from rfl]
    rw [mul_assoc, ← mul_assoc τ, ENNReal.mul_inv_cancel hτ₀ hτtop, one_mul,
      ← ENNReal.ofReal_mul hθ.le, ← ENNReal.ofReal_mul (by positivity)]
    have hbudget : Bline/1000*(θ*N) ≤ 1 := by
      rw [show Bline/1000*(θ*N) = (Bline*N/1000)/(1+Bline*N) by unfold θ; ring]
      exact (div_le_one (by positivity)).mpr (by nlinarith [mul_nonneg hBline.le hN.le])
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hbudget
  have hs : (h : ℤ) = ((h+1 : ℕ) : ℤ) - 1 := by omega
  have hf : f = A / Real.sqrt 2 := by
    unfold f A
    rw [hs, referenceUV_fermionFugacity_pred]
  obtain ⟨hA, hreserve, _, _⟩ := referenceUV_uvReserves_of_small ε he ((h+1 : ℕ) : ℤ) hsmall
  have hv : Continuous (nativeUVTorusPotential T a ht (ha hak)) := by
    obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK ha 0 le_rfl
    exact (H a hak T ht hT).continuous
  have hline (ω : Bool) :
      (∫⁻ z, nativeUVC3TorusShellEdgeMass T ht (n+1) (h+1 : ℕ) ω κ z ∂volume) ≤
        ENNReal.ofReal μ :=
    Hline T ht (n+1) (h+1 : ℕ) ω κ (by omega) (by omega)
      (one_le_mul_of_one_le_of_one_le hT (one_le_zpow₀ (by norm_num) (by omega)))
      (hκδ.trans (min_le_left _ _))
  have hnon := nativeUVC3PinnedInputNonlinearShell_summedNorm_le T ht hT n (h+1) (by omega)
    C P (nativeUVC3PinnedTorusInputs_finite T a ht (ha hak) hv unitTop (h+1) n)
    (nativeUVC3PinnedWrappedPlaneInputs_finite T a (ha hak) unitTop (h+1) n (by omega))
    κ μ f A hκ (by unfold μ; positivity) (by unfold f referenceUV_fermionFugacity; positivity)
    (by simpa only [hf, zpow_natCast] using hreserve) hline γ 0 d U hU j B hη hw
  change (∑' r, ∑' q, γ^r * (0 : ℝ≥0∞)^q * V r q) ≤ η*B*
    referenceUV_uvJointMass γ 0 E at hnon
  have hscale : referenceUV_uvNormScale h = 4 * τ := by
    rw [hs, referenceUV_uvNormScale_pred]
  rw [hscale, mul_assoc]
  refine mul_le_mul' le_rfl ((mul_le_mul' le_rfl hnon).trans ?_)
  have hbranch : η*B*referenceUV_uvJointMass γ 0 E ≤ referenceUV_uvJointMass γ 0 E := by
    simpa only [one_mul] using (mul_le_mul' hη (le_refl (referenceUV_uvJointMass γ 0 E)))
  exact (mul_le_mul' le_rfl hbranch).trans hD

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
