-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawShellInputMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3PinnedInputUnaryNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellIncrementNorm
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkDegreeSum
import TiltedIsing.Impl.RG.ReferenceUVTorusScaleParameters
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellMass
import TiltedIsing.Impl.Reference.NativeUVInputCompactGaussian

/-! # Normalized unary change of input in the Ward UV recursion -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

set_option backward.isDefEq.respectTransparency false in
/-- The change from wrapped plane inputs to torus inputs in the unary
native shell costs at most one eighth of the incoming raw defect in the
lower-scale norm. The constants precede width, period and cutoff. -/
theorem unitUnaryInput_le_on_compact
    (K : Set ℝ) (hK : IsCompact K) (ha : K ⊆ Ioi 0)
    (ε : ℝ) (he : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ δ > 0, ∀ κ R : ℝ, 0 ≤ κ → κ ≤ δ → 0 ≤ R →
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
      let I (K : NativeUVC3PinnedCoefficients) (r q : ℕ)
          (u : Finset (Fin (2*d r q))) (χ : Fin q → Bool) (β : Fin u.card → Bool × Bool)
          (j : Fin u.card ⊕ Fin q) :=
        nativeUVC3PinnedInputShellArity (r := r) T ht n (((h+1 : ℕ) : ℤ)-1) (h+1 : ℕ) 1 K χ u β j -
          nativeUVC3PinnedInputShellArity (r := r) T ht n (h+1 : ℕ) (h+1 : ℕ) 1 K χ u β j
      let V r q := referenceUV_torusSelectedSteinerMass T κ (referenceUV_fermionFugacity ε h) (U r q)
        (fun u χ β => (I C r q u.val χ β (j r q u) - I P r q u.val χ β (j r q u)))
      referenceUV_uvNormScale h * (∑' r, ∑' q, (ENNReal.ofReal R)^r * (0 : ℝ≥0∞)^q * V r q) ≤
        (1/8 : ℝ≥0∞) * D T a ht (ha hak) κ ε R unitTop n (h+1) := by
  obtain ⟨δ, Bline, hδ, hBline, Hline⟩ := nativeUVC3TorusShellEdgeMass_le 1 zero_lt_one
  refine ⟨δ, hδ, ?_⟩
  intro κ R hκ hκδ hR a hak L hL hL₁ hT n h hn d U hU j T ht C P I V
  letI : Fact (0 < T) := ⟨ht⟩
  let A := referenceUV_fermionFugacity ε (h+1 : ℕ)
  let f := referenceUV_fermionFugacity ε h
  let G := Real.sqrt (1000 * (2 : ℝ)^(h+1))
  let μ := Bline * (2 : ℝ)^(-((h+1 : ℕ) : ℤ))
  let τ := referenceUV_uvNormScale (h+1 : ℕ)
  let E := nativeUVC3PinnedInputMass T κ A (fun r q f χ β => C r q f χ β - P r q f χ β)
  let γ := ENNReal.ofReal R
  have hD := unitInputDefect_le_D a L (ha hak) hL hL₁ κ ε R hR n (h+1) (by omega)
  have hs : (h : ℤ) = ((h+1 : ℕ) : ℤ) - 1 := by omega
  have hf : f = A / Real.sqrt 2 := by
    unfold f A
    rw [hs, referenceUV_fermionFugacity_pred]
  obtain ⟨hA, _, hreserve, hreserve₂⟩ := referenceUV_uvReserves_of_small ε he ((h+1 : ℕ) : ℤ) hsmall
  have hv : Continuous (nativeUVTorusPotential T a ht (ha hak)) := by
    obtain ⟨_, _, _, _, _, _, H⟩ := nativeUVTorusPotential_uniformBounds_on_compact K hK ha 0 le_rfl
    exact (H a hak T ht hT).continuous
  have hline (ω : Bool) :
      (∫⁻ z, nativeUVC3TorusShellEdgeMass T ht (n+1) (h+1 : ℕ) ω κ z ∂volume) ≤
        ENNReal.ofReal μ :=
    Hline T ht (n+1) (h+1 : ℕ) ω κ (by omega) (by omega)
      (one_le_mul_of_one_le_of_one_le hT (one_le_zpow₀ (by norm_num) (by omega)))
      hκδ
  have hpoint (r q : ℕ) : V r q ≤ ENNReal.ofReal (25*(G/A)^2) * ∑' f', E r q f' := by
    have H := nativeUVC3PinnedInputUnaryArity_steinerNorm_le (r := r) T ht hT n (h+1)
      (by omega) C P (nativeUVC3PinnedTorusInputs_finite T a ht (ha hak) hv unitTop (h+1) n)
      (nativeUVC3PinnedWrappedPlaneInputs_finite T a (ha hak) unitTop (h+1) n (by omega))
      κ hκ (ENNReal.ofReal μ) hline f A
      (by unfold f referenceUV_fermionFugacity; positivity) hA
      (by simpa only [hf, zpow_natCast] using hreserve) (U r q) (hU r q) (j r q)
    have hrow (u : U r q) χ β :
        I C r q u.val χ β (j r q u) - I P r q u.val χ β (j r q u) =
        (nativeUVC3PinnedInputShellArity (r := r) T ht n (((h+1 : ℕ) : ℤ)-1) (h+1 : ℕ) 1 C χ u.val β (j r q u) -
          nativeUVC3PinnedInputShellArity (r := r) T ht n (((h+1 : ℕ) : ℤ)-1) (h+1 : ℕ) 1 P χ u.val β (j r q u)) -
        (nativeUVC3PinnedInputShellArity (r := r) T ht n (h+1 : ℕ) (h+1 : ℕ) 1 C χ u.val β (j r q u) -
          nativeUVC3PinnedInputShellArity (r := r) T ht n (h+1 : ℕ) (h+1 : ℕ) 1 P χ u.val β (j r q u)) := by
      dsimp only [I]
      abel
    unfold V referenceUV_torusSelectedSteinerMass
    simp_rw [hrow]
    simpa only [zpow_natCast] using H
  have hnorm : (∑' r, ∑' q, γ^r * (0 : ℝ≥0∞)^q * V r q) ≤
      (1/32 : ℝ≥0∞) * referenceUV_uvJointMass γ 0 E := by
    unfold referenceUV_uvJointMass
    rw [← ENNReal.tsum_mul_left]
    simp_rw [← ENNReal.tsum_mul_left (a := (1/32 : ℝ≥0∞))]
    refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
    rw [show ∀ x : ℝ≥0∞, 1 / 32 * (γ^r * (0 : ℝ≥0∞)^q * x) =
        γ^r * (0 : ℝ≥0∞)^q * (1 / 32 * x) from fun x => by ac_rfl]
    refine mul_le_mul' le_rfl ((hpoint r q).trans (mul_le_mul' ?_ le_rfl))
    simpa only [G, zpow_natCast] using hreserve₂
  have hscale : referenceUV_uvNormScale h = 4 * τ := by
    rw [hs, referenceUV_uvNormScale_pred]
  calc
    _ ≤ (4 * τ) * ((1/32 : ℝ≥0∞) * referenceUV_uvJointMass γ 0 E) := by
      rw [hscale]
      exact mul_le_mul' le_rfl hnorm
    _ = (1/8 : ℝ≥0∞) * (τ * referenceUV_uvJointMass γ 0 E) := by
      calc
        _ = (4 * (1/32 : ℝ≥0∞)) * (τ * referenceUV_uvJointMass γ 0 E) := by ac_rfl
        _ = _ := by
          congr 1
          have hfraction (m : ℕ) (hm : 0 < m) :
              ENNReal.ofReal (1/(m : ℝ)) = (1 : ℝ≥0∞)/(m : ℝ≥0∞) := by
            rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hm), ENNReal.ofReal_one,
              ENNReal.ofReal_natCast]
          have h32 : ENNReal.ofReal (1/32) = (1 : ℝ≥0∞)/32 := by
            simpa only [Nat.cast_ofNat] using hfraction 32 (by decide)
          have h8 : ENNReal.ofReal (1/8) = (1 : ℝ≥0∞)/8 := by
            simpa only [Nat.cast_ofNat] using hfraction 8 (by decide)
          rw [← h32, ← h8, ← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1 <;> norm_num
    _ ≤ _ := mul_le_mul' le_rfl hD

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
