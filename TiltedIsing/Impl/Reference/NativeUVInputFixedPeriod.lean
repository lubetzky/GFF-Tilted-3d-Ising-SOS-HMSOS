-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.ReferenceUVTorusCarryNorm
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientParity
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
import Mathlib.Tactic

/-! # Removal of the upper cutoff at a fixed real period -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem nativeNextCoefficient_difference_le
    {f m : ℕ} (hf : 2 ≤ f ∧ Even f)
    (L w : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < w) (h N : ℕ)
    (κ ε ρ : ℝ) (γ B : ℝ≥0∞) (hv : Continuous (nativeUVTorusPotential L w hL hw))
    (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m) (r : ℕ)
    (hB : referenceUV_torusNormalizedCutoffDifference L hL (h+N+1) h (N+1) N
      (nativeUVTorusPotential L w hL hw) κ ε ρ γ ≤ B) :
    let τ := referenceUV_uvNormScale h
    let ζ := referenceUV_sourceFugacity ρ h
    let a := ENNReal.ofReal ((referenceUV_fermionFugacity ε h)^f)
    (γ^r * (τ * ζ^m * a)) *
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
        (nativeUVCoefficient L hL w hw h (h+N+1) r χ α j -
          nativeUVCoefficient L hL w hw h (h+N) r χ α j).variation) ≤ B := by
  classical
  intro τ ζ a
  let v := nativeUVTorusPotential L w hL hw
  let H := h+N+1
  let j₀ : Fin f ⊕ Fin m := finSumFinEquiv.symm ⟨0, by omega⟩
  let Δ (c : Fin m → Bool) (o : Fin f → Bool × Bool) (i : Fin f ⊕ Fin m) :=
    referenceUV_torusCoefficient (r := r) L hL v c o H h (N+1) i -
      referenceUV_torusCoefficient (r := r) L hL v c o H h N i
  let mass (c : Fin m → Bool) (o : Fin f → Bool × Bool) (i : Fin f ⊕ Fin m) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(Δ c o i).variation
  have hD :
      nativeUVCoefficient L hL w hw h (h+N+1) r χ α j -
        nativeUVCoefficient L hL w hw h (h+N) r χ α j = Δ χ α j := by
    unfold nativeUVCoefficient Δ
    rw [show h+N+1-h = N+1 by omega, show h+N-h = N by omega]
    rw [referenceUV_torusCoefficient_eq_of_ambient L hL v χ α (h+N) H h N (by omega) (by omega) j]
  have hr : mass χ α j = mass χ α j₀ := by
    by_cases hq : r+m = 0
    · obtain ⟨rfl, rfl⟩ : r = 0 ∧ m = 0 := by omega
      simp [mass, Δ, referenceUV_torusCoefficient_zeroCouplingOrder_at_zeroSources]
    · letI : Nonempty (Fin (r+m)) := ⟨⟨0, by omega⟩⟩
      exact referenceUV_torusCoefficientDifference_steinerMass_reanchor L hL v hv χ α H h
        (N+1) N κ j j₀
  have hmass : mass χ α j₀ ≤ ∑ c, ∑ o, mass c o j₀ :=
    (Finset.single_le_sum (f := fun o => mass χ o j₀) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun c => ∑ o, mass c o j₀)
        (fun _ _ => zero_le) (Finset.mem_univ χ))
  let A := referenceUV_torusSteinerInputDifferenceMass L hL v H h (N+1) N κ
    (referenceUV_fermionFugacity ε h)
  let D (r m f : ℕ) := γ^r * ζ^m * A r m f
  have hsum : D r m f ≤ referenceUV_uvJointMass γ ζ A :=
    (ENNReal.le_tsum (f := D r m) f).trans
      ((ENNReal.le_tsum (f := fun k => ∑' i, D r k i) m).trans
        (ENNReal.le_tsum (f := fun k => ∑' j, ∑' i, D k j i) r))
  rw [hD]
  change _ * mass χ α j ≤ B
  rw [hr]
  refine (mul_le_mul' le_rfl hmass).trans ?_
  calc
    _ = τ * D r m f := by
      unfold D A
      rw [referenceUV_torusSteinerInputDifferenceMass, dif_pos hf]
      change _ = τ * (γ^r * ζ^m * (a * ∑ c, ∑ o, mass c o j₀))
      ac_rfl
    _ ≤ τ * referenceUV_uvJointMass γ ζ A := mul_le_mul' le_rfl hsum
    _ ≤ B := hB

/-- In every positive even field degree the native coefficients at fixed
side and lower scale have an upper-cutoff limit, with the whole series
converging on a smaller coupling disc. Arbitrary output anchors are
allowed. -/
theorem nativeUVInput_fixedPeriod_fermion
    (w : ℝ) (hw : 0 < w) :
    ∃ κ > 0, ∃ γ > 0, ∀ (h f m : ℕ), (2 ≤ f ∧ Even f) →
      ∃ E : ℝ≥0∞, E ≠ ⊤ ∧
        ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L), 1 ≤ L →
        ∀ (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin m),
          ∃ U : ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ,
            let err M := ∑' r, ENNReal.ofReal (γ^r) * ∫⁻ x,
              referenceUV_torusSteinerWeight L κ x ∂
                (nativeUVCoefficient L hL w hw h (max h M) r χ α j - U r).variation
            (∀ M, err M ≤ E * (3/4 : ℝ≥0∞)^(M-h)) ∧ Tendsto err atTop (𝓝 0) := by
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : Real.sqrt 1000*ε ≤ 1/64 := by
    dsimp [ε]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨κ, hκ, ρ, hρ, γ₀, hγ, K, hK, d, hd, hcmp⟩ :=
    nativeUVInput_scaleComparison w hw ε hε hsmall
  obtain ⟨_, _, _, _, _, _, hPot⟩ := nativeUVTorusPotential_uniformBounds w κ hw hκ.le
  refine ⟨κ, hκ, γ₀/2, by positivity, ?_⟩
  intro h f m hf
  let g := ENNReal.ofReal γ₀
  let g' := ENNReal.ofReal (γ₀/2)
  let a := referenceUV_uvNormScale h * referenceUV_sourceFugacity ρ h ^ m *
    ENNReal.ofReal ((referenceUV_fermionFugacity ε h)^f)
  let B := ENNReal.ofReal (2*(K+d))
  let θ : ℝ≥0∞ := 3/4
  have hg : g ≠ 0 := (ENNReal.ofReal_pos.mpr hγ).ne'
  have hgt : g ≠ ⊤ := ENNReal.ofReal_ne_top
  have ha : a ≠ 0 := by
    unfold a referenceUV_uvNormScale referenceUV_sourceFugacity referenceUV_fermionFugacity
    exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hat : a ≠ ⊤ := by unfold a referenceUV_uvNormScale referenceUV_sourceFugacity; finiteness
  have hθ : θ < 1 := by
    apply (ENNReal.toReal_lt_toReal (by unfold θ; finiteness) (by finiteness)).mp
    norm_num [θ, ENNReal.toReal_div]
  have hdisc : g'*g⁻¹ < 1 := by
    change ENNReal.ofReal (γ₀/2) * (ENNReal.ofReal γ₀)⁻¹ < 1
    rw [← ENNReal.ofReal_inv_of_pos hγ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ γ₀/2),
      ← ENNReal.ofReal_one]
    apply ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1) |>.2
    calc
      γ₀/2 * γ₀⁻¹ = 1/2 := by field_simp
      _ < 1 := by norm_num
  let E := (B*a⁻¹)*(1-θ)⁻¹*(1-g'*g⁻¹)⁻¹
  have hinv (q : ℝ≥0∞) (hq : q < 1) : (1-q)⁻¹ ≠ ⊤ := by
    rw [← ENNReal.tsum_geometric]
    exact (tsum_geometric_lt_top.mpr hq).ne
  have hE : E ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (by unfold B; finiteness) (hinv θ hθ)) (hinv _ hdisc)
  refine ⟨E, hE, ?_⟩
  intro L _ hL hs χ α j
  letI : Nonempty (Fin f ⊕ Fin m) := ⟨j⟩
  let W r N := nativeUVCoefficient L hL w hw h (h+N) r χ α j
  let normAt (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂V.variation
  have hstep (r N : ℕ) : normAt (W r (N+1) - W r N) ≤ (B*a⁻¹)*g⁻¹^r*θ^N := by
    have H := (hcmp L hL hs (h+N+1) γ₀ hγ.le le_rfl).2 h N 1 (by omega) (by omega)
    have hQ : referenceUV_torusNormalizedCutoffDifference L hL (h+N+1) h (N+1) N
        (nativeUVTorusPotential L w hL hw) κ ε ρ g ≤ B*θ^N := by
      refine H.trans_eq ?_
      unfold B θ
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*(K+d)), ENNReal.ofReal_pow (by norm_num)]
      norm_num [ENNReal.ofReal_div_of_pos]
    have hh := nativeNextCoefficient_difference_le hf L w hL hw h N κ ε ρ g (B*θ^N)
      (hPot L hL hs).continuous χ α j r hQ
    change (g^r*a) * normAt (W r (N+1) - W r N) ≤ B*θ^N at hh
    have hi : (g^r*a)⁻¹ * (g^r*a) = 1 :=
      ENNReal.inv_mul_cancel (mul_ne_zero (pow_ne_zero _ hg) ha)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top hgt) hat)
    have hx := mul_le_mul' (le_rfl (a := (g^r*a)⁻¹)) hh
    rw [← mul_assoc, hi, one_mul] at hx
    refine hx.trans_eq ?_
    rw [ENNReal.mul_inv (Or.inl (pow_ne_zero _ hg)) (Or.inr ha), ENNReal.inv_pow]
    ac_rfl
  have hc := referenceUV_allDegree_limit_of_cutoff_increments
    (fun _ => (Fin f ⊕ Fin m) → ℝ × ℝ) W
    (fun _ => referenceUV_torusSteinerWeight L κ)
    (fun _ => referenceUV_torusSteinerWeight_one_le L κ hκ.le)
    (B*a⁻¹) g' g⁻¹ θ (by unfold B; finiteness) (by simpa using hg) hθ hdisc hstep
  obtain ⟨U, hU⟩ := hc
  have hrate (M : ℕ) :
      (∑' r, ENNReal.ofReal ((γ₀/2)^r) * ∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(nativeUVCoefficient L hL w hw h (max h M) r χ α j - U r).variation) ≤ E * θ^(M-h) := by
    have he : h+(M-h) = max h M := by omega
    have hneg (r : ℕ) : normAt (W r (M-h) - U r) = normAt (U r - W r (M-h)) := by
      unfold normAt
      rw [← neg_sub (W r (M-h)) (U r), VectorMeasure.variation_neg]
    calc
      _ = ∑' r, g'^r * normAt (W r (M-h) - U r) := by
        simp only [W, he, normAt, g', ← ENNReal.ofReal_pow (by positivity : 0 ≤ γ₀/2)]
      _ ≤ (B*a⁻¹) * θ^(M-h) * (1-θ)⁻¹ * (1-g'*g⁻¹)⁻¹ := by
        simp only [hneg, normAt]
        exact (hU (M-h)).1
      _ = E * θ^(M-h) := by unfold E; ac_rfl
  refine ⟨U, hrate, ?_⟩
  have hθrate : Tendsto (fun M : ℕ => E * θ^(M-h)) atTop (𝓝 0) := by
    have hP := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ).comp (tendsto_sub_atTop_nat h)
    simpa only [Function.comp_apply, mul_zero] using ENNReal.Tendsto.const_mul hP (Or.inr hE)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hθrate
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hrate)

end TiltedIsing.Impl.Reference
