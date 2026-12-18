-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightEdgeSpectralSymmetry
import Mathlib.Tactic

/-!
# Low-momentum assembly: from a pointwise decomposition to the edge spectral expansion

The pure analysis of the last paragraphs of the proof of `lem:low-momentum-density-comparison`
(the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`], from `eq:two-density-shell` on): if the edge spectral
density is, almost everywhere on a ball around zero, the sum of an ultraviolet difference with a
Lipschitz modulus, a dyadic series of signed shell differences obeying `eq:two-density-shell`
and a Ward multiplier with the expansion `C + v vᵀ conj L/L + conj v conj vᵀ L/conj L + O(|p|^ε)`,
then it has the expansion `EdgeSpectralExpansion`. The dyadic sum gives the Hölder modulus
`|p|^{b/2}` (any exponent below `b` suffices).
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate ContDiff

namespace TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
noncomputable section

local notation "Plane" => HeightTestPlane

/-- `min 1 y ≤ y ^ a` for `y ≥ 0` and `0 < a ≤ 1`. -/
theorem min_one_le_rpow {y a : ℝ} (hy : 0 ≤ y) (ha : 0 < a) (ha1 : a ≤ 1) :
    min 1 y ≤ y ^ a := by
  rcases le_total y 1 with h | h
  · rw [min_eq_right h]
    exact Real.self_le_rpow_of_le_one hy h ha1
  · rw [min_eq_left h]
    exact Real.one_le_rpow h ha.le

/-- Termwise dyadic bound. -/
theorem dyadic_term_le {b u : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hu : 0 ≤ u) (j : ℕ) :
    ((2 : ℝ) ^ (-b)) ^ j * min 1 (u * 2 ^ j) ≤ u ^ (b / 2) * ((2 : ℝ) ^ (-(b / 2))) ^ j := by
  have ha : 0 < b / 2 := by positivity
  have ha1 : b / 2 ≤ 1 := by linarith
  have h1 : min 1 (u * 2 ^ j) ≤ (u * 2 ^ j) ^ (b / 2) :=
    min_one_le_rpow (by positivity) ha ha1
  have h2 : ((2 : ℝ) ^ (-b)) ^ j * (u * 2 ^ j) ^ (b / 2) =
      u ^ (b / 2) * ((2 : ℝ) ^ (-(b / 2))) ^ j := by
    have e1 : ((2 : ℝ) ^ (-b)) ^ j = (2 : ℝ) ^ ((-b) * (j : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have e2 : ((2 : ℝ) ^ j) ^ (b / 2) = (2 : ℝ) ^ ((j : ℝ) * (b / 2)) := by
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num)]
    have e3 : ((2 : ℝ) ^ (-(b / 2))) ^ j = (2 : ℝ) ^ ((-(b / 2)) * (j : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    rw [Real.mul_rpow hu (by positivity), e1, e2, e3]
    calc (2 : ℝ) ^ ((-b) * (j : ℝ)) * (u ^ (b / 2) * (2 : ℝ) ^ ((j : ℝ) * (b / 2)))
        = u ^ (b / 2) * ((2 : ℝ) ^ ((-b) * (j : ℝ)) * (2 : ℝ) ^ ((j : ℝ) * (b / 2))) := by ring
      _ = _ := by
        rw [← Real.rpow_add (by norm_num)]
        congr 2
        ring
  calc _ ≤ ((2 : ℝ) ^ (-b)) ^ j * (u * 2 ^ j) ^ (b / 2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := h2

/-- The dyadic series of signed shell differences is Hölder at zero with exponent `b/2`. -/
theorem dyadic_series_variation {b d B : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hd : 0 < d) (hB : 0 ≤ B)
    (R : ℕ → Plane → ℂ)
    (h0 : ∀ j, ‖R j 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j)
    (p : Plane)
    (h1 : ∀ j, ‖R j p - R j 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j * min 1 (‖p‖ / (d / 2 ^ j))) :
    Summable (fun j => ‖R j p‖) ∧ Summable (fun j => ‖R j 0‖) ∧
      ‖(∑' j, R j p) - ∑' j, R j 0‖ ≤
        B * (1 - (2 : ℝ) ^ (-(b / 2)))⁻¹ * (‖p‖ / d) ^ (b / 2) := by
  have hr : (2 : ℝ) ^ (-b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr' : (2 : ℝ) ^ (-(b / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hr0 : 0 ≤ (2 : ℝ) ^ (-b) := by positivity
  have hr0' : 0 ≤ (2 : ℝ) ^ (-(b / 2)) := by positivity
  have hgeo : Summable (fun j : ℕ => ((2 : ℝ) ^ (-b)) ^ j) := summable_geometric_of_lt_one hr0 hr
  have hgeo' : Summable (fun j : ℕ => ((2 : ℝ) ^ (-(b / 2))) ^ j) :=
    summable_geometric_of_lt_one hr0' hr'
  set u : ℝ := ‖p‖ / d with hu
  have hu0 : 0 ≤ u := by positivity
  have hdiff : ∀ j, ‖R j p - R j 0‖ ≤ B * (u ^ (b / 2) * ((2 : ℝ) ^ (-(b / 2))) ^ j) := by
    intro j
    have hmin : min 1 (‖p‖ / (d / 2 ^ j)) = min 1 (u * 2 ^ j) := by
      congr 1
      rw [hu]; field_simp
    calc ‖R j p - R j 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j * min 1 (‖p‖ / (d / 2 ^ j)) := h1 j
      _ = B * (((2 : ℝ) ^ (-b)) ^ j * min 1 (u * 2 ^ j)) := by rw [hmin]; ring
      _ ≤ B * (u ^ (b / 2) * ((2 : ℝ) ^ (-(b / 2))) ^ j) :=
        mul_le_mul_of_nonneg_left (dyadic_term_le hb hb1 hu0 j) hB
  have hs0 : Summable (fun j => ‖R j 0‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h0 (hgeo.mul_left B)
  have hsd : Summable (fun j => ‖R j p - R j 0‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdiff
      ((hgeo'.mul_left (u ^ (b / 2))).mul_left B)
  have hsp : Summable (fun j => ‖R j p‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => ?_) (hs0.add hsd)
    calc ‖R j p‖ = ‖R j 0 + (R j p - R j 0)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
  refine ⟨hsp, hs0, ?_⟩
  have hp1 : Summable (fun j => R j p) := hsp.of_norm
  have hp0 : Summable (fun j => R j 0) := hs0.of_norm
  rw [← hp1.tsum_sub hp0]
  calc ‖∑' j, (R j p - R j 0)‖ ≤ ∑' j, ‖R j p - R j 0‖ := norm_tsum_le_tsum_norm hsd
    _ ≤ ∑' j, B * (u ^ (b / 2) * ((2 : ℝ) ^ (-(b / 2))) ^ j) :=
        hsd.tsum_le_tsum hdiff ((hgeo'.mul_left (u ^ (b / 2))).mul_left B)
    _ = B * (u ^ (b / 2) * (1 - (2 : ℝ) ^ (-(b / 2)))⁻¹) := by
        rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0' hr']
    _ = _ := by ring

/-- The pointwise assembly of `lem:low-momentum-density-comparison`: an almost-everywhere
decomposition of the edge spectral density near zero into an ultraviolet difference, a dyadic
series of shell differences and a Ward multiplier gives `EdgeSpectralExpansion`, with the
constant term the sum of the three values at zero, made real symmetric by
`edgeSpectralExpansion_of_complexConstant`. -/
theorem edgeSpectralExpansion_of_pointwiseDecomposition {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (AD : Plane ≃ₗ[ℝ] Plane)
    (UVd : Fin 3 → Fin 3 → Plane → ℂ) (R : ℕ → Fin 3 → Fin 3 → Plane → ℂ)
    (W : Fin 3 → Fin 3 → Plane → ℂ) (Cw : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ)
    {r d B D K ε b : ℝ} (hv : ∀ i, v i ≠ 0) (hr : 0 < r) (hrπ : r ≤ Real.pi) (hd : 0 < d)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (hdec : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i t : Fin 3,
      F i t (momentumTorusPoint p) = UVd i t p + (∑' j, R j i t p) + W i t p)
    (hUV : ∀ i t : Fin 3, ∀ p ∈ ball (0 : Plane) r, ‖UVd i t p - UVd i t 0‖ ≤ D * ‖p‖)
    (hR0 : ∀ i t : Fin 3, ∀ j, ‖R j i t 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j)
    (hR1 : ∀ i t : Fin 3, ∀ j, ∀ p ∈ ball (0 : Plane) r,
      ‖R j i t p - R j i t 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j * min 1 (‖p‖ / (d / 2 ^ j)))
    (hW : ∀ i t : Fin 3, ∀ p ∈ ball (0 : Plane) r, p ≠ 0 →
      ‖W i t p - (Cw i t +
        v i * v t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (v i) * conj (v t) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
          K * ‖p‖ ^ ε) :
    EdgeSpectralExpansion (fun p r s => F r s (momentumTorusPoint p)) AD := by
  set e : ℝ := min ε (b / 2) with he
  have he0 : 0 < e := lt_min hε (by positivity)
  have heε : e ≤ ε := min_le_left _ _
  have heb : e ≤ b / 2 := min_le_right _ _
  set r' : ℝ := min r 1 with hr'
  have hr'0 : 0 < r' := lt_min hr one_pos
  have hr'r : r' ≤ r := min_le_left _ _
  have hr'1 : r' ≤ 1 := min_le_right _ _
  have hr'π : r' ≤ Real.pi := hr'r.trans hrπ
  set c : ℝ := (1 - (2 : ℝ) ^ (-(b / 2)))⁻¹ with hc
  have hr2 : (2 : ℝ) ^ (-(b / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc0 : 0 ≤ c := (inv_pos.2 (sub_pos.2 hr2)).le
  set K' : ℝ := D + B * c / d ^ (b / 2) + K with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hne : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), p ≠ 0 := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  have hmem : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), p ∈ ball (0 : Plane) r :=
    ae_restrict_mem measurableSet_ball
  have hvar : ∀ i t : Fin 3, ∀ p ∈ ball (0 : Plane) r,
      ‖(∑' j, R j i t p) - ∑' j, R j i t 0‖ ≤ B * c * (‖p‖ / d) ^ (b / 2) := fun i t p hp =>
    (dyadic_series_variation hb hb1 hd hB (fun j => R j i t) (hR0 i t) p
      (fun j => hR1 i t j p hp)).2.2
  refine edgeSpectralExpansion_of_complexConstant hF AD
    (Matrix.of fun i t => UVd i t 0 + ∑' j, R j i t 0 + Cw i t) v hv he0 hr'0 hr'π hK'0 ?_
  have hmain : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i t : Fin 3,
      p ∈ ball (0 : Plane) r → p ≠ 0 → ‖F i t (momentumTorusPoint p) -
        ((UVd i t 0 + ∑' j, R j i t 0 + Cw i t) +
          v i * v t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
          conj (v i) * conj (v t) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
        D * ‖p‖ + B * c * (‖p‖ / d) ^ (b / 2) + K * ‖p‖ ^ ε := by
    filter_upwards [hdec] with p hp i t hpm hp0
    rw [hp i t]
    calc _ = ‖(UVd i t p - UVd i t 0) + ((∑' j, R j i t p) - ∑' j, R j i t 0) +
          (W i t p - (Cw i t +
            v i * v t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
            conj (v i) * conj (v t) * (heightComplexForm AD p / conj (heightComplexForm AD p))))‖ := by
          congr 1; ring
      _ ≤ ‖UVd i t p - UVd i t 0‖ + ‖(∑' j, R j i t p) - ∑' j, R j i t 0‖ +
          ‖W i t p - (Cw i t +
            v i * v t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
            conj (v i) * conj (v t) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ :=
          norm_add₃_le
      _ ≤ _ := add_le_add (add_le_add (hUV i t p hpm) (hvar i t p hpm)) (hW i t p hpm hp0)
  have hsmall : ∀ p ∈ ball (0 : Plane) r', ∀ i t : Fin 3, p ≠ 0 →
      D * ‖p‖ + B * c * (‖p‖ / d) ^ (b / 2) + K * ‖p‖ ^ ε ≤ K' * ‖p‖ ^ e := by
    intro p hp i t hp0
    have hpn : ‖p‖ < r' := by simpa using hp
    have hpn1 : ‖p‖ ≤ 1 := (hpn.trans_le hr'1).le
    have hpn0 : 0 < ‖p‖ := norm_pos_iff.2 hp0
    have h1 : ‖p‖ ≤ ‖p‖ ^ e := by
      calc ‖p‖ = ‖p‖ ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ‖p‖ ^ e := Real.rpow_le_rpow_of_exponent_ge hpn0 hpn1 (by linarith)
    have h2 : ‖p‖ ^ (b / 2) ≤ ‖p‖ ^ e := Real.rpow_le_rpow_of_exponent_ge hpn0 hpn1 heb
    have h3 : ‖p‖ ^ ε ≤ ‖p‖ ^ e := Real.rpow_le_rpow_of_exponent_ge hpn0 hpn1 heε
    have h4 : (‖p‖ / d) ^ (b / 2) = ‖p‖ ^ (b / 2) / d ^ (b / 2) :=
      Real.div_rpow hpn0.le hd.le _
    have hdp : 0 < d ^ (b / 2) := by positivity
    calc D * ‖p‖ + B * c * (‖p‖ / d) ^ (b / 2) + K * ‖p‖ ^ ε
        ≤ D * ‖p‖ ^ e + B * c * (‖p‖ ^ e / d ^ (b / 2)) + K * ‖p‖ ^ e := by
          rw [h4]
          gcongr
      _ = K' * ‖p‖ ^ e := by
          rw [hK']
          ring
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr'r) hmain,
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr'r) hne,
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hr'r) hmem,
    ae_restrict_mem (μ := (volume : Measure Plane)) measurableSet_ball] with p h1 h2 h3 h4 i t
  have hpr' : p ∈ ball (0 : Plane) r' := h4
  have := h1 i t h3 h2
  have h5 : ‖F i t (momentumTorusPoint p) - (((Matrix.of fun i t =>
      UVd i t 0 + ∑' j, R j i t 0 + Cw i t) i t) +
        v i * v t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (v i) * conj (v t) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
      D * ‖p‖ + B * c * (‖p‖ / d) ^ (b / 2) + K * ‖p‖ ^ ε := this
  exact h5.trans (hsmall p hpr' i t h2)

/-- A function locally integrable on an open set times a smooth test function compactly supported
in the set is integrable. -/
theorem integrable_smul_of_locIntOn {U : Set Plane} {f : Plane → ℂ} (hf : LocallyIntegrableOn f U)
    {ψ : Plane → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ U) :
    Integrable (fun p => ψ p • f p) := by
  have hK : IntegrableOn f (tsupport ψ) := hf.integrableOn_compact_subset hs hc
  have h2 : IntegrableOn (fun p => ψ p • f p) (tsupport ψ) :=
    hK.continuousOn_smul hψ.continuous.continuousOn hc
  rw [integrableOn_iff_integrable_of_support_subset] at h2
  · exact h2
  · intro p hp
    exact subset_tsupport _ (by
      simpa using left_ne_zero_of_smul hp)

/-- Tested-to-pointwise identification: two functions locally integrable on an open set whose
integrals against every smooth test function compactly supported in the set agree are equal
almost everywhere on the set. -/
theorem ae_eq_of_tested_eq {U : Set Plane} (hU : IsOpen U) {f g : Plane → ℂ}
    (hf : LocallyIntegrableOn f U) (hg : LocallyIntegrableOn g U)
    (h : ∀ ψ : Plane → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ p, ψ p • f p = ∫ p, ψ p • g p) :
    ∀ᵐ p ∂(volume : Measure Plane), p ∈ U → f p = g p := by
  have h2 := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hf.sub hg) (fun ψ hψ hc hs => ?_)
  · filter_upwards [h2] with p hp hpU
    exact sub_eq_zero.1 (hp hpU)
  · simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub (integrable_smul_of_locIntOn hf hψ hc hs)
      (integrable_smul_of_locIntOn hg hψ hc hs), h ψ hψ hc hs, sub_self]

end

end TiltedIsing.Impl.Height

end
