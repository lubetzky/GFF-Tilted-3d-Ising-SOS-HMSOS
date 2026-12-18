-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightLowMomentumAssembly
import Mathlib.Tactic

/-!
# Hermitian reduction of the two-term angular expansion

The Ward multiplier of the plane run gives, at the coupled density coefficients `c_{r,ω}`, an angular
part `a_i a_t conj L/L + b_i b_t L/conj L` with TWO rank-one coefficient vectors `a`, `b` (the
coefficients of the two chiralities; `c_{r,-}` is not the exact conjugate of `c_{r,+}`, only
`c_close`-close to it). `lem:low-momentum-density-comparison` (the proof of Lemma 5.52 [`lem:low-momentum-density-comparison`]): "Conjugation
exchanges the chiralities and gives the second angular term ... Hermitian symmetry of the spectral
density and `S^{edge}(-p) = conj S^{edge}(p)` make `C` real symmetric". We prove that the Hermitian
symmetry of the edge spectral density forces `b_i b_t = conj(a_i a_t)` and the constant to be real
(`edgeSpectralExpansion_of_twoTerm`), through the independence of `1, u, conj u` on the unit circle
(`angular_coeff_eq_zero`), and then the two-term version of
`edgeSpectralExpansion_of_pointwiseDecomposition`.
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate ContDiff

namespace TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
noncomputable section

local notation "Plane" => HeightTestPlane

theorem heightComplexForm_surjective (AD : Plane ≃ₗ[ℝ] Plane) (l : ℂ) :
    ∃ p : Plane, heightComplexForm AD p = l := by
  refine ⟨AD.symm (WithLp.toLp 2 ![l.re, l.im]), ?_⟩
  apply Complex.ext <;> simp [heightComplexForm]

theorem conj_div_smul (l : ℂ) {t : ℝ} (ht : t ≠ 0) :
    conj ((t : ℂ) * l) / ((t : ℂ) * l) = conj l / l ∧
      ((t : ℂ) * l) / conj ((t : ℂ) * l) = l / conj l := by
  have h : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  rw [map_mul, Complex.conj_ofReal]
  exact ⟨mul_div_mul_left _ _ h, mul_div_mul_left _ _ h⟩

/-- **Independence of `1, u, conj u`.** If a combination `Z + X u(p) + Y conj u(p)` of the angular
function `u = conj L/L` is almost everywhere `O(|p|^ε)` on a ball around zero, then `Z = X = Y = 0`:
the function is homogeneous of degree zero and continuous off the origin, so it vanishes
identically, and `u` takes the values `1, -1, i`. -/
theorem angular_coeff_eq_zero (AD : Plane ≃ₗ[ℝ] Plane) {Z X Y : ℂ} {M ε r : ℝ} (hM : 0 ≤ M)
    (hε : 0 < ε) (hr : 0 < r)
    (h : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)),
      ‖Z + X * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        Y * (heightComplexForm AD p / conj (heightComplexForm AD p))‖ ≤ M * ‖p‖ ^ ε) :
    Z = 0 ∧ X = 0 ∧ Y = 0 := by
  set G : Plane → ℂ := fun p => Z + X * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
    Y * (heightComplexForm AD p / conj (heightComplexForm AD p)) with hG
  have hGcont : ∀ q : Plane, q ≠ 0 → ContinuousAt G q := by
    intro q hq
    have hL := continuous_heightComplexForm AD
    have hLq : heightComplexForm AD q ≠ 0 := heightComplexForm_ne_zero AD hq
    have hcq : conj (heightComplexForm AD q) ≠ 0 := by simpa using hLq
    have h1 : ContinuousAt (fun p => conj (heightComplexForm AD p) / heightComplexForm AD p) q :=
      (Complex.continuous_conj.comp hL).continuousAt.div hL.continuousAt hLq
    have h2 : ContinuousAt (fun p => heightComplexForm AD p / conj (heightComplexForm AD p)) q :=
      hL.continuousAt.div (Complex.continuous_conj.comp hL).continuousAt hcq
    exact (continuousAt_const.add (h1.const_mul X)).add (h2.const_mul Y)
  have hGhom : ∀ (t : ℝ) (p : Plane), t ≠ 0 → G (t • p) = G p := by
    intro t p ht
    have e := conj_div_smul (heightComplexForm AD p) ht
    simp only [hG, heightComplexForm_smul, e.1, e.2]
  have key : ∀ p₀ : Plane, p₀ ≠ 0 → G p₀ = 0 := by
    intro p₀ hp₀
    by_contra hne
    set c : ℝ := ‖G p₀‖ with hc
    have hc0 : 0 < c := norm_pos_iff.2 hne
    have hn0 : 0 < ‖p₀‖ := norm_pos_iff.2 hp₀
    set s : ℝ := min (r / 2) ((c / (2 * (M + 1))) ^ (1 / ε) / 2) with hs
    have hq : 0 < (c / (2 * (M + 1))) ^ (1 / ε) := by positivity
    have hs0 : 0 < s := lt_min (by linarith) (by positivity)
    set t : ℝ := s / ‖p₀‖ with ht
    have ht0 : t ≠ 0 := by positivity
    set q₀ : Plane := t • p₀ with hq₀
    have hq₀n : ‖q₀‖ = s := by
      rw [hq₀, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ht]
      field_simp
    have hq₀0 : q₀ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hq₀n; linarith
    have hGq₀ : ‖G q₀‖ = c := by rw [hq₀, hGhom t p₀ ht0]
    -- continuity at q₀: a ball on which ‖G‖ > c/2
    obtain ⟨ρ, hρ, hball⟩ := Metric.continuousAt_iff.1 (hGcont q₀ hq₀0) (c / 2) (by positivity)
    set ρ' : ℝ := min ρ s with hρ'
    have hρ'0 : 0 < ρ' := lt_min hρ hs0
    have hlarge : ∀ q ∈ ball q₀ ρ', c / 2 < ‖G q‖ := by
      intro q hq
      have hd : dist q q₀ < ρ := lt_of_lt_of_le (mem_ball.1 hq) (min_le_left _ _)
      have := hball hd
      rw [dist_eq_norm] at this
      have h3 : ‖G q₀‖ - ‖G q‖ ≤ ‖G q₀ - G q‖ := by
        have := abs_norm_sub_norm_le (G q₀) (G q)
        linarith [le_abs_self (‖G q₀‖ - ‖G q‖)]
      rw [norm_sub_rev] at h3
      linarith
    have hsub : ball q₀ ρ' ⊆ ball (0 : Plane) r := by
      intro q hq
      have hqd : ‖q - q₀‖ < ρ' := by rw [← dist_eq_norm]; exact mem_ball.1 hq
      have h1 : ‖q - q₀‖ < s := lt_of_lt_of_le hqd (min_le_right _ _)
      rw [mem_ball, dist_zero_right]
      calc ‖q‖ = ‖(q - q₀) + q₀‖ := by congr 1; abel
        _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
        _ < s + s := by linarith
        _ ≤ r := by have := min_le_left (r / 2) ((c / (2 * (M + 1))) ^ (1 / ε) / 2); linarith
    have h2 : ∀ᵐ p ∂(volume.restrict (ball q₀ ρ')), ‖G p‖ ≤ M * ‖p‖ ^ ε :=
      ae_restrict_of_ae_restrict_of_subset hsub h
    have hpos : 0 < (volume.restrict (ball q₀ ρ')) univ := by
      rw [Measure.restrict_apply_univ]
      exact Metric.measure_ball_pos _ _ hρ'0
    have hne' : (volume.restrict (ball q₀ ρ')) ≠ 0 := fun h0 => by
      rw [h0] at hpos; simp at hpos
    have : (ae (volume.restrict (ball q₀ ρ'))).NeBot := ae_neBot.2 hne'
    obtain ⟨q, hq1, hq2⟩ := (h2.and (ae_restrict_mem measurableSet_ball)).exists
    have hqn : ‖q‖ ≤ 2 * s := by
      calc ‖q‖ = ‖(q - q₀) + q₀‖ := by congr 1; abel
        _ ≤ ‖q - q₀‖ + ‖q₀‖ := norm_add_le _ _
        _ ≤ s + s := by
          have hqd : ‖q - q₀‖ < ρ' := by rw [← dist_eq_norm]; exact mem_ball.1 hq2
          have h1 : ‖q - q₀‖ < s := lt_of_lt_of_le hqd (min_le_right _ _)
          linarith
        _ = 2 * s := by ring
    have hpow : ‖q‖ ^ ε ≤ c / (2 * (M + 1)) := by
      have h3 : ‖q‖ ^ ε ≤ (2 * s) ^ ε := Real.rpow_le_rpow (norm_nonneg _) hqn hε.le
      have h4 : 2 * s ≤ (c / (2 * (M + 1))) ^ (1 / ε) := by
        have := min_le_right (r / 2) ((c / (2 * (M + 1))) ^ (1 / ε) / 2); linarith
      have h5 : (2 * s) ^ ε ≤ ((c / (2 * (M + 1))) ^ (1 / ε)) ^ ε :=
        Real.rpow_le_rpow (by positivity) h4 hε.le
      have h6 : ((c / (2 * (M + 1))) ^ (1 / ε)) ^ ε = c / (2 * (M + 1)) := by
        rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
      linarith
    have hM1 : 0 < M + 1 := by linarith
    have h7 : M * ‖q‖ ^ ε ≤ M * (c / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hpow hM
    have h8 : M * (c / (2 * (M + 1))) < c / 2 := by
      rw [mul_div_assoc'] ; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have := hlarge q hq2
    linarith
  -- evaluate at `L = 1`, `L = i`, `L = 1 - i`
  have hval : ∀ l : ℂ, l ≠ 0 → ∃ p : Plane, p ≠ 0 ∧ heightComplexForm AD p = l := by
    intro l hl
    obtain ⟨p, hp⟩ := heightComplexForm_surjective AD l
    refine ⟨p, fun h0 => hl ?_, hp⟩
    rw [← hp, h0]
    apply Complex.ext <;> simp [heightComplexForm]
  obtain ⟨p1, hp1, hL1⟩ := hval 1 one_ne_zero
  obtain ⟨p2, hp2, hL2⟩ := hval Complex.I Complex.I_ne_zero
  have hne3 : (1 - Complex.I : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  obtain ⟨p3, hp3, hL3⟩ := hval (1 - Complex.I) hne3
  have hne4 : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.im h0; simp at this
  have hI : (-Complex.I) / Complex.I = -1 := by rw [neg_div, div_self Complex.I_ne_zero]
  have hI' : Complex.I / (-Complex.I) = -1 := by rw [div_neg, div_self Complex.I_ne_zero]
  have hc3 : conj (1 - Complex.I) = 1 + Complex.I := by
    rw [map_sub, map_one, Complex.conj_I, sub_neg_eq_add]
  have h13 : (1 + Complex.I) / (1 - Complex.I) = Complex.I := by
    rw [div_eq_iff hne3]; linear_combination Complex.I_sq
  have h13' : (1 - Complex.I) / (1 + Complex.I) = -Complex.I := by
    rw [div_eq_iff hne4]; linear_combination Complex.I_sq
  have e1 := key p1 hp1
  have e2 := key p2 hp2
  have e3 := key p3 hp3
  simp only [hG] at e1 e2 e3
  rw [hL1, map_one, div_one] at e1
  rw [hL2, Complex.conj_I, hI, hI'] at e2
  rw [hL3, hc3, h13, h13'] at e3
  have hx : X + Y = 0 := by linear_combination (e1 - e2) / 2
  have hz : Z = 0 := by linear_combination (e1 + e2) / 2
  have hy : Complex.I * (X - Y) = 0 := by linear_combination e3 - (e1 + e2) / 2
  have hxy : X - Y = 0 := by
    rcases mul_eq_zero.1 hy with h0 | h0
    · exact absurd h0 Complex.I_ne_zero
    · exact h0
  exact ⟨hz, by linear_combination (hx + hxy) / 2, by linear_combination (hx - hxy) / 2⟩

/-- **Two-term expansion, Hermitian reduction.** If the edge spectral density has, almost everywhere
near zero, an expansion `Ct + a aᵀ conj L/L + b bᵀ L/conj L + O(|p|^ε)` with a complex constant
matrix `Ct` and arbitrary vectors `a`, `b`, then Hermitian symmetry forces `b_i b_j = conj(a_i a_j)`
and `Ct` real, and the expansion is `EdgeSpectralExpansion`. -/
theorem edgeSpectralExpansion_of_twoTerm {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (AD : Plane ≃ₗ[ℝ] Plane) (Ct : Matrix (Fin 3) (Fin 3) ℂ) (a b' : Fin 3 → ℂ) {ε r K : ℝ}
    (ha : ∀ i, a i ≠ 0) (hε : 0 < ε) (hr : 0 < r) (hrπ : r ≤ Real.pi) (hK : 0 ≤ K)
    (hexp : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      ‖F i j (momentumTorusPoint p) - (Ct i j +
        a i * a j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        b' i * b' j * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
          K * ‖p‖ ^ ε) :
    EdgeSpectralExpansion (fun p r s => F r s (momentumTorusPoint p)) AD := by
  have hrefl : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      F i j (momentumTorusPoint p) = conj (F i j (momentumTorusPoint (-p))) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have h := ae_square_of_ae_torus (hF.reflect_ae i j)
    refine ae_restrict_of_ae_restrict_of_subset (ball_subset_heightSpectralSquare hrπ) ?_
    filter_upwards [h] with p hp
    rwa [momentumTorusPoint_neg]
  have hmain : ∀ i j : Fin 3, ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)),
      ‖(Ct i j - conj (Ct i j)) +
        (a i * a j - conj (b' i * b' j)) * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        (b' i * b' j - conj (a i * a j)) * (heightComplexForm AD p / conj (heightComplexForm AD p))‖ ≤
        (2 * K) * ‖p‖ ^ ε := by
    intro i j
    filter_upwards [hexp, ae_restrict_ball_neg hexp, hrefl] with p h1 h2 h3
    have e1 := h1 i j
    have e2 := h2 i j
    have hneg1 : conj (heightComplexForm AD (-p)) / heightComplexForm AD (-p) =
        conj (heightComplexForm AD p) / heightComplexForm AD p := by
      rw [heightComplexForm_neg, map_neg, neg_div_neg_eq]
    have hneg2 : heightComplexForm AD (-p) / conj (heightComplexForm AD (-p)) =
        heightComplexForm AD p / conj (heightComplexForm AD p) := by
      rw [heightComplexForm_neg, map_neg, neg_div_neg_eq]
    rw [hneg1, hneg2, norm_neg] at e2
    have hX : F i j (momentumTorusPoint (-p)) = conj (F i j (momentumTorusPoint p)) := by
      rw [h3 i j, Complex.conj_conj]
    rw [hX] at e2
    have e2c : ‖F i j (momentumTorusPoint p) - (conj (Ct i j) +
        conj (a i * a j) * (heightComplexForm AD p / conj (heightComplexForm AD p)) +
        conj (b' i * b' j) * (conj (heightComplexForm AD p) / heightComplexForm AD p))‖ ≤
          K * ‖p‖ ^ ε := by
      rw [← Complex.norm_conj] at e2
      simpa [map_sub, map_add, map_mul, map_div₀, Complex.conj_conj] using e2
    calc _ = ‖(F i j (momentumTorusPoint p) - (conj (Ct i j) +
            conj (a i * a j) * (heightComplexForm AD p / conj (heightComplexForm AD p)) +
            conj (b' i * b' j) * (conj (heightComplexForm AD p) / heightComplexForm AD p))) -
          (F i j (momentumTorusPoint p) - (Ct i j +
            a i * a j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
            b' i * b' j * (heightComplexForm AD p / conj (heightComplexForm AD p))))‖ := by
          congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ ≤ _ := by linarith
  have hcoef : ∀ i j : Fin 3, Ct i j = conj (Ct i j) ∧ a i * a j = conj (b' i * b' j) ∧
      b' i * b' j = conj (a i * a j) := by
    intro i j
    obtain ⟨hz, hx, hy⟩ := angular_coeff_eq_zero AD (M := 2 * K) (by positivity) hε hr (hmain i j)
    exact ⟨sub_eq_zero.1 hz, sub_eq_zero.1 hx, sub_eq_zero.1 hy⟩
  refine edgeSpectralExpansion_of_complexConstant hF AD Ct a ha hε hr hrπ hK ?_
  filter_upwards [hexp] with p hp i j
  have := hp i j
  rwa [(hcoef i j).2.2, map_mul] at this

/-- The pointwise assembly of `lem:low-momentum-density-comparison` with a TWO-term Ward angular
part: `edgeSpectralExpansion_of_pointwiseDecomposition` with `W = Cw + a aᵀ conj L/L + b bᵀ L/conj L +
O(|p|^ε)`, the Hermitian reduction `edgeSpectralExpansion_of_twoTerm` replacing the constant-only
reduction. -/
theorem edgeSpectralExpansion_of_pointwiseDecomposition_twoTerm {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (AD : Plane ≃ₗ[ℝ] Plane)
    (UVd : Fin 3 → Fin 3 → Plane → ℂ) (R : ℕ → Fin 3 → Fin 3 → Plane → ℂ)
    (W : Fin 3 → Fin 3 → Plane → ℂ) (Cw : Matrix (Fin 3) (Fin 3) ℂ) (a b' : Fin 3 → ℂ)
    {r d B D K ε b : ℝ} (hv : ∀ i, a i ≠ 0) (hr : 0 < r) (hrπ : r ≤ Real.pi) (hd : 0 < d)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hK : 0 ≤ K) (hε : 0 < ε) (hb : 0 < b) (hb1 : b ≤ 1)
    (hdec : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i t : Fin 3,
      F i t (momentumTorusPoint p) = UVd i t p + (∑' j, R j i t p) + W i t p)
    (hUV : ∀ i t : Fin 3, ∀ p ∈ ball (0 : Plane) r, ‖UVd i t p - UVd i t 0‖ ≤ D * ‖p‖)
    (hR0 : ∀ i t : Fin 3, ∀ j, ‖R j i t 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j)
    (hR1 : ∀ i t : Fin 3, ∀ j, ∀ p ∈ ball (0 : Plane) r,
      ‖R j i t p - R j i t 0‖ ≤ B * ((2 : ℝ) ^ (-b)) ^ j * min 1 (‖p‖ / (d / 2 ^ j)))
    (hW : ∀ i t : Fin 3, ∀ p ∈ ball (0 : Plane) r, p ≠ 0 →
      ‖W i t p - (Cw i t +
        a i * a t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        b' i * b' t * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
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
  refine edgeSpectralExpansion_of_twoTerm hF AD
    (Matrix.of fun i t => UVd i t 0 + ∑' j, R j i t 0 + Cw i t) a b' hv he0 hr'0 hr'π hK'0 ?_
  have hmain : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i t : Fin 3,
      p ∈ ball (0 : Plane) r → p ≠ 0 → ‖F i t (momentumTorusPoint p) -
        ((UVd i t 0 + ∑' j, R j i t 0 + Cw i t) +
          a i * a t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
          b' i * b' t * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
        D * ‖p‖ + B * c * (‖p‖ / d) ^ (b / 2) + K * ‖p‖ ^ ε := by
    filter_upwards [hdec] with p hp i t hpm hp0
    rw [hp i t]
    calc _ = ‖(UVd i t p - UVd i t 0) + ((∑' j, R j i t p) - ∑' j, R j i t 0) +
          (W i t p - (Cw i t +
            a i * a t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
            b' i * b' t * (heightComplexForm AD p / conj (heightComplexForm AD p))))‖ := by
          congr 1; ring
      _ ≤ ‖UVd i t p - UVd i t 0‖ + ‖(∑' j, R j i t p) - ∑' j, R j i t 0‖ +
          ‖W i t p - (Cw i t +
            a i * a t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
            b' i * b' t * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ :=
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
        a i * a t * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        b' i * b' t * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
      D * ‖p‖ + B * c * (‖p‖ / d) ^ (b / 2) + K * ‖p‖ ^ ε := this
  exact h5.trans (hsmall p hpr' i t h2)

end

end TiltedIsing.Impl.Height

end
