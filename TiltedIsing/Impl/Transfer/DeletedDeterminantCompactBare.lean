-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
public import TiltedIsing.Impl.RG.UniformSimpleZeroBounds
import TiltedIsing.Impl.RG.FirstStepFamilyKasteleyn
import Mathlib.Tactic

/-! # The bare comparison on a compact liquid-weight set -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers

private theorem bareSymbol_eq_of_fourierProjection_eq (w : LiquidHoneycombWeights)
    {x y : ℝ × ℝ} (h : rgFourierProjection x = rgFourierProjection y) :
    kasteleynSymbol w x = kasteleynSymbol w y := by
  have h₁ : (x.1 : AddCircle (2 * Real.pi)) = y.1 := congrArg Prod.fst h
  have h₂ : (x.2 : AddCircle (2 * Real.pi)) = y.2 := congrArg Prod.snd h
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  rw [zsmul_eq_mul] at hm hn
  have hxy : x = y + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    apply Prod.ext
    · change x.1 = y.1 + 2 * Real.pi * (m : ℝ)
      linarith
    · change x.2 = y.2 + 2 * Real.pi * (n : ℝ)
      linarith
  rw [hxy, kasteleynBareDispersion_periodic]

private theorem fourierProjection_dist_le_momentumNorm (x y : ℝ × ℝ) :
    dist (rgFourierProjection x) (rgFourierProjection y) ≤ momentumNorm (x - y) := by
  have h : rgFourierProjection (x - y) = rgFourierProjection x - rgFourierProjection y := by
    apply Prod.ext <;> simp [rgFourierProjection]
  rw [dist_eq_norm, ← h]
  refine le_trans ?_ (momentumProductNorm_le (x-y))
  change max ‖((x-y).1 : AddCircle (2 * Real.pi))‖ ‖((x-y).2 : AddCircle (2 * Real.pi))‖ ≤ _
  exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm

private theorem fourierTorus_dist_le_pi (q p : FourierTorus) : dist q p ≤ Real.pi := by
  rw [dist_eq_norm, Prod.norm_def]
  have h (v : AddCircle (2 * Real.pi)) : ‖v‖ ≤ Real.pi := by
    simpa only [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      using (AddCircle.norm_le_half_period (2 * Real.pi) (x := v) Real.two_pi_pos.ne')
  exact max_le (h _) (h _)

/-- The bare Kasteleyn symbol dominates the distance to the nearer zero in
the quotient metric throughout a compact liquid set (§5.1 [`sec:fat-determinant`]).
The estimate uses a shortest lift into the closed momentum square
and the fact that quotient distance is bounded by distance between lifts. -/
theorem rgBareFourierDispersion_globalLower_uniform
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ w ∈ K, ∀ k : ℝ × ℝ,
      let v := w.toLiquidHoneycombWeights
      let q := rgFourierProjection k
      c * min (dist q (rgFourierProjection (liquidRootPlus v)))
        (dist q (rgFourierProjection (liquidRootMinus v))) ≤ ‖kasteleynSymbol v k‖ := by
  obtain ⟨_, _, r, a, b, _, _, _, ha, hb, _, _, hlocal, haway⟩ :=
    fatPattern_uniformSimpleZeroBounds K hK
  let c := min a (b / Real.pi)
  refine ⟨c, lt_min ha (div_pos hb Real.pi_pos), ?_⟩
  intro w hw k v q
  let p (s : Bool) := normalizedLiquidRoot w s
  let d (s : Bool) := dist q (rgFourierProjection (p s))
  change c * min (d true) (d false) ≤ ‖kasteleynSymbol v k‖
  obtain ⟨u, hu, hn⟩ := exists_rgFourierProjection_norm_eq_dist q 0
  rw [sub_zero] at hu
  have hπ : ‖u‖ ≤ Real.pi := hn.trans_le (fourierTorus_dist_le_pi q 0)
  have hsq : u ∈ momentumSquare := by
    have h₁ := (norm_fst_le u).trans hπ
    have h₂ := (norm_snd_le u).trans hπ
    simpa only [momentumSquare, Set.mem_prod, Set.mem_Icc, Real.norm_eq_abs, abs_le] using And.intro h₁ h₂
  let g (s : Bool) := momentumNorm (u - p s)
  have hcmp (s : Bool) : d s ≤ g s := by
    simpa only [d, g, hu] using fourierProjection_dist_le_momentumNorm u (p s)
  have hle : min (d true) (d false) ≤ min (g true) (g false) :=
    min_le_min (hcmp true) (hcmp false)
  rw [← bareSymbol_eq_of_fourierProjection_eq v hu]
  by_cases hfar : r ≤ min (g true) (g false)
  · have hb' : b ≤ ‖kasteleynSymbol v u‖ := haway w hw u hsq hfar
    calc
      _ ≤ (b / Real.pi) * min (d true) (d false) :=
        mul_le_mul_of_nonneg_right (min_le_right a _) (le_min dist_nonneg dist_nonneg)
      _ ≤ b / Real.pi * Real.pi :=
        mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans (fourierTorus_dist_le_pi _ _))
          (div_nonneg hb.le Real.pi_pos.le)
      _ = b := div_mul_cancel₀ _ Real.pi_ne_zero
      _ ≤ _ := hb'
  · have hlocal' (s : Bool) (hs : g s < r) : a * g s ≤ ‖kasteleynSymbol v u‖ := by
      have h := hlocal w hw s (u - p s) hs
      change a * g s ≤ ‖kasteleynSymbol v (p s + (u - p s))‖ at h
      simpa only [add_comm (p s), sub_add_cancel] using h
    refine (mul_le_mul (min_le_left a _) hle (le_min dist_nonneg dist_nonneg) ha.le).trans ?_
    rcases le_total (g true) (g false) with h | h
    · rw [min_eq_left h] at hfar ⊢
      exact hlocal' true (lt_of_not_ge hfar)
    · rw [min_eq_right h] at hfar ⊢
      exact hlocal' false (lt_of_not_ge hfar)

/-- Outside common dressed zero neighborhoods, a small change in the bare
symbol and its two centers preserves a linear lower bound. Inside those
neighborhoods the local comparison applies. The weights and dressed setups
can be selected independently at each index (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedFourierDispersion_globalLower_of_barePerturbation
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∃ ε > 0, ∃ c > 0, ∀ w ∈ K, ∀ P : PhysicalDispersionSetup,
      let v := w.toLiquidHoneycombWeights
      let pPlus := rgFourierProjection (physicalDispersionPlusCenter P)
      let pMinus := rgFourierProjection (physicalDispersionMinusCenter P)
      let bPlus := rgFourierProjection (liquidRootPlus v)
      let bMinus := rgFourierProjection (liquidRootMinus v)
      dist pPlus bPlus ≤ r / 2 → dist pMinus bMinus ≤ r / 2 →
      (∀ k, ‖physicalDressedDispersion P k - kasteleynSymbol v k‖ ≤ ε) →
      (∀ q, min (dist q pPlus) (dist q pMinus) < r →
        a * min (dist q pPlus) (dist q pMinus) ≤ ‖rgDressedFourierDispersion P q‖) →
      ∀ q, c * min (dist q pPlus) (dist q pMinus) ≤ ‖rgDressedFourierDispersion P q‖ := by
  obtain ⟨b, hb, hbare⟩ := rgBareFourierDispersion_globalLower_uniform K hK
  let ε := b * r / 4
  have hε : 0 < ε := by dsimp [ε]; positivity
  let c := min a (ε / Real.pi)
  refine ⟨ε, hε, c, lt_min ha (div_pos hε Real.pi_pos), ?_⟩
  intro w hw P v pPlus pMinus bPlus bMinus hPlus hMinus hdiff hloc q
  let d := min (dist q pPlus) (dist q pMinus)
  have hd₀ : 0 ≤ d := le_min dist_nonneg dist_nonneg
  by_cases hd : d < r
  · exact (mul_le_mul_of_nonneg_right (min_le_left a _) hd₀).trans (hloc q hd)
  obtain ⟨k, rfl⟩ := rgFourierProjection_surjective q
  have hbarePlus : r / 2 ≤ dist (rgFourierProjection k) bPlus := by
    have h := dist_triangle (rgFourierProjection k) bPlus pPlus
    rw [dist_comm bPlus pPlus] at h
    have h' := (le_of_not_gt hd).trans (min_le_left (dist (rgFourierProjection k) pPlus) _)
    linarith only [h, h', hPlus]
  have hbareMinus : r / 2 ≤ dist (rgFourierProjection k) bMinus := by
    have h := dist_triangle (rgFourierProjection k) bMinus pMinus
    rw [dist_comm bMinus pMinus] at h
    have h' := (le_of_not_gt hd).trans (min_le_right _ (dist (rgFourierProjection k) pMinus))
    linarith only [h, h', hMinus]
  have hbnd : b * (r / 2) ≤ ‖kasteleynSymbol v k‖ :=
    (mul_le_mul_of_nonneg_left (le_min hbarePlus hbareMinus) hb.le).trans (hbare w hw k)
  have htri := norm_sub_norm_le (kasteleynSymbol v k) (physicalDressedDispersion P k)
  rw [norm_sub_rev] at htri
  have hp : ε ≤ ‖physicalDressedDispersion P k‖ := by
    dsimp only [ε] at *
    linarith only [hbnd, htri, hdiff k]
  rw [rgDressedFourierDispersion_projection]
  calc
    c * d ≤ (ε / Real.pi) * d := mul_le_mul_of_nonneg_right (min_le_right a _) hd₀
    _ ≤ (ε / Real.pi) * Real.pi :=
      mul_le_mul_of_nonneg_left
        ((min_le_left _ _).trans (fourierTorus_dist_le_pi _ _)) (div_nonneg hε.le Real.pi_pos.le)
    _ = ε := div_mul_cancel₀ _ Real.pi_ne_zero
    _ ≤ _ := hp

end TiltedIsing.Impl.Transfer
