-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeMomentum
public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedUpper
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Quadratic coefficients at the retained modes -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Filter
open scoped Topology

private theorem scaledRemainder_bound
    {N d B C E η : ℝ} (hN : 0 < N) (hd : 0 ≤ d)
    (hC : 0 ≤ C) (hnear : d ≤ B / N)
    {R z : ℂ} (hR : ‖R‖ ≤ C * d ^ 2) (hz : ‖z⁻¹ - 1‖ ≤ E * N ^ η) :
    N * ‖R * (z⁻¹ - 1)‖ ≤ (C * B ^ 2 * E) * N ^ (-(1 - η)) := by
  have hpow : N * (B / N) ^ 2 * N ^ η = B ^ 2 * N ^ (-(1 - η)) := by
    calc
      _ = B ^ 2 * (N⁻¹ * N ^ η) := by field_simp
      _ = _ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hN]
        congr 2
        ring
  rw [norm_mul]
  calc
    _ ≤ N * ((C * (B / N) ^ 2) * (E * N ^ η)) := by
      refine mul_le_mul_of_nonneg_left
        (mul_le_mul (hR.trans ?_) hz (norm_nonneg _) (by positivity)) hN.le
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd hnear 2) hC
    _ = (C * E) * (N * (B / N) ^ 2 * N ^ η) := by ring
    _ = _ := by rw [hpow]; ring

/-- The order-two Taylor bound on the plus branch also holds on the minus branch
with the same radius and constant, by reflection and complex conjugation. -/
theorem witnessDressedMinusTaylor_bound
    (F : DressedDispersionSourceFamilySmall)
    (C r : ℝ)
    (hTaylor : ∀ y : DressedSourceParameter F.s₀.1 F.bStar, ∀ q : ℝ × ℝ,
      momentumNorm q < r →
      let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
      ‖physicalDressedDispersion P (physicalDispersionPlusCenter P + q) -
        physicalDispersionLinearPlusCLM P q‖ ≤ C * momentumNorm q ^ 2)
    (y : DressedSourceParameter F.s₀.1 F.bStar) (q : ℝ × ℝ)
    (hq : momentumNorm q < r) :
    let P := dressedDispersionSourceFamilySetup F.toSourceFamily y
    ‖physicalDressedDispersion P (physicalDispersionMinusCenter P + q) -
      physicalDispersionLinearMinus P q‖ ≤ C * momentumNorm q ^ 2 := by
  intro P
  have hnorm : momentumNorm (-q) = momentumNorm q := by
    simp [momentumNorm]
  have hcenters : physicalDispersionMinusCenter P = -physicalDispersionPlusCenter P := by
    simp [physicalDispersionPlusCenter, physicalDispersionMinusCenter, physicalDispersionPoint,
      physicalDispersionPlusPoint]
  have hpoint : -(physicalDispersionMinusCenter P + q) = physicalDispersionPlusCenter P + -q := by
    rw [hcenters]
    abel
  have hphysical :
      physicalDressedDispersion P (physicalDispersionPlusCenter P + -q) =
        star (physicalDressedDispersion P (physicalDispersionMinusCenter P + q)) := by
    simpa only [hpoint] using dressedDispersionSourceFamily_dressedConjugation F.toSourceFamily y
      (physicalDispersionMinusCenter P + q)
  have hlinear : physicalDispersionLinearMinus P q =
      star (physicalDispersionLinearPlus P (-q)) := by
    simp [physicalDispersionLinearMinus, physicalDispersionLinearPlus]
    ring
  have h := hTaylor y (-q) (hnorm ▸ hq)
  change ‖physicalDressedDispersion P (physicalDispersionPlusCenter P + -q) -
    physicalDispersionLinearPlusCLM P (-q)‖ ≤ C * momentumNorm (-q) ^ 2 at h
  rw [hnorm, physicalDispersionLinearPlusCLM_apply, hphysical] at h
  rw [hlinear, ← norm_star (physicalDressedDispersion P (physicalDispersionMinusCenter P + q) -
    star (physicalDispersionLinearPlus P (-q))), star_sub, star_star]
  exact h

/-- Uniform simple-zero and curvature bounds give the last-mode quadratic
estimate over an indexed family of symbols, with the scale threshold chosen
before the member and twist (eq. (5.44) [`eq:last-mode-bounds`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem witnessLastMode_dressedQuadraticBounds_of_waveFunction_and_comparison
    {I : Type*} (P : I → PhysicalDispersionSetup) (H E η r c M C : ℝ)
    (hH : 0 < H) (hη : η < 1) (hr : 0 < r) (hc : 0 < c)
    (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hlower : ∀ i k p, p = rgFourierProjection (physicalDispersionPlusCenter (P i)) ∨
        p = rgFourierProjection (physicalDispersionMinusCenter (P i)) →
      dist k p < r → c * dist k p ≤ ‖rgDressedFourierDispersion (P i) k‖)
    (hupper : ∀ i k, ‖rgDressedFourierDispersion (P i) k‖ ≤ M *
      min (dist k (rgFourierProjection (physicalDispersionPlusCenter (P i))))
        (dist k (rgFourierProjection (physicalDispersionMinusCenter (P i)))))
    (hTaylor : ∀ i (plus : Bool) (q : ℝ × ℝ), ‖q‖ < r →
      let p := if plus then physicalDispersionPlusCenter (P i) else physicalDispersionMinusCenter (P i)
      let L := if plus then physicalDispersionLinearPlus (P i) q else physicalDispersionLinearMinus (P i) q
      ‖physicalDressedDispersion (P i) (p + q) - L‖ ≤ C * ‖q‖ ^ 2) :
    ∃ g A : ℝ, 0 < g ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
      ∀ (i : I) (T : RGTorusShape),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        ∀ (θ : ℝ × ℝ) (k : FourierTorus) (plus : Bool),
          let P := P i
          let p := if plus then physicalDispersionPlusCenter P else physicalDispersionMinusCenter P
          IsNearestRgMomentum (rgKasteleynModeBasis T.basis) θ (rgFourierProjection p) k →
          ∀ (q : ℝ × ℝ), rgFourierProjection (p + q) = k →
            ‖q‖ = dist k (rgFourierProjection p) →
          ∀ Z : ℂ, ‖Z⁻¹ - 1‖ ≤ E * (T.scale : ℝ) ^ η →
            let L := if plus then physicalDispersionLinearPlus P q else physicalDispersionLinearMinus P q
            let R := physicalDressedDispersion P (p + q) - L
            let a := (T.scale : ℂ) * (L + R / Z)
            ‖a‖ ≤ A ∧
              (Real.pi / (2 * H * T.scale) ≤ dist k (rgFourierProjection p) → g ≤ ‖a‖) := by
  let B := (2 * Real.pi) * H
  let g := c * (Real.pi / (2 * H)) / 2
  have hg : 0 < g := by dsimp [g]; positivity
  have hlim : Tendsto (fun n : ℝ => (C * B ^ 2 * E) * n ^ (-(1 - η))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hη)).const_mul (C * B ^ 2 * E)
  have hsmall : ∀ᶠ n : ℕ in atTop, (C * B ^ 2 * E) * (n : ℝ) ^ (-(1 - η)) < g :=
    (hlim.comp tendsto_natCast_atTop_atTop).eventually_lt_const hg
  have hlarge : ∀ᶠ n : ℕ in atTop, B / r < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hsmall.and hlarge)
  refine ⟨g, M * B + g, hg, by positivity, N₀, ?_⟩
  intro i T hshape hNT θ k plus Q p hk q hproj hq Z hZ L R a
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hshape' : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hshape
  obtain ⟨m, hm, hnear⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
    hshape' θ (rgFourierProjection p)
  have hqnear : ‖q‖ ≤ B / N := by
    rw [hq]
    have hnear' : dist m (rgFourierProjection p) ≤ (2 * Real.pi) * (H / N) := hnear
    exact (hk.2 m hm).trans (by simpa only [B, mul_div_assoc] using hnear')
  obtain ⟨herrN, hlargeN⟩ := hN₀ T.scale hNT
  have hqr : dist k (rgFourierProjection p) < r := by
    rw [← hq]
    refine hqnear.trans_lt ((div_lt_iff₀ hN).mpr ?_)
    simpa only [mul_comm r N] using (div_lt_iff₀ hr).mp hlargeN
  have hR : ‖R‖ ≤ C * ‖q‖ ^ 2 := hTaylor i plus q (by rw [hq]; exact hqr)
  have hp : rgFourierProjection p = rgFourierProjection (physicalDispersionPlusCenter Q) ∨
      rgFourierProjection p = rgFourierProjection (physicalDispersionMinusCenter Q) := by
    cases plus <;> simp [p]
  have hlo := hlower i k (rgFourierProjection p) hp hqr
  have hhi : ‖rgDressedFourierDispersion Q k‖ ≤ M * ‖q‖ := by
    rw [hq]
    refine (hupper i k).trans (mul_le_mul_of_nonneg_left ?_ hM)
    rcases hp with hp | hp
    · rw [hp]; exact min_le_left _ _
    · rw [hp]; exact min_le_right _ _
  have hproj' : rgDressedFourierDispersion Q k = physicalDressedDispersion Q (p + q) := by
    rw [← hproj, rgDressedFourierDispersion_projection]
  let b := (T.scale : ℂ) * rgDressedFourierDispersion Q k
  have hb : ‖b‖ = N * ‖rgDressedFourierDispersion Q k‖ := by
    dsimp [b, N]
    rw [norm_mul, Complex.norm_natCast]
  have hab : ‖a - b‖ ≤ g := by
    have he : a - b = (T.scale : ℂ) * (R * (Z⁻¹ - 1)) := by
      dsimp only [a, b]
      rw [hproj']
      dsimp only [R]
      rw [div_eq_mul_inv]
      ring
    rw [he, norm_mul, Complex.norm_natCast]
    exact (scaledRemainder_bound hN (norm_nonneg _) hC
      hqnear hR hZ).trans (by simpa only [N] using herrN.le)
  constructor
  · have hb' : ‖b‖ ≤ M * B := by
      rw [hb]
      calc
        _ ≤ N * (M * (B / N)) := mul_le_mul_of_nonneg_left
          (hhi.trans (mul_le_mul_of_nonneg_left hqnear hM)) hN.le
        _ = _ := by field_simp
    have h := norm_add_le (a - b) b
    rw [sub_add_cancel] at h
    exact h.trans (by linarith)
  · intro hsep
    have hb' : 2 * g ≤ ‖b‖ := by
      rw [hb]
      calc
        _ = N * (c * (Real.pi / (2 * H * N))) := by
          dsimp [g]
          field_simp
        _ ≤ N * ‖rgDressedFourierDispersion Q k‖ :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hsep hc.le).trans hlo) hN.le
    have h := norm_sub_le a (a - b)
    rw [sub_sub_cancel] at h
    linarith

/-- The quadratic estimate for a single exact-zero source family
(eq. (5.44) [`eq:last-mode-bounds`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem witnessLastMode_dressedQuadraticBounds_of_waveFunction
    (F : DressedDispersionSourceExactZeroFamily) (H E η : ℝ)
    (hH : 0 < H) (hη : η < 1) :
    ∃ g A : ℝ, 0 < g ∧ 0 ≤ A ∧ ∃ N₀ : ℕ,
      ∀ (y : DressedSourceParameter F.s₀.1 F.bStar) (T : RGTorusShape),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        ∀ (θ : ℝ × ℝ) (k : FourierTorus) (plus : Bool),
          let P := F.physicalSetup y
          let p := if plus then physicalDispersionPlusCenter P else physicalDispersionMinusCenter P
          IsNearestRgMomentum (rgKasteleynModeBasis T.basis) θ (rgFourierProjection p) k →
          ∀ (q : ℝ × ℝ), rgFourierProjection (p + q) = k →
            ‖q‖ = dist k (rgFourierProjection p) →
          ∀ Z : ℂ, ‖Z⁻¹ - 1‖ ≤ E * (T.scale : ℝ) ^ η →
            let L := if plus then physicalDispersionLinearPlus P q else physicalDispersionLinearMinus P q
            let R := physicalDressedDispersion P (p + q) - L
            let a := (T.scale : ℂ) * (L + R / Z)
            ‖a‖ ≤ A ∧
              (Real.pi / (2 * H * T.scale) ≤ dist k (rgFourierProjection p) → g ≤ ‖a‖) := by
  obtain ⟨r, c, hr, hc, hlower⟩ := rgDressedFourierDispersion_localLower F
  obtain ⟨M, hM, hupper⟩ := rgDressedFourierDispersion_globalUpper F
  obtain ⟨C, rT, hC, hrT, hTaylor⟩ := F.toSmall.plus_uniformQuadraticRemainder
  have hsqrt : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  refine witnessLastMode_dressedQuadraticBounds_of_waveFunction_and_comparison F.physicalSetup
    H E η (min r (rT / Real.sqrt 2)) c M (2 * C) hH hη
    (lt_min hr (div_pos hrT hsqrt)) hc hM.le (by positivity) ?_ hupper ?_
  · intro y k p hp hkp
    exact hlower y k p hp (hkp.trans_le (min_le_left _ _))
  · intro y plus q hq
    have hmom : momentumNorm q < rT :=
      (momentumNorm_le_sqrt_two_mul_productNorm q).trans_lt
        (by simpa only [mul_comm (Real.sqrt 2)] using
          (lt_div_iff₀ hsqrt).mp (hq.trans_le (min_le_right _ _)))
    have hR : let P := F.physicalSetup y
        let p := if plus then physicalDispersionPlusCenter P else physicalDispersionMinusCenter P
        let L := if plus then physicalDispersionLinearPlus P q else physicalDispersionLinearMinus P q
        ‖physicalDressedDispersion P (p + q) - L‖ ≤ C * momentumNorm q ^ 2 := by
      cases plus
      · exact witnessDressedMinusTaylor_bound F.toSmall C rT hTaylor y q hmom
      · simpa only [ite_true, DressedDispersionSourceExactZeroFamily.physicalSetup,
          physicalDispersionLinearPlusCLM_apply] using hTaylor y q hmom
    refine hR.trans (le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (momentumNorm_nonneg _) (momentumNorm_le_sqrt_two_mul_productNorm _) 2)
      hC.le) ?_)
    rw [mul_pow, Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    ring_nf
    exact le_refl _

end TiltedIsing.Impl.Transfer
