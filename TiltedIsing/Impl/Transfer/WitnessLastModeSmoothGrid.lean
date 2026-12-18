-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantHessianAverage
public import TiltedIsing.Impl.Transfer.DeletedDeterminantGridCount
import TiltedIsing.Impl.Transfer.DeletedDeterminantCellIntegrals
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import Mathlib.Tactic

/-! # Cubic reciprocal quadrature for smooth quadratic-normalization terms -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set MeasureTheory Topology
open scoped Classical

local notation "X" => (ℝ × ℝ)
local notation "Hess" => (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ)
local notation "U" => rgClosedUnitCell
local notation "I" => (Icc (-Real.pi) Real.pi)

private theorem fourierProjection_isQuotientMap :
    IsQuotientMap rgFourierProjection := by
  let Q := AddCircle (2 * Real.pi)
  have hop : IsOpenMap (fun x : ℝ => (x : Q)) := QuotientAddGroup.isOpenMap_coe
  have hcont : Continuous (fun x : ℝ => (x : Q)) := continuous_quotient_mk'
  exact (hop.prodMap hop).isQuotientMap (hcont.prodMap hcont) rgFourierProjection_surjective

private theorem fourierProjection_preservesSquareMeasure :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    MeasurePreserving rgFourierProjection (volume.restrict (I ×ˢ I)) volume := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  have hμ : (volume : Measure ℝ).restrict (Ioc (-Real.pi) (-Real.pi + 2 * Real.pi)) =
      volume.restrict I := by
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hq := AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi)
  rw [hμ] at hq
  have h := hq.prod hq
  rwa [Measure.prod_restrict, ← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h

private theorem periodicHessian_eq_of_projection_eq (f : X → ℝ)
    (hperiod : ∀ x (m n : ℤ), f (x + (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ))) = f x)
    {x y : X} (h : rgFourierProjection x = rgFourierProjection y) :
    iteratedFDeriv ℝ 2 f x = iteratedFDeriv ℝ 2 f y := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change (x.1 : AddCircle (2*Real.pi)) = y.1 at h₁
  change (x.2 : AddCircle (2*Real.pi)) = y.2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  let b : X := (2*Real.pi*(m : ℝ), 2*Real.pi*(n : ℝ))
  have hxy : x = y + b := by
    rw [zsmul_eq_mul] at hm hn
    apply Prod.ext
    · change x.1 = y.1 + 2*Real.pi*(m : ℝ)
      linarith
    · change x.2 = y.2 + 2*Real.pi*(n : ℝ)
      linarith
  rw [hxy, ← iteratedFDeriv_comp_add_right (f := f) 2 b y]
  congr 2
  exact funext fun p => hperiod p m n

/-- The integrated Hessian cancels in a centered reciprocal-cell sum.
The remainder uses a local bound for the third derivative around each
grid center. For the smooth term in the proof of Proposition 5.37 [`prop:last-mode-source-formula`], third derivatives
on the cutoff support and the number of intersecting cells therefore
suffice for a summable shell error. -/
theorem witnessLastMode_periodicGridError_le
    (T : RGTorusShape) {H : ℝ} (hT : rgTorusShapeNorm T ≤ H)
    (hH : 0 < H) (hN : 2*H < (T.scale : ℝ))
    (θ : ℝ × ℝ) (fT : FourierTorus → ℝ) (f : X → ℝ)
    (hf : ContDiff ℝ 3 f) (hproj : ∀ x, fT (rgFourierProjection x) = f x)
    (m : FourierTorus → ℝ) (hm : ∀ k, 0 ≤ m k)
    (hbound : ∀ z u : X, ‖u‖ ≤ 2*Real.pi*H / (T.scale : ℝ) →
      ‖iteratedFDeriv ℝ 3 f (z+u)‖ ≤ m (rgFourierProjection z)) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    |(∑ k ∈ rgMomentumGrid T.basis θ, fT k) -
      ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * ∫ k : FourierTorus, fT k| ≤
      (∑ k ∈ rgMomentumGrid T.basis θ, m k) * (2*Real.pi*H / (T.scale : ℝ))^3 := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  have hft : Continuous fT := fourierProjection_isQuotientMap.continuous_iff.mpr
    (by simpa only [Function.comp_def, hproj] using hf.continuous)
  let z (k : FourierTorus) : X := Classical.choose (rgFourierProjection_surjective k)
  have hz (k : FourierTorus) : rgFourierProjection (z k) = k :=
    Classical.choose_spec (rgFourierProjection_surjective k)
  let L := 2*Real.pi*H / (T.scale : ℝ)
  let A := rgCenteredReciprocalCLM T.basis
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hA (e : X) (he : e ∈ U) : ‖A e‖ ≤ L := rgCenteredReciprocalCLM_norm_le T hT he
  let B := rgUnitHessianAverage A hA
  let J (k : FourierTorus) : Hess := iteratedFDeriv ℝ 2 f (z k)
  have hperiod (x : X) (m n : ℤ) :
      f (x + (2*Real.pi*(m:ℝ), 2*Real.pi*(n:ℝ))) = f x := by
    rw [← hproj, ← hproj]
    congr 1
    apply Prod.ext
    · change ((x.1 + 2*Real.pi*(m:ℝ) : ℝ) : AddCircle (2*Real.pi)) =
        (x.1 : AddCircle (2*Real.pi))
      rw [AddCircle.coe_add, mul_comm (2*Real.pi), ← zsmul_eq_mul, AddCircle.coe_zsmul,
        AddCircle.coe_period, zsmul_zero, add_zero]
    · change ((x.2 + 2*Real.pi*(n:ℝ) : ℝ) : AddCircle (2*Real.pi)) =
        (x.2 : AddCircle (2*Real.pi))
      rw [AddCircle.coe_add, mul_comm (2*Real.pi), ← zsmul_eq_mul, AddCircle.coe_zsmul,
        AddCircle.coe_period, zsmul_zero, add_zero]
  have hJ (x : X) : J (rgFourierProjection x) = iteratedFDeriv ℝ 2 f x :=
    periodicHessian_eq_of_projection_eq f hperiod (hz _)
  have hJc : Continuous J := fourierProjection_isQuotientMap.continuous_iff.mpr
    (by simpa only [Function.comp_def, hJ] using hf.continuous_iteratedFDeriv (m := 2) (by norm_num))
  have hJintegrable : Integrable J volume :=
    hJc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJzero : (∫ k, J k) = 0 := by
    have hm := integral_map fourierProjection_preservesSquareMeasure.measurable.aemeasurable
      (μ := (volume : Measure X).restrict (I ×ˢ I)) hJc.aestronglyMeasurable
    rw [fourierProjection_preservesSquareMeasure.map_eq] at hm
    rw [hm]
    simp_rw [hJ]
    exact rgPeriodicHessian_integral_zero_multilinear f (hf.of_le (by norm_num))
      (fun x => by simpa using hperiod x 1 0) (fun x => by simpa using hperiod x 0 1)
  let Hf (k : FourierTorus) := B (J k)
  have hHf : Continuous Hf := B.continuous.comp hJc
  have hHfzero : (∫ k, Hf k) = 0 := by
    change (∫ k, B (J k)) = 0
    rw [B.integral_comp_comm hJintegrable, hJzero, map_zero]
  let G := rgMomentumGrid T.basis θ
  let σ := (2*Real.pi)^2 / (rgTorusVolume T : ℝ)
  have hV : 0 < (rgTorusVolume T : ℝ) := by exact_mod_cast rgPeriodBasisVolume_pos T.basis
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hsum (g : FourierTorus → ℝ) (hg : Continuous g) :
      (∫ k, g k) = σ * ∑ k ∈ G, ∫ e in U, g (rgFourierProjection (z k+A e)) := by
    rw [rgIntegral_eq_sum_centeredFourierCells T.basis θ g
      (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h := rgIntegral_centeredFourierCell_eq_unitAverage T hT hN (z k) g hg.measurable
    rwa [hz] at h
  let error (k : FourierTorus) := (∫ e in U, fT (rgFourierProjection (z k + A e))) - fT k -
    (∫ e in U, Hf (rgFourierProjection (z k + A e))) / 2
  have herr (k : FourierTorus) : |error k| ≤ m k * L^3 := by
    have h := rgCenteredCellAverage_sub_hessianAverage_le f hf A (z k) (hm k) hL hA
      (fun u hu => by simpa only [hz] using hbound (z k) u hu)
    have hcenter := hproj (z k)
    rw [hz] at hcenter
    simpa only [error, Hf, hJ, hproj, hcenter, B] using h
  have hsumH : (∑ k ∈ G, ∫ e in U, Hf (rgFourierProjection (z k + A e))) = 0 := by
    have h := hsum Hf hHf
    rw [hHfzero, eq_comm, mul_eq_zero] at h
    exact h.resolve_left hσ.ne'
  have hpref :
      ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * (∫ k, fT k) =
        ∑ k ∈ G, ∫ e in U, fT (rgFourierProjection (z k + A e)) := by
    rw [hsum fT hft, ← mul_assoc]
    have h : ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * σ = 1 := by
      dsimp [σ]
      field_simp [hV.ne', Real.pi_ne_zero]
    rw [h, one_mul]
  rw [hpref, ← abs_neg, neg_sub]
  have heq : (∑ k ∈ G, error k) =
      (∑ k ∈ G, ∫ e in U, fT (rgFourierProjection (z k + A e))) - ∑ k ∈ G, fT k := by
    simp only [error, Finset.sum_sub_distrib, ← Finset.sum_div, hsumH, zero_div, sub_zero]
  rw [← heq]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun k _ => herr k)).trans_eq (Finset.sum_mul _ _ _).symm)

/-- A smooth logarithmic shell supported on a ball of radius proportional
to `s`, with third derivative bounded by `M/s³`, has grid error bounded
by a constant times `M/(Ns)`. The stopping rule controls both the number
of intersecting cells and the sum of these errors over dyadic shells. This
gives a polynomial alternative for summing the smooth part of the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem witnessLastMode_localizedPeriodicGridError_le
    (T : RGTorusShape) {H : ℝ} (hT : rgTorusShapeNorm T ≤ H)
    (hH : 0 < H) (hN : 2*H < (T.scale : ℝ))
    (θ : ℝ × ℝ) (fT : FourierTorus → ℝ) (f : X → ℝ)
    (hf : ContDiff ℝ 3 f) (hproj : ∀ x, fT (rgFourierProjection x) = f x)
    (p : FourierTorus) {R s M cstar : ℝ} (hR : 0 ≤ R) (hs : 0 < s) (hM : 0 ≤ M)
    (hcstar : 0 < cstar) (hstop : cstar ≤ (T.scale : ℝ) * s)
    (hsize : ∀ x, ‖iteratedFDeriv ℝ 3 f x‖ ≤ M / s^3)
    (hout : ∀ x, R*s < dist (rgFourierProjection x) p → iteratedFDeriv ℝ 3 f x = 0) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    let d := min (Real.pi / (3*H)) Real.pi
    let L := 2*Real.pi*H
    |(∑ k ∈ rgMomentumGrid T.basis θ, fT k) -
      ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * ∫ k : FourierTorus, fT k| ≤
      (L^3 * ((R + (L+d)/cstar)/d)^2) * (M / ((T.scale : ℝ)*s)) := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  intro d L
  let N : ℝ := T.scale
  let G := rgMomentumGrid T.basis θ
  let B := G.filter (fun k => dist k p ≤ R*s + L/N)
  let m (k : FourierTorus) := if dist k p ≤ R*s + L/N then M/s^3 else 0
  have hN₀ : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hd : 0 < d := lt_min (by positivity) Real.pi_pos
  have hL : 0 < L := by dsimp [L]; positivity
  have hm (k) : 0 ≤ m k := by
    dsimp only [m]
    split_ifs <;> positivity
  have hbound (z u : X) (hu : ‖u‖ ≤ L/N) :
      ‖iteratedFDeriv ℝ 3 f (z+u)‖ ≤ m (rgFourierProjection z) := by
    by_cases h : dist (rgFourierProjection z) p ≤ R*s + L/N
    · simpa only [m, ite_eq_left h] using hsize (z+u)
    have hx : dist (rgFourierProjection (z+u)) (rgFourierProjection z) ≤ ‖u‖ := by
      rw [show rgFourierProjection (z+u) = rgFourierProjection u + rgFourierProjection z by
        apply Prod.ext <;> simp [rgFourierProjection, add_comm]]
      have htrans : dist (rgFourierProjection u + rgFourierProjection z) (rgFourierProjection z) =
          ‖rgFourierProjection u‖ := by simpa using
        (dist_add_right (rgFourierProjection u) 0 (rgFourierProjection z))
      rw [htrans]
      change max ‖(u.1 : AddCircle (2*Real.pi))‖ ‖(u.2 : AddCircle (2*Real.pi))‖ ≤ _
      exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm
    have ht := dist_triangle (rgFourierProjection z) (rgFourierProjection (z+u)) p
    rw [dist_comm (rgFourierProjection z) (rgFourierProjection (z+u))] at ht
    have hh := hout (z+u) (by linarith [lt_of_not_ge h] :
      R*s < dist (rgFourierProjection (z+u)) p)
    rw [hh, norm_zero]
    exact hm _
  have hcard : (B.card : ℝ) ≤ ((R*N*s+L+d)/d)^2 := by
    have he : (R*N*s+L)/N = R*s + L/N := by field_simp
    have hc := rgMomentumGrid_card_near_le T hH hT
      (show 0 ≤ R*N*s+L by positivity) θ p
    dsimp only at hc
    rw [he] at hc
    exact hc
  have hdiam : R*N*s+L+d ≤ (R + (L+d)/cstar)*(N*s) := by
    have hh := mul_le_mul_of_nonneg_left hstop (show 0 ≤ (L+d)/cstar by positivity)
    rw [div_mul_cancel₀ _ hcstar.ne'] at hh
    linarith
  have hcard' : (B.card : ℝ) ≤ ((R + (L+d)/cstar)/d)^2 * (N*s)^2 := by
    apply hcard.trans
    refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hdiam hd.le) 2).trans_eq ?_
    ring
  have hsum : (∑ k ∈ G, m k) = (B.card : ℝ) * (M / s^3) := by
    dsimp only [m]
    rw [← Finset.sum_filter]
    change (∑ _ ∈ B, M / s^3) = _
    rw [Finset.sum_const, nsmul_eq_mul]
  refine (witnessLastMode_periodicGridError_le T hT hH hN θ fT f hf hproj m hm hbound).trans ?_
  change (∑ k ∈ G, m k) * (L/N)^3 ≤ _
  rw [hsum]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard' (by positivity))
    (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The inverse scaled mesh errors form a geometric series backwards
from the stopping scale. This sums the cubic quadrature bound uniformly
in the number of integrated shells. -/
theorem witnessLastMode_invScaledMesh_sum_le (N s₀ cstar : ℝ)
    (hN : 0 < N) (hs₀ : 0 < s₀) (hcstar : 0 < cstar) (J : ℕ)
    (hstop : cstar ≤ N * (s₀ / (2 : ℝ)^J)) :
    (∑ j ∈ Finset.range J, (N * (s₀ / (2 : ℝ)^j))⁻¹) ≤ cstar⁻¹ := by
  have he (j : ℕ) : (N * (s₀ / (2 : ℝ)^j))⁻¹ = (N*s₀)⁻¹ * (2 : ℝ)^j := by
    rw [← mul_div_assoc, inv_div]
    simp only [div_eq_mul_inv, mul_comm]
  have hsum (j : ℕ) : (∑ k ∈ Finset.range j, (2 : ℝ)^k) ≤ (2 : ℝ)^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, pow_succ]; linarith
  simp_rw [he, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hsum J) (by positivity)).trans
    ((he J).symm.trans_le (inv_anti₀ hcstar hstop))

end TiltedIsing.Impl.Transfer
