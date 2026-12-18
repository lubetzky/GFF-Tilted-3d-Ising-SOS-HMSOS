-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedCompact
public import TiltedIsing.Impl.Transfer.DeletedDeterminantSmoothedQuadrature
import Mathlib.Tactic

/-! # Regularized-log quadrature with a common constant for the matched family -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set MeasureTheory Topology
open scoped ContDiff

/-- A single jet bound through order three follows from the Gevrey estimate
on one matched source parameter ball. -/
theorem rgDressedQuarticLog_jetConstant
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ L > 0, (∀ y, ContDiff ℝ 3 (physicalDressedDispersion (F.physicalSetup y))) ∧
      ∀ y k (j : ℕ), j ≤ 3 →
        ‖iteratedFDeriv ℝ j (physicalDressedDispersion (F.physicalSetup y)) k‖ ≤ L := by
  obtain ⟨A, B, hA, hB, hsm, hjet⟩ := F.toSmall.physicalDressedDispersion_uniformGevreyTwo
  let L := A * max 1 B ^ 3 * (6 : ℝ)^2
  refine ⟨L, by dsimp [L]; positivity, fun y => (hsm y).of_le (by simp), ?_⟩
  intro y k j hj
  have h₁ : B ^ j ≤ max 1 B ^ 3 :=
    (pow_le_pow_left₀ hB.le (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left _ _) hj)
  have h₂ : (j.factorial : ℝ) ≤ 6 := by
    have h := Nat.factorial_le hj
    norm_num at h
    exact_mod_cast h
  exact (hjet y j k).trans (by dsimp [L]; gcongr)

/-- The regularized logarithm has a single third-derivative majorant constant
on the entire matched parameter ball (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLogRegularization_thirdDerivative_of_commonBounds
    {ι : Type*} (P : ι → PhysicalDispersionSetup)
    {m L : ℝ} (hm : 0 < m) (hL : 0 < L)
    (hlo : ∀ i q, m * min
      (dist q (rgFourierProjection (physicalDispersionPlusCenter (P i))))
      (dist q (rgFourierProjection (physicalDispersionMinusCenter (P i)))) ≤
        ‖rgDressedFourierDispersion (P i) q‖)
    (hsmooth : ∀ i, ContDiff ℝ 3 (physicalDressedDispersion (P i)))
    (hjet : ∀ i k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion (P i)) k‖ ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ι),
    let Q := P y
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter Q)
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter Q)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℝ × ℝ,
      ‖iteratedFDeriv ℝ 3
        (rgQuarticLogRegularization ε ∘ physicalDressedDispersion Q) k‖ ≤
        C / (min (dist (rgFourierProjection k) p₁) (dist (rgFourierProjection k) p₂) + ε)^3 := by
  obtain ⟨C, hC, hb⟩ := rgQuarticLogRegularization_thirdDerivative_of_derivativeBounds hL
  let l := min m 1
  have hl : 0 < l := lt_min hm one_pos
  refine ⟨C/l^3, by positivity, ?_⟩
  intro y Q p₁ p₂ ε hε hε₁ k
  let μ := physicalDressedDispersion Q
  let r := min (dist (rgFourierProjection k) p₁) (dist (rgFourierProjection k) p₂)
  have hr : 0 ≤ r := le_min dist_nonneg dist_nonneg
  have hk : m * r ≤ ‖μ k‖ := by
    have h := hlo y (rgFourierProjection k)
    rwa [rgDressedFourierDispersion_projection] at h
  refine (hb μ (hsmooth y) (hjet y) ε hε hε₁ k).trans ?_
  have hle : l * (r+ε) ≤ ‖μ k‖ + ε := by
    rw [mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_right (min_le_left _ _) hr).trans hk)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le).trans_eq (one_mul ε))
  rw [div_div, ← mul_pow]
  exact div_le_div_of_nonneg_left hC.le (by positivity)
    (pow_le_pow_left₀ (by positivity) hle _)

/-- The regularized logarithm has a single third-derivative majorant constant
on the entire matched parameter ball (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLogRegularization_thirdDerivative_uniform
    (F : DressedDispersionSourceExactZeroFamily) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : DressedSourceParameter F.s₀.1 F.bStar),
    let P := F.physicalSetup y
    let p₁ := rgFourierProjection (physicalDispersionPlusCenter P)
    let p₂ := rgFourierProjection (physicalDispersionMinusCenter P)
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ k : ℝ × ℝ,
      ‖iteratedFDeriv ℝ 3
        (rgQuarticLogRegularization ε ∘ physicalDressedDispersion P) k‖ ≤
        C / (min (dist (rgFourierProjection k) p₁) (dist (rgFourierProjection k) p₂) + ε)^3 := by
  obtain ⟨m, hm, hlo⟩ := rgDressedFourierDispersion_globalLower_uniform F
  obtain ⟨L, hL, hsmooth, hjet⟩ := rgDressedQuarticLog_jetConstant F
  exact rgDressedQuarticLogRegularization_thirdDerivative_of_commonBounds F.physicalSetup
    hm hL hlo hsmooth hjet

/-- The majorant for the two centered-cell Taylor errors is summable with
a constant shared by all members of the matched family (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLog_cellMajorant_of_commonBounds
    {ι : Type*} (P : ι → PhysicalDispersionSetup)
    {m J₀ : ℝ} (hm : 0 < m) (hJ₀ : 0 < J₀)
    (hlo : ∀ i q, m * min
      (dist q (rgFourierProjection (physicalDispersionPlusCenter (P i))))
      (dist q (rgFourierProjection (physicalDispersionMinusCenter (P i)))) ≤
        ‖rgDressedFourierDispersion (P i) q‖)
    (hsmooth : ∀ i, ContDiff ℝ 3 (physicalDressedDispersion (P i)))
    (hjet : ∀ i k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion (P i)) k‖ ≤ J₀)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ι) (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : ℝ × ℝ),
      ∃ m : FourierTorus → ℝ, (∀ k, 0 ≤ m k) ∧
        (∑ k ∈ rgMomentumGrid T.basis θ, m k) * (2*Real.pi*H/(T.scale : ℝ))^3 ≤ C ∧
        ∀ (z u : ℝ × ℝ), ‖u‖ ≤ 2*Real.pi*H/(T.scale : ℝ) →
          ‖iteratedFDeriv ℝ 3
            (rgQuarticLogRegularization (T.scale : ℝ)⁻¹ ∘
              physicalDressedDispersion (P y)) (z + u)‖ ≤ m (rgFourierProjection z) := by
  let L := 2*Real.pi*H
  let d := min (Real.pi / (3*H)) Real.pi
  let K := ((1+d)/d)^2 + 2*((2+d)/d)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hd : 0 < d := lt_min (by positivity) Real.pi_pos
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨C₀, hC₀, hder⟩ :=
    rgDressedQuarticLogRegularization_thirdDerivative_of_commonBounds P hm hJ₀ hlo hsmooth hjet
  refine ⟨C₀*(1+L)^3 * (2*K) * L^3, by positivity, ?_⟩
  intro y T hT θ
  let Q := P y
  let p₁ := rgFourierProjection (physicalDispersionPlusCenter Q)
  let p₂ := rgFourierProjection (physicalDispersionMinusCenter Q)
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hN₁ : 1 ≤ N := by dsimp [N]; exact_mod_cast T.scale.pos
  let r (k p : FourierTorus) := ((1 + N * dist k p)^3)⁻¹
  let m (k : FourierTorus) := C₀*(1+L)^3 * N^3 * (r k p₁ + r k p₂)
  have hr (k p : FourierTorus) : 0 ≤ r k p := by dsimp [r]; positivity
  refine ⟨m, fun k => by dsimp [m]; positivity, ?_, ?_⟩
  · have h₁ : (∑ k ∈ rgMomentumGrid T.basis θ, r k p₁) ≤ K :=
      rgMomentumGrid_sum_regularizedInvCube_le T hH hT θ p₁
    have h₂ : (∑ k ∈ rgMomentumGrid T.basis θ, r k p₂) ≤ K :=
      rgMomentumGrid_sum_regularizedInvCube_le T hH hT θ p₂
    change (∑ k ∈ rgMomentumGrid T.basis θ, m k) * (L/N)^3 ≤ _
    simp only [m, ← Finset.mul_sum, Finset.sum_add_distrib]
    calc
      _ ≤ (C₀*(1+L)^3*N^3 * (2*K)) * (L/N)^3 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by field_simp [hN.ne'] <;> ring
  · intro z u hu
    have hx : dist (rgFourierProjection (z+u)) (rgFourierProjection z) ≤ ‖u‖ := by
      rw [show rgFourierProjection (z+u) = rgFourierProjection u + rgFourierProjection z by
        apply Prod.ext <;> simp [rgFourierProjection, add_comm]]
      have htrans : dist (rgFourierProjection u + rgFourierProjection z) (rgFourierProjection z) =
          ‖rgFourierProjection u‖ := by simpa using
        (dist_add_right (rgFourierProjection u) 0 (rgFourierProjection z))
      rw [htrans]
      change max ‖(u.1 : AddCircle (2*Real.pi))‖ ‖(u.2 : AddCircle (2*Real.pi))‖ ≤ _
      exact max_le_max (QuotientAddGroup.norm_mk_le_norm) (QuotientAddGroup.norm_mk_le_norm)
    have hsample (p : FourierTorus) :
        1 + N * dist (rgFourierProjection z) p ≤
          (1+L) * (1 + N * dist (rgFourierProjection (z+u)) p) := by
      have ht := dist_triangle (rgFourierProjection z) (rgFourierProjection (z+u)) p
      rw [dist_comm (rgFourierProjection z) (rgFourierProjection (z+u))] at ht
      have ht := ht.trans (add_le_add (hx.trans hu) le_rfl)
      have ht' := mul_le_mul_of_nonneg_left ht hN.le
      change N * dist (rgFourierProjection z) p ≤ N * (L/N + _) at ht'
      rw [mul_add, mul_div_cancel₀ _ hN.ne'] at ht'
      nlinarith [mul_nonneg hL.le (mul_nonneg hN.le
        (dist_nonneg (x := rgFourierProjection (z+u)) (y := p)))]
    have hsingle (p : FourierTorus) :
        C₀ / (dist (rgFourierProjection (z+u)) p + N⁻¹)^3 ≤ C₀*(1+L)^3*N^3*r (rgFourierProjection z) p := by
      let a := dist (rgFourierProjection (z+u)) p
      let b := dist (rgFourierProjection z) p
      have hmain : (1+N*b) ≤ (1+L)*N*(a+N⁻¹) := by
        convert hsample p using 1
        field_simp [hN.ne']
        <;> ring
      change C₀ / (a+N⁻¹)^3 ≤ C₀*(1+L)^3*N^3*((1+N*b)^3)⁻¹
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity : 0 ≤ 1+N*b) hmain 3) hC₀.le
      simpa only [mul_pow, mul_assoc] using hh
    refine (hder y N⁻¹ (inv_pos.mpr hN) (inv_le_one_of_one_le₀ hN₁) (z+u)).trans ?_
    rcases le_total (dist (rgFourierProjection (z+u)) p₁)
        (dist (rgFourierProjection (z+u)) p₂) with h | h
    · rw [min_eq_left h]
      exact (hsingle p₁).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (hr _ _)) (by positivity))
    · rw [min_eq_right h]
      exact (hsingle p₂).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (hr _ _)) (by positivity))

/-- The majorant for the two centered-cell Taylor errors is summable with
a constant shared by all members of the matched family (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLog_cellMajorant_uniform
    (F : DressedDispersionSourceExactZeroFamily)
    {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ (y : DressedSourceParameter F.s₀.1 F.bStar) (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ (θ : ℝ × ℝ),
      ∃ m : FourierTorus → ℝ, (∀ k, 0 ≤ m k) ∧
        (∑ k ∈ rgMomentumGrid T.basis θ, m k) * (2*Real.pi*H/(T.scale : ℝ))^3 ≤ C ∧
        ∀ (z u : ℝ × ℝ), ‖u‖ ≤ 2*Real.pi*H/(T.scale : ℝ) →
          ‖iteratedFDeriv ℝ 3
            (rgQuarticLogRegularization (T.scale : ℝ)⁻¹ ∘
              physicalDressedDispersion (F.physicalSetup y)) (z + u)‖ ≤ m (rgFourierProjection z) := by
  obtain ⟨m, hm, hlo⟩ := rgDressedFourierDispersion_globalLower_uniform F
  obtain ⟨L, hL, hsmooth, hjet⟩ := rgDressedQuarticLog_jetConstant F
  exact rgDressedQuarticLog_cellMajorant_of_commonBounds F.physicalSetup hm hL hlo hsmooth hjet hH

local notation "X" => (ℝ × ℝ)
local notation "Hess" => (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ)
local notation "U" => rgClosedUnitCell
local notation "I" => (Icc (-Real.pi) Real.pi)

private theorem rgFourierProjection_quotientUniform :
    IsQuotientMap rgFourierProjection := by
  let Q := AddCircle (2 * Real.pi)
  have hop : IsOpenMap (fun x : ℝ => (x : Q)) := QuotientAddGroup.isOpenMap_coe
  have hcont : Continuous (fun x : ℝ => (x : Q)) := continuous_quotient_mk'
  exact (hop.prodMap hop).isQuotientMap (hcont.prodMap hcont) rgFourierProjection_surjective

private theorem rgFourierProjection_measurePreserving :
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

private theorem rgPeriodicHessian_eq_of_projection_eq (f : X → ℝ)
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

private theorem rgSmoothedLog_contDiff {μ : X → ℂ} (hμ : ContDiff ℝ 3 μ)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 3 (rgQuarticLogRegularization ε ∘ μ) := by
  have hr : ContDiff ℝ 3 (fun p => (μ p).re) := Complex.reCLM.contDiff.comp hμ
  have hi : ContDiff ℝ 3 (fun p => (μ p).im) := Complex.imCLM.contDiff.comp hμ
  have hnorm : ContDiff ℝ 3 (fun p => Complex.normSq (μ p)) := by
    simpa only [Complex.normSq_apply] using (hr.mul hr).add (hi.mul hi)
  have h := (hnorm.pow 2).add (contDiff_const (c := ε^4))
  exact (h.log (fun _ => by positivity)).div_const 4

/-- The complete periodic quadrature for the smoothed dressed symbol.
The same cubic majorant pays the two sampling errors and the averaged
periodic Hessian cancels (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLog_gridQuadrature_of_commonBounds
    {ι : Type*} (P : ι → PhysicalDispersionSetup)
    {m J₀ : ℝ} (hm : 0 < m) (hJ₀ : 0 < J₀)
    (hlo : ∀ i q, m * min
      (dist q (rgFourierProjection (physicalDispersionPlusCenter (P i))))
      (dist q (rgFourierProjection (physicalDispersionMinusCenter (P i)))) ≤
        ‖rgDressedFourierDispersion (P i) q‖)
    (hsmooth : ∀ i, ContDiff ℝ 3 (physicalDressedDispersion (P i)))
    (hjet : ∀ i k (j : ℕ), j ≤ 3 →
      ‖iteratedFDeriv ℝ j (physicalDressedDispersion (P i)) k‖ ≤ J₀)
    {H : ℝ} (hH : 0 < H) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (y : ι),
      let D := rgDressedFourierDispersion (P y)
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → 2*H < (T.scale : ℝ) →
      ∀ (θ : ℝ × ℝ),
        let f := rgQuarticLogRegularization (T.scale : ℝ)⁻¹ ∘ D
        |(∑ k ∈ rgMomentumGrid T.basis θ, f k) -
          ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * ∫ k : FourierTorus, f k| ≤ C := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨C, hC, hmajorant⟩ :=
    rgDressedQuarticLog_cellMajorant_of_commonBounds P hm hJ₀ hlo hsmooth hjet hH
  refine ⟨C, hC, ?_⟩
  intro y D T hT hN θ fT
  let ε := (T.scale : ℝ)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by exact_mod_cast T.scale.pos)
  let Q := P y
  let μ := physicalDressedDispersion Q
  let f := rgQuarticLogRegularization ε ∘ μ
  have hμ : ContDiff ℝ 3 μ :=
    hsmooth y
  have hf : ContDiff ℝ 3 f := rgSmoothedLog_contDiff hμ hε
  have hproj (x : X) : fT (rgFourierProjection x) = f x := by
    simp only [fT, f, D, μ, Q, ε, Function.comp_apply, rgDressedFourierDispersion_projection]
  have hft : Continuous fT := rgFourierProjection_quotientUniform.continuous_iff.mpr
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
    simp only [f, μ, Function.comp_apply, physicalDressedDispersion_periodic]
  have hJ (x : X) : J (rgFourierProjection x) = iteratedFDeriv ℝ 2 f x :=
    rgPeriodicHessian_eq_of_projection_eq f hperiod (hz _)
  have hJc : Continuous J := rgFourierProjection_quotientUniform.continuous_iff.mpr
    (by simpa only [Function.comp_def, hJ] using hf.continuous_iteratedFDeriv (m := 2) (by norm_num))
  have hJintegrable : Integrable J volume :=
    hJc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJzero : (∫ k, J k) = 0 := by
    have hm := integral_map rgFourierProjection_measurePreserving.measurable.aemeasurable
      (μ := (volume : Measure X).restrict (I ×ˢ I)) hJc.aestronglyMeasurable
    rw [rgFourierProjection_measurePreserving.map_eq] at hm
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
  obtain ⟨m, hm, hmass, hbound⟩ := hmajorant y T hT θ
  let error (k : FourierTorus) := (∫ e in U, fT (rgFourierProjection (z k + A e))) - fT k -
    (∫ e in U, Hf (rgFourierProjection (z k + A e))) / 2
  have herr (k : FourierTorus) : |error k| ≤ m k * L^3 := by
    have h := rgCenteredCellAverage_sub_hessianAverage_le f hf A (z k) (hm k) hL hA
      (fun u hu => by simpa only [f, μ, Q, ε, hz] using hbound (z k) u hu)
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
    ((Finset.sum_le_sum (fun k _ => herr k)).trans (by
      rw [← Finset.sum_mul]
      exact hmass))

/-- The complete periodic quadrature for the smoothed dressed symbol.
The same cubic majorant pays the two sampling errors and the averaged
periodic Hessian cancels (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgDressedQuarticLog_gridQuadrature_uniform
    (F : DressedDispersionSourceExactZeroFamily)
    {H : ℝ} (hH : 0 < H) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    ∃ C : ℝ, 0 < C ∧ ∀ (y : DressedSourceParameter F.s₀.1 F.bStar),
      let D := rgDressedFourierDispersion (F.physicalSetup y)
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → 2*H < (T.scale : ℝ) →
      ∀ (θ : ℝ × ℝ),
        let f := rgQuarticLogRegularization (T.scale : ℝ)⁻¹ ∘ D
        |(∑ k ∈ rgMomentumGrid T.basis θ, f k) -
          ((rgTorusVolume T : ℝ) / (2*Real.pi)^2) * ∫ k : FourierTorus, f k| ≤ C := by
  obtain ⟨m, hm, hlo⟩ := rgDressedFourierDispersion_globalLower_uniform F
  obtain ⟨L, hL, hsmooth, hjet⟩ := rgDressedQuarticLog_jetConstant F
  exact rgDressedQuarticLog_gridQuadrature_of_commonBounds F.physicalSetup hm hL hlo hsmooth hjet hH

end TiltedIsing.Impl.Transfer
