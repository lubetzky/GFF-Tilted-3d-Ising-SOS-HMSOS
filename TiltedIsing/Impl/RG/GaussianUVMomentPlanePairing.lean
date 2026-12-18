-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TracedMultipliers
public import TiltedIsing.Impl.RG.GaussianUVInputRepair
public import TiltedIsing.Impl.RG.ReferenceTerminalTailDefs
public import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic

/-! # UV moment and plane pairing interface -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology FourierTransform SchwartzMap NNReal ENNReal

namespace TiltedIsing.Impl.RG.Weak51.UVPairDraft

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Height TiltedIsing.Impl.Transfer

noncomputable section

abbrev Profile := 𝓢(ReferenceSamplingPlane, ℂ)
abbrev Momentum := ℝ × ℝ
abbrev labels (a b : Bool) (J₁ J₂ : Profile) :=
  packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂

abbrev finite (D : AdaptedInfraredCutoffData) (g : ℝ)
    (J : Fin 2 → Bool → Profile) (L : ℝ) (N : ℤ) :=
  gmt20MixedDerivative (packet8UVScalarN D (g : ℂ)
    (packet9BareProfileFourier J (packet9InitialDensity D g)) L N)

abbrev atPeriod (D : AdaptedInfraredCutoffData) (g : ℝ)
    (J : Fin 2 → Bool → Profile) (L : ℝ) :=
  gmt20MixedDerivative (packet8SignedUVScalar D g J L)

theorem profileProduct_of_test {r : ℝ} {ψ : Momentum → ℝ} {J₁ J₂ : Profile}
    (h : Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂) (k : Momentum) :
    packet8ProfileFourier J₁ (-k) * packet8ProfileFourier J₂ k = (ψ k : ℂ) := by
  rw [h.2.2.2.1 k]
  obtain ⟨V, _, hV, hone⟩ := h.2.2.2.2.1
  by_cases hk : ψ k = 0
  · simp [hk]
  · rw [hone k (hV (subset_tsupport ψ hk)), mul_one]

theorem regularity_of_contDiff (U : Bool → Bool → Momentum → ℂ) (r : ℝ)
    (h : ∀ a b, ContDiff ℝ 1 (U a b)) :
    (∀ a b, Measurable (U a b)) ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ a b,
      ∀ k ∈ packet8NativeBall r, ‖U a b k - U a b 0‖ ≤ K * ‖k‖ := by
  refine ⟨fun a b => (h a b).continuous.measurable, ?_⟩
  let R := max 0 r
  have hK (i : Bool × Bool) := (h i.1 i.2).contDiffOn.exists_lipschitzOnWith
    (by norm_num) (convex_closedBall (0 : Momentum) R) (isCompact_closedBall _ _)
  choose K hLip using hK
  let B := Finset.univ.sup K
  refine ⟨(B : ℝ), B.2, fun a b k hk => ?_⟩
  have hn := norm_packet8Refl_le (packet8ReflInv k)
  rw [packet8Refl_packet8ReflInv] at hn
  have hk' : k ∈ closedBall (0 : Momentum) R :=
    mem_closedBall_zero_iff.mpr ((hn.trans (mem_ball_zero_iff.mp hk).le).trans (le_max_right _ _))
  have hz : (0 : Momentum) ∈ closedBall 0 R := mem_closedBall_self (le_max_left _ _)
  have hdist := (hLip (a,b)).dist_le_mul k hk' 0 hz
  have hle : K (a,b) ≤ B := Finset.le_sup (Finset.mem_univ _)
  simpa only [dist_eq_norm, sub_zero] using hdist.trans
    (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) dist_nonneg)

theorem pairing_of_cutoff_limits {D : AdaptedInfraredCutoffData} {g : ℝ}
    {J : Fin 2 → Bool → Profile} {T : ℝ → ℂ} {z : ℂ}
    (hs : ∀ᶠ L in atTop, Tendsto (finite D g J L) atTop (𝓝 (atPeriod D g J L)))
    (hN : ∀ᶠ L in atTop, Tendsto (finite D g J L) atTop (𝓝 (T L)))
    (hL : Tendsto T atTop (𝓝 z)) : packet9PlaneUVScalar D g J = z := by
  rw [packet9PlaneUVScalar_eq_limUnder]
  apply Filter.Tendsto.limUnder_eq
  apply hL.congr'
  filter_upwards [hN, hs] with L h₁ h₂
  exact tendsto_nhds_unique h₁ h₂

structure Disc (D : AdaptedInfraredCutoffData) (g : ℝ) where
  c : ℝ
  c' : ℝ
  γ : ℝ
  C : ℝ
  δ : ℝ
  C_pos : 0 < C
  majorant : Packet8UVYBoundAt D c γ C
  limits : Packet8UVYLimitsMeasuredAt D c c'
  vacuum : Packet8UVVacuumZeroFree D δ
  small : |g| < min γ δ

abbrev calibration (D : AdaptedInfraredCutoffData) (g : ℝ) (a b : Bool) :=
  (packet9InitialDensity D g (packet8ChiralitySign a))⁻¹ *
  (packet9InitialDensity D g (packet8ChiralitySign b))⁻¹

def row (D : AdaptedInfraredCutoffData) (g : ℝ) (a b : Bool)
    (ψ : Momentum → ℝ) (L : ℝ) (N : ℤ) (d : ℕ) : ℂ :=
  calibration D g a b * (g : ℂ)^d / (L : ℂ)^2 *
    ∑ n ∈ packet8UVBox L N,
      let k := packet8UVTransfer D L n
      (ψ k : ℂ) * packet8UVYcoeff D d L N (packet8ChiralitySign a)
        (packet8ChiralitySign b) n / (packet8WardGaussian (packet7C3Parameters D) k : ℂ)

def coeff {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g)
    (a b : Bool) (j : ℕ) : Momentum → ℂ :=
  d.limits.2.2.choose_spec.choose (packet8ChiralitySign a) (packet8ChiralitySign b) j

def kernel {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g)
    (a b : Bool) (z : Momentum) : ℂ := ∑' j, (g : ℂ)^j * coeff d a b j z

def multiplier {D : AdaptedInfraredCutoffData} {g : ℝ} (d : Disc D g)
    (a b : Bool) (k : Momentum) : ℂ :=
  let p := (packet7C3Parameters D).chartInv k
  calibration D g a b *
    (∫ z : Momentum, kernel d a b z *
      Complex.exp (-Complex.I * ((p.1*z.1 + p.2*z.2 : ℝ) : ℂ))) /
    (packet8WardGaussian (packet7C3Parameters D) k : ℂ)

abbrev Moment {D g} (d : Disc D g) : Prop :=
  ∀ a b, (∀ᵐ z ∂volume, Summable (fun j => (g : ℂ)^j * coeff d a b j z)) ∧
    Integrable (kernel d a b) ∧ Integrable (fun z => ‖z‖ * ‖kernel d a b z‖)

theorem multiplier_contDiff_of_moment {D g} (d : Disc D g) (hM : Moment d)
    (a b : Bool) : ContDiff ℝ 1 (multiplier d a b) := by
  let f : Momentum → ℂ := kernel d a b
  let L : Momentum →L[ℝ] Momentum →L[ℝ] ℝ :=
    (2 * Real.pi)⁻¹ • TiltedIsing.Impl.RG.momentumPairingCLM
  let F : Momentum → ℂ :=
    VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ)) L.toLinearMap₁₂ f
  have hf₀ : Integrable f := (hM a b).2.1
  have hf₁ : Integrable (fun z : Momentum => ‖z‖ * ‖f z‖) := (hM a b).2.2
  have hF : ContDiff ℝ 1 F := by
    apply VectorFourier.contDiff_fourierIntegral L
    intro n hn
    have hn' : n ≤ 1 := by exact_mod_cast hn
    interval_cases n
    · simpa [f, F] using hf₀.norm
    · simpa [f, F] using hf₁
  have hphase (z p : Momentum) :
      (𝐞 (-(L z p)) : ℂ) =
        Complex.exp (-Complex.I * ((z.1 * p.1 + z.2 * p.2 : ℝ) : ℂ)) := by
    rw [show L z p = (2 * Real.pi)⁻¹ * (z.1 * p.1 + z.2 * p.2) by
      simp [L, TiltedIsing.Impl.RG.momentumPairingCLM_apply,
        TiltedIsing.Impl.RG.momentumPairing]]
    rw [Real.fourierChar_apply]
    congr 1
    push_cast
    field_simp
  have hFourier (p : Momentum) : F p =
      ∫ z, f z * Complex.exp (-Complex.I * ((z.1 * p.1 + z.2 * p.2 : ℝ) : ℂ)) := by
    change VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
      L.toLinearMap₁₂ f p = _
    rw [VectorFourier.fourierIntegral]
    apply integral_congr_ae
    filter_upwards with z
    rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, Circle.smul_def, hphase]
    ring
  let P := packet7C3Parameters D
  have hraw : ContDiff ℝ 1 (fun k : Momentum => F (P.chartInv k)) := by
    apply hF.comp
    change ContDiff ℝ 1 (GMT20Parameters.chartInv P)
    unfold GMT20Parameters.chartInv
    fun_prop
  have hgaussR : ContDiff ℝ 1 (fun k : Momentum => packet8WardGaussian P k) := by
    unfold packet8WardGaussian
    fun_prop
  have hgauss : ContDiff ℝ 1
      (fun k : Momentum => ((packet8WardGaussian P k : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hgaussR
  have hgauss_ne (k : Momentum) : ((packet8WardGaussian P k : ℝ) : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    rw [packet8WardGaussian]
    exact Real.exp_ne_zero _
  have hInv := hgauss.inv hgauss_ne
  have hEq : multiplier d a b = fun k =>
      calibration D g a b * F (P.chartInv k) *
        ((packet8WardGaussian P k : ℝ) : ℂ)⁻¹ := by
    funext k
    rw [multiplier, hFourier]
    simp only [P, f]
    simp only [div_eq_mul_inv]
    ring_nf
  rw [hEq]
  have hcal : ContDiff ℝ 1 (fun _ : Momentum => calibration D g a b) := contDiff_const
  simpa [mul_assoc] using hcal.mul (hraw.mul hInv)

abbrev Test (r : ℝ) (P : Bool → Bool → (Momentum → ℝ) → Profile → Profile → Prop) :=
  ∀ a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ → P a b ψ J₁ J₂

abbrev Dictionary (D : AdaptedInfraredCutoffData) (g r : ℝ) :=
  Test r fun a b ψ J₁ J₂ => ∀ L, 8 ≤ packet8UVTorusSize D L → ∀ N,
    packet7InitialRadius D ≤ gmt20NativeUVRadius N →
    HasSum (row D g a b ψ L N) (finite D g (labels a b J₁ J₂) L N)

abbrev Interchange (D : AdaptedInfraredCutoffData) (g r : ℝ) :=
  Test r fun a b _ J₁ J₂ => ∀ᶠ L in atTop,
    Tendsto (finite D g (labels a b J₁ J₂) L) atTop (𝓝 (atPeriod D g (labels a b J₁ J₂) L))

abbrev Plane {D g} (d : Disc D g) (r : ℝ) :=
  Test r fun a b ψ _ _ => ∃ T : ℝ → ℂ,
    (∀ᶠ L in atTop, Tendsto (fun N => ∑' j, row D g a b ψ L N j) atTop (𝓝 (T L))) ∧
    Tendsto T atTop (𝓝 (packet8PlanePairing ψ (multiplier d a b)))

theorem pair_of_limits {D g r} (d : Disc D g) (hm : Moment d)
    (hd : Dictionary D g r) (hi : Interchange D g r) (hp : Plane d r)
    (hside : ∀ᶠ L in atTop, 8 ≤ packet8UVTorusSize D L)
    (hcut : ∀ᶠ N in atTop, packet7InitialRadius D ≤ gmt20NativeUVRadius N) :
    Packet8UVMultiplierInputPair D g r := by
  have hC : ∀ a b, ContDiff ℝ 1 (multiplier d a b) :=
    fun a b => multiplier_contDiff_of_moment d hm a b
  obtain ⟨hmeas, K, hK, hlip⟩ := regularity_of_contDiff _ r hC
  refine ⟨_, K, hK, hmeas, ?_, hlip⟩
  intro a b ψ J₁ J₂ ht
  obtain ⟨T, hN, hL⟩ := hp a b ψ J₁ J₂ ht
  apply pairing_of_cutoff_limits (hi a b ψ J₁ J₂ ht) _ hL
  filter_upwards [hside, hN] with L hL₀ hT
  apply hT.congr'
  filter_upwards [hcut] with N hN₀
  exact (hd a b ψ J₁ J₂ ht L hL₀ N hN₀).tsum_eq

theorem cofinal (D : AdaptedInfraredCutoffData) :
    (∀ᶠ L in atTop, 8 ≤ packet8UVTorusSize D L) ∧
    (∀ᶠ N in atTop, packet7InitialRadius D ≤ gmt20NativeUVRadius N) := by
  constructor
  · have hs : 0 < packet8UVLengthUnit D := div_pos D.shell.dStar.property
      (Real.sqrt_pos.mpr (referenceLatticeOriented_det_pos D))
    filter_upwards [eventually_ge_atTop (8 / packet8UVLengthUnit D)] with L hL
    simpa [packet8UVTorusSize, mul_comm] using (div_le_iff₀ hs).mp hL
  · obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (packet7InitialRadius D) (by norm_num : (1 : ℝ) < 2)
    filter_upwards [eventually_ge_atTop (j : ℤ)] with N hN
    exact hj.le.trans (by
      rw [gmt20NativeUVRadius, ← zpow_natCast]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega))

theorem pair_from_measured_suppliers {D : AdaptedInfraredCutoffData} {g r : ℝ}
    (hcold : Packet8GaussianUVInputMeasured D → Nonempty (Disc D g))
    (hm : ∀ d : Disc D g, Moment d)
    (hd : Dictionary D g r)
    (hi : Interchange D g r)
    (hp : ∀ d : Disc D g, Moment d → Plane d r) :
    Packet8GaussianUVInputMeasured D → Packet8UVMultiplierInputPair D g r := by
  intro h
  obtain ⟨d⟩ := hcold h
  obtain ⟨hside, hcut⟩ := cofinal D
  exact pair_of_limits d (hm d) hd hi (hp d (hm d)) hside hcut

end
end TiltedIsing.Impl.RG.Weak51.UVPairDraft
