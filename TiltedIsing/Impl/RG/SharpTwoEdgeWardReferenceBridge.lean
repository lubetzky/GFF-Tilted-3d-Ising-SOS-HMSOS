-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20Inputs
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardZeroFree
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardDictionary
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardGaussian
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic

/-! # Bridges: the GMT20 §4 reference model ↔ the project's Ward objects

This file proves the parts of the bridge that do not involve
the Grassmann carriers, and the transport of a tested coefficient bound to the Ward
transfer coefficients:

* the parameter dictionary `GMT20Parameters.toWard` (chart `M` as a determinant-one linear
 equivalence, `Δ`, `Z`, bare coupling, the Gaussian potential );
* the Ward-value dictionary: the Ward coupling `-(d v)` of `toWard` is `τ v̂(p)` with `τ = -λ/(4πΔ)` (GMT20 (4.18)), `d = 1/(4πZ²Δ)`, and the Ward system (c) has the
 unique solution whose mixed component is the project's fixed-volume Ward value with `c = d`;
* the cutoff and covariance dictionary for a profile equal to the project's radial profile
 `S((4 - r²)/3)` on `r ≥ 0`: the base model's `uvCutoff` at `N: ℤ` is the project's
 `referenceDensityCutoffMultiplier` at `N: ℕ`, the active modes are the retained modes, and the
 covariance (4.3) is `gmt20WardModeCovariance` under the chirality dictionary
 `true ↔ ω = +1`;
* `gmt20WardTransferCoefficientBound_of_infraredPairingBound`: the named input
 `GMT20WardTransferCoefficientBound` follows from a bound, uniform in the cutoff, on the
 pairings of source-order-two coefficient measures with the transfer characters at the
 infrared split, through the exact identity
 `gmt20WardTransferCoefficient_eq_torusCoefficientPairing_infrared`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters)

/-! ### Parameter dictionary -/

/-- The matrix `M` of GMT20 (4.1) as a linear equivalence. -/
noncomputable def chartLinearEquiv : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun := P.chart
  invFun := P.chartInv
  map_add' p q := by ext <;> simp only [chart, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c p := by
    ext <;> simp only [chart, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;>
      ring
  left_inv := P.chartInv_chart
  right_inv := P.chart_chartInv

/-- `det M = 1`. -/
theorem chartLinearEquiv_det :
    LinearMap.det (P.chartLinearEquiv : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)) = 1 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one]
  simp [chartLinearEquiv, chart]
  have h := P.sqrtDisc_mul_self
  have hs : P.sqrtDisc ≠ 0 := P.sqrtDisc_pos.ne'
  unfold discriminant at h
  field_simp
  linarith

/-- The matrix `M` as a continuous linear equivalence. -/
noncomputable def chartCLE : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  P.chartLinearEquiv.toContinuousLinearEquiv

theorem chartCLE_det : LinearMap.det P.chartCLE.toLinearEquiv.toLinearMap = 1 :=
  P.chartLinearEquiv_det

@[simp] theorem chartCLE_apply (p : ℝ × ℝ) : P.chartCLE p = P.chart p := rfl

/-- **The parameter dictionary.** The project's Ward parameters of the reference model `P` at
bare coupling `λ`: chart `M`, discriminant `Δ`, wave-function normalization `Z`, bare quartic
coupling `λ`, and the source's Gaussian `π⁻¹e^{-|y|²}` in adapted coordinates. -/
noncomputable def toWard (lam : ℝ) : GMT20WardTorusParameters :=
  GMT20WardTorusParameters.gaussian P.chartCLE P.chartCLE_det
    ⟨P.discriminant, P.discriminant_pos'⟩ ⟨P.Z, P.Z_pos⟩ lam

@[simp] theorem toWard_momentumChart_apply (lam : ℝ) (p : ℝ × ℝ) :
    (P.toWard lam).momentumChart p = P.chart p := rfl

@[simp] theorem toWard_discriminant (lam : ℝ) :
    (P.toWard lam).discriminant.val = P.discriminant := rfl

@[simp] theorem toWard_wavefunction (lam : ℝ) : (P.toWard lam).wavefunction.val = P.Z := rfl

@[simp] theorem toWard_bareQuartic (lam : ℝ) : (P.toWard lam).bareQuartic = lam := rfl

/-- The two transcriptions of the normalized Gaussian `v₀(y) = π⁻¹e^{-|y|²}` coincide, and the
base model's physical potential is the project's adapted potential pulled back by `Mᵀ`. -/
theorem toWard_adaptedPotential (lam : ℝ) :
    (P.toWard lam).adaptedPotential = gaussianPotential := rfl

theorem adaptedPotential_eq_toWard (lam : ℝ) (x : ℝ × ℝ) :
    P.adaptedPotential x = (P.toWard lam).adaptedPotential (P.chartTranspose x) := rfl

/-- The sampled Fourier potential of `toWard` is absolutely summable (for the consumers'
premise `hv`). -/
theorem toWard_potentialSample_summable (lam L : ℝ) (hL : L ≠ 0) :
    Summable fun t : ℤ × ℤ => ‖gmt20WardPotentialSample (P.toWard lam) L t‖ :=
  gmt20WardPotentialSample_summable_gaussian _ _ _ _ _ L hL

/-! ### Ward-value dictionary -/

/-- **Ward coupling.** For `toWard`, the project's Ward coupling `-(d v)` at the periodic
momentum `p = (2π/L)k` is the source's `τ v̂(p)`, `τ = -λ/(4πΔ)` (GMT20 (4.18)),
`v̂(p) = e^{-|p|²/4}`; and `d = 1/(4πZ²Δ)`. -/
theorem toWard_wardCoupling (lam L : ℝ) (k : ℤ × ℤ) :
    let Q := P.toWard lam
    let σ : ℂ := ((Q.wavefunction.val ^ 2 * Q.discriminant.val : ℝ) : ℂ)⁻¹
    let v : ℂ := ((Q.bareQuartic * Q.wavefunction.val ^ 2 : ℝ) : ℂ) *
      Q.adaptedPotentialFourier ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
    let d := σ / ((4 * Real.pi : ℝ) : ℂ)
    d = ((4 * Real.pi * P.Z ^ 2 * P.discriminant : ℝ) : ℂ)⁻¹ ∧
    -(d * v) = (P.tau lam : ℂ) * ((Real.exp (-((2 * Real.pi / L) ^ 2 *
      ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) / 4) : ℝ) : ℂ) := by
  intro Q σ v d
  have hF := GMT20WardTorusParameters.adaptedPotentialFourier_of_gaussian Q rfl
    ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ)))
  have hZ : (P.Z : ℂ) ≠ 0 := by exact_mod_cast P.Z_pos.ne'
  have hΔ : (P.discriminant : ℂ) ≠ 0 := by exact_mod_cast P.discriminant_pos'.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hexp : Real.exp (-(((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))).1 ^ 2 +
      ((2 * Real.pi / L) • ((k.1 : ℝ), (k.2 : ℝ))).2 ^ 2) / 4) =
      Real.exp (-((2 * Real.pi / L) ^ 2 * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)) / 4) := by
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  refine ⟨?_, ?_⟩
  · simp only [d, σ, Q, toWard_wavefunction, toWard_discriminant]
    push_cast
    field_simp
  · simp only [v, d, σ, hF, hexp, Q, toWard_wavefunction, toWard_discriminant, toWard_bareQuartic,
      tau]
    push_cast
    field_simp

/-- **The source Ward system (c) has a unique solution.** With `a = D_ω(p)`, `b = D_{-ω}(p)`
nonzero and `t = τ v̂(p)`, `t² ≠ 1`, the system
`a Sd - t b Sm = -c b`, `b Sm - t a Sd = 0` holds iff
`Sd = -c b/(a(1 - t²))` and `Sm = -(c t)/(1 - t²)`. With `c = d` and `t = -(d v)` (by
`toWard_wardCoupling`), `Sm` is the project's fixed-volume Ward value `-(d τv)/(1 - τv²)` of
`referenceMixedDensityCutoffTransfer_tendsto_ward_of_coefficientLimits`. -/
theorem wardSystem_iff (a b t c Sd Sm : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (ht : 1 - t ^ 2 ≠ 0) :
    (a * Sd - t * b * Sm = -c * b ∧ b * Sm - t * a * Sd = 0) ↔
      (Sd = -c * b / (a * (1 - t ^ 2)) ∧ Sm = -(c * t) / (1 - t ^ 2)) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hSm : Sm * (1 - t ^ 2) = -(c * t) := by
      have : b * (Sm * (1 - t ^ 2)) = b * (-(c * t)) := by linear_combination t * h1 + h2
      exact mul_left_cancel₀ hb this
    have hSd : Sd * (a * (1 - t ^ 2)) = -c * b := by
      have : a * Sd = t * b * Sm - c * b := by linear_combination h1
      linear_combination (1 - t ^ 2) * this + t * b * hSm
    exact ⟨(eq_div_iff (mul_ne_zero ha ht)).mpr hSd, (eq_div_iff ht).mpr hSm⟩
  · rintro ⟨rfl, rfl⟩
    constructor <;> field_simp <;> ring

/-- The chiral symbols of the source never vanish at a nonzero momentum `p = M q`. -/
theorem dispersion_chart_ne_zero (w : ℤˣ) {q : ℝ × ℝ} (hq : q ≠ 0) :
    P.dispersion w (P.chart q) ≠ 0 := by
  rw [dispersion_chart]
  have hs : (P.sqrtDisc : ℂ) ≠ 0 := by exact_mod_cast P.sqrtDisc_pos.ne'
  refine mul_ne_zero hs ?_
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  apply hq
  rcases Int.units_eq_one_or w with rfl | rfl
  · ext
    · simpa using him
    · simpa using hre
  · ext
    · simpa using him
    · simpa using hre

/-! ### Cutoff and covariance dictionary -/

/-- The profile of `P` is the project's radial profile `r ↦ S((4 - r²)/3)` on `r ≥ 0`
(`honeycombShellCutoff`). This is a condition on the parameter, under which the bridges below
hold; an admissible instance of it needs the Gevrey-2 bound of this profile (open). -/
def HasHoneycombProfile : Prop :=
  ∀ r : ℝ, 0 ≤ r → P.chi r = Real.smoothTransition ((4 - r ^ 2) / 3)

theorem adaptedMode_eq_physicalModeMomentum (L : ℝ) (n : ℤ × ℤ) :
    adaptedMode L n = referenceDensityPhysicalModeMomentum L n := by
  simp only [adaptedMode, referenceDensityPhysicalModeMomentum, referenceDensityModeCoordinate,
    Prod.smul_mk, smul_eq_mul]

/-- **Cutoff index.** `χ(2^{-N}|p|)` at `N : ℤ` (base model) is the project's cutoff multiplier
`honeycombShellCutoff((2^N)⁻¹ p)` at `N : ℕ`. -/
theorem uvCutoff_eq_cutoffMultiplier (hχ : P.HasHoneycombProfile) (L : ℝ) (N : ℕ)
    (n : ℤ × ℤ) : P.uvCutoff L (N : ℤ) n = referenceDensityCutoffMultiplier L N n := by
  rw [uvCutoff_eq, hχ _ (by positivity [planeNorm_nonneg (adaptedMode L n)]),
    adaptedMode_eq_physicalModeMomentum]
  unfold referenceDensityCutoffMultiplier honeycombShellCutoff referenceDensityPhysicalCutoffScale
    referenceDensityUVScale planeNorm
  congr 1
  rw [mul_pow, Real.sq_sqrt (by positivity), zpow_neg, zpow_natCast]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The active modes of the base model are the project's retained modes. -/
theorem mem_activeModes_iff_retained (hχ : P.HasHoneycombProfile) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (n : ℤ × ℤ) :
    n ∈ P.activeModes L (N : ℤ) ↔ n ∈ referenceDensityRetainedModeSet L N := by
  rw [P.mem_activeModes_iff hL, P.uvCutoff_eq_cutoffMultiplier hχ]
  rfl

/-- Chirality dictionary: `true ↔ ω = +1`, `false ↔ ω = -1` (the sign of the second adapted
momentum component in GMT20 (4.6) and in `referenceDensityDiracDispersion`). -/
def chiralityUnit (b : Bool) : ℤˣ := if b then 1 else -1

/-- **Free covariance.** Under the profile, cutoff and chirality dictionaries, the covariance
(4.3) of the base model is the project's `gmt20WardModeCovariance` of `toWard`. -/
theorem modeCovariance_eq_gmt20WardModeCovariance (hχ : P.HasHoneycombProfile) (lam : ℝ)
    {L : ℝ} (hL : 0 < L) (N : ℕ) (b : Bool) (n : ReferenceDensityRetainedMode L hL N) :
    P.modeCovariance L (N : ℤ) n.1 (chiralityUnit b) =
      gmt20WardModeCovariance (P.toWard lam) L hL N (b, n) := by
  rw [modeCovariance_adapted, ← uvCutoff_eq, P.uvCutoff_eq_cutoffMultiplier hχ]
  unfold gmt20WardModeCovariance referenceDensityPropagatorMultiplier
    referenceDensityDiracDispersion referenceDensityTorusMomentum
  rw [toWard_wavefunction, toWard_discriminant, ← adaptedMode_eq_physicalModeMomentum]
  have hre : (((adaptedMode L n.1).1 : ℂ) + Complex.I * ((adaptedMode L n.1).2 : ℂ)).re =
      (adaptedMode L n.1).1 := by simp
  have him : (((adaptedMode L n.1).1 : ℂ) + Complex.I * ((adaptedMode L n.1).2 : ℂ)).im =
      (adaptedMode L n.1).2 := by simp
  rw [hre, him]
  unfold sqrtDisc
  have hw : (((chiralityUnit b : ℤˣ) : ℤ) : ℂ) * ((adaptedMode L n.1).2 : ℂ) =
      (((if b then (adaptedMode L n.1).2 else -(adaptedMode L n.1).2) : ℝ) : ℂ) := by
    cases b <;> simp [chiralityUnit]
  rw [hw, div_mul_eq_div_div_swap]
  push_cast
  ring

end TiltedIsing.Impl.Reference.GMT20Parameters

namespace TiltedIsing.Impl.RG

/-! ### Transport of a tested coefficient bound -/

/-- **Tested coefficient bound (form needed by `hfix`(b)).** Eventually in the
ultraviolet band length `n`, for every transfer `k` and order `r`, the pairing of the
source-order-two coefficient measure (chiralities `(!ω, ω)`, no surviving fermions, infrared
split `h = j_L - 1`, cutoff `N = h + n`) with the lifted transfer character `e_{(-k,k)}`,
times `ρʳ`, is at most `a k`. -/
def ReferenceUVInfraredTransferPairingBound (P : GMT20WardTorusParameters) (L : ℝ)
    [Fact (0 < L)] (hL : 0 < L) (ω : Bool) (ρ : ℝ) (a : ℤ × ℤ → ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (k : ℤ × ℤ) (r : ℕ),
    let h := referenceDensityTorusIRScaleIndex L - 1
    let N := (h + (n : ℤ)).toNat
    let χ : Fin 2 → Bool := fun i => if i = 0 then !ω else ω
    let p : Fin 2 → ℤ × ℤ := fun i => if i = 0 then -k else k
    let ν := referenceUV_torusCoefficient (r := r) L hL (gmt20WardTorusPotential P L) χ
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr 0)
    let f := referenceDensityLiftedSourceCharacter L p
    ‖(∫ᵛ x, (f x).re ∂•ν) + Complex.I * ∫ᵛ x, (f x).im ∂•ν‖ * ρ ^ r ≤ a k

/-- **`hfix`(b) from the tested bound** (conditional helper). Through the exact
dictionary `gmt20WardTransferCoefficient_eq_torusCoefficientPairing_infrared`, a tested bound
with radius `ρ` and majorant `a` gives the named input `GMT20WardTransferCoefficientBound`
with radius `ρ/‖λ²Z²‖` (`λ = (Z√Δ)⁻¹`, so `‖λ²Z²‖ = Δ⁻¹`) and majorant `‖2λ²‖ a`. -/
theorem gmt20WardTransferCoefficientBound_of_infraredPairingBound
    (P : GMT20WardTorusParameters) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (hv : Summable fun t => ‖gmt20WardPotentialSample P L t‖) (ω : Bool) (ρ : ℝ)
    (a : ℤ × ℤ → ℝ) (H : ReferenceUVInfraredTransferPairingBound P L hL ω ρ a) :
    let lam : ℂ := ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹
    GMT20WardTransferCoefficientBound P L hL ω
      (ρ / ‖lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2‖) (fun k => ‖2 * lam ^ 2‖ * a k) := by
  intro lam
  have hZ : (P.wavefunction.val : ℂ) ≠ 0 := by exact_mod_cast P.wavefunction.property.ne'
  have hlam : lam ≠ 0 := by
    refine inv_ne_zero ?_
    have : 0 < P.wavefunction.val * Real.sqrt P.discriminant.val :=
      mul_pos P.wavefunction.property (Real.sqrt_pos.mpr P.discriminant.property)
    exact_mod_cast this.ne'
  have hκ : ‖lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (mul_ne_zero (pow_ne_zero _ hlam) (pow_ne_zero _ hZ))
  obtain ⟨n₀, hn₀⟩ := Filter.eventually_atTop.mp H
  set h := referenceDensityTorusIRScaleIndex L - 1 with hh
  refine Filter.eventually_atTop.mpr ⟨(h + (n₀ : ℤ)).toNat, fun N hN k r => ?_⟩
  have hN' : h + (n₀ : ℤ) ≤ (N : ℤ) := le_trans (Int.self_le_toNat _) (by exact_mod_cast hN)
  set n := ((N : ℤ) - h).toNat with hn
  have hnz : (n : ℤ) = (N : ℤ) - h := Int.toNat_of_nonneg (by omega)
  have hnn : n₀ ≤ n := by omega
  have hpos : 0 ≤ h + (n : ℤ) := by omega
  have hNeq : N = (h + (n : ℤ)).toNat := by omega
  have key := gmt20WardTransferCoefficient_eq_torusCoefficientPairing_infrared P L hL hv k ω n
    hpos r
  have hb := hn₀ n hnn k r
  simp only [← hh, ← hNeq] at key hb
  rw [key]
  set X := (∫ᵛ x, (referenceDensityLiftedSourceCharacter L
    (fun i : Fin 2 => if i = 0 then -k else k) x).re ∂•(referenceUV_torusCoefficient (r := r) L
      hL (gmt20WardTorusPotential P L) (fun i : Fin 2 => if i = 0 then !ω else ω)
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr 0))) + Complex.I *
    ∫ᵛ x, (referenceDensityLiftedSourceCharacter L
    (fun i : Fin 2 => if i = 0 then -k else k) x).im ∂•(referenceUV_torusCoefficient (r := r) L
      hL (gmt20WardTorusPotential P L) (fun i : Fin 2 => if i = 0 then !ω else ω)
      (Fin.elim0 : Fin 0 → Bool × Bool) N h n (Sum.inr 0)) with hX
  calc ‖2 * lam ^ 2 * (lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2) ^ r * X‖ *
        (ρ / ‖lam ^ 2 * (P.wavefunction.val : ℂ) ^ 2‖) ^ r
      = ‖2 * lam ^ 2‖ * (‖X‖ * ρ ^ r) := by
        rw [norm_mul, norm_mul, norm_pow, div_pow]
        field_simp
    _ ≤ ‖2 * lam ^ 2‖ * a k := mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- The majorant of the transported bound is summable when `a` is. -/
theorem gmt20WardTransferMajorant_summable (c : ℝ) {a : ℤ × ℤ → ℝ} (ha : Summable a) :
    Summable fun k => c * a k :=
  ha.mul_left c

/-- `λ²Z² = Δ⁻¹` for `λ = (Z√Δ)⁻¹`: the Ward coupling is the coupling divided by `Δ`. -/
theorem gmt20WardCouplingRescale_norm (P : GMT20WardTorusParameters) :
    ‖((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹ ^ 2 *
        (P.wavefunction.val : ℂ) ^ 2‖ = (P.discriminant.val)⁻¹ := by
  have hZ : (P.wavefunction.val : ℂ) ≠ 0 := by exact_mod_cast P.wavefunction.property.ne'
  have hΔ := P.discriminant.property
  have hs : ((Real.sqrt P.discriminant.val : ℝ) : ℂ) ^ 2 = (P.discriminant.val : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ.le]
  have hs0 : ((Real.sqrt P.discriminant.val : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hΔ).ne'
  have h : ((P.wavefunction.val * Real.sqrt P.discriminant.val : ℝ) : ℂ)⁻¹ ^ 2 *
      (P.wavefunction.val : ℂ) ^ 2 = (((P.discriminant.val)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rw [inv_pow, mul_pow, hs]
    field_simp
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hΔ)]

/-- **The iterated mixed limit with the tested bound** (conditional helper). As
`referenceTwoEdgeCutoffLimit_mixed_gaussian_of_zeroFree`, with its premise `hBound` replaced by
the bound `ReferenceUVInfraredTransferPairingBound` at a radius `ρ` with
`|g| < ρΔ` and a summable majorant, through
`gmt20WardTransferCoefficientBound_of_infraredPairingBound`. Remaining named inputs: `hZF`,
`hPair`, `hZero`. -/
theorem referenceTwoEdgeCutoffLimit_mixed_gaussian_of_pairingBound
    (P : GMT20WardTorusParameters) (hP : P.adaptedPotential = gmt20GaussianPotential)
    (ω : Bool) (x : ℝ × ℝ) (hτ : |P.bareQuartic| < 4 * Real.pi * P.discriminant.val)
    (ε : ℝ) (hZF : GMT20WardZeroFreeRadius P ε) (hg : |P.bareQuartic| < ε)
    (hPair : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∃ (ρ : ℝ) (a : ℤ × ℤ → ℝ),
      |P.bareQuartic| < ρ * P.discriminant.val ∧ Summable a ∧
        @ReferenceUVInfraredTransferPairingBound P L ⟨hL⟩ hL ω ρ a)
    (hZero : GMT20WardZeroTransferLimit P ω) :
    let d : ℂ := ((P.wavefunction.val ^ 2 * P.discriminant.val : ℝ) : ℂ)⁻¹ /
      ((4 * Real.pi : ℝ) : ℂ)
    let a : ℂ := ((P.bareQuartic * P.wavefunction.val ^ 2 : ℝ) : ℂ)
    ReferenceTwoEdgeCutoffLimit P false (!ω) ω
      (momentumPairing (P.momentumChart.symm (1, 0)) x,
        momentumPairing (P.momentumChart.symm (0, 1)) x)
      ((((4 * Real.pi ^ 2 : ℝ) : ℂ))⁻¹ * ∫ p, gmt20WardSymbol d a p *
        Complex.exp (Complex.I * (momentumPairing p x : ℂ))) := by
  refine referenceTwoEdgeCutoffLimit_mixed_gaussian_of_zeroFree P hP ω x hτ ε hZF hg ?_ hZero
  filter_upwards [hPair] with L hL' hL
  obtain ⟨ρ, a, hρ, ha, H⟩ := hL' hL
  have : Fact (0 < L) := ⟨hL⟩
  have hv := gmt20WardPotentialSample_summable_of_gaussian P hP L hL.ne'
  have hB := gmt20WardTransferCoefficientBound_of_infraredPairingBound P L hL hv ω ρ a H
  simp only at hB
  rw [gmt20WardCouplingRescale_norm, div_inv_eq_mul] at hB
  exact ⟨_, _, hρ, ha.mul_left _, hB⟩

end TiltedIsing.Impl.RG

/-!
## Statements

### `GMT20Parameters.toWard` and its field lemmas (definition; no premise)
* Source: GMT20 (4.1) (chart `M`, `Δ`), (4.3) (`Z`), (4.11)–(4.12) and manuscript §5.7.2 [`sec:height-covariance`]
 (`v₀(y) = π⁻¹e^{-|y|²}` in adapted coordinates). `chartLinearEquiv_det`: `det M = 1` (PROVED).
* The two transcriptions of `v₀` coincide definitionally (`toWard_adaptedPotential`); the base
 model's physical potential is `v₀ ∘ Mᵀ` (`adaptedPotential_eq_toWard`).

### `toWard_wardCoupling`, `wardSystem_iff`, `dispersion_chart_ne_zero` (PROVED; algebra)
* Source: GMT20 (4.18) `τ = -λ∞/(4πΔ)`; the source system (c) (GMTH17 (5.11)).
* `toWard_wardCoupling`: `d = (4πZ²Δ)⁻¹` and `-(d v(p)) = τ v̂(p)`, `v̂(p) = e^{-|p|²/4}` at
 `p = (2π/L)k`, for every `λ, L, k`.
* `wardSystem_iff`: for `a, b ≠ 0`, `t² ≠ 1`, the system (c) is equivalent to
 `Sd = -cb/(a(1-t²))`, `Sm = -(ct)/(1-t²)`. With `c = d`, `t = τv̂`, `Sm` is exactly the
 project's fixed-volume Ward value `-(d τv)/(1 - τv²)`
 (`referenceMixedDensityCutoffTransfer_tendsto_ward_of_coefficientLimits`). Hence the project's
 internal fixed-`L` result has the form of the system (c) with `c = (4πZ²Δ)⁻¹`. The source's
 `c = (Z^{(1)})²/(8πZ²)` (GMTH17, `Δ = 2`) agrees at `λ = 0` if `Z^{(1)}(0) = 1` (HEURISTIC:
 the free density renormalization is one). This does NOT identify the readouts: the
 equality `T_{L,N}(k) = ` `densityFourierReadout` needs the carrier bridge.

### Cutoff and covariance dictionary (PROVED under the parameter condition `hχ`)
* `uvCutoff_eq_cutoffMultiplier`, `mem_activeModes_iff_retained`,
 `modeCovariance_eq_gmt20WardModeCovariance`: for `P` with `HasHoneycombProfile`
 (`χ(r) = S((4-r²)/3)` on `r ≥ 0`), `N: ℕ` cast to `ℤ`, every `L > 0`, mode `n`, chirality
 `b`: the cutoffs, the active/retained mode sets and the covariances (4.3) agree, with
 `chiralityUnit true = +1` (the sign of the second adapted component in (4.6)).
* `hχ` is a condition selecting the parameter, not a source premise. OPEN: an inhabitant —
 the instance is `χ(r) = S(2-r)`, a different profile; an admissible instance with the
 project's profile needs the Gevrey-2 bound `|χ^{(m)}| ≤ C^{m+1}(m!)²` for
 `r ↦ S((4-r²)/3)` (extended by `1` on `r < 0`). Composition with a quadratic only uses
 `g^{(k)}`, `n/2 ≤ k ≤ n`, with `n!/((2k-n)!(n-k)!2^{n-k})` terms, so the Gevrey-2 class is
 preserved (HEURISTIC count; the crude Faà di Bruno bound loses a factorial).

### `gmt20WardTransferCoefficientBound_of_infraredPairingBound` (PROVED; conditional helper)
* Premise `ReferenceUVInfraredTransferPairingBound P L hL ω ρ a`: eventually in `n`, for all
 `k, r`, `‖⟨ν_{N,r}, e_{(-k,k)}⟩‖ ρʳ ≤ a k`, with `ν_{N,r}` the source-order-two
 coefficient (`referenceUV_torusCoefficient`, chiralities `(!ω, ω)`, no fermions) at the
 infrared split `h = j_L - 1`, `N = h + n`. Conclusion: `GMT20WardTransferCoefficientBound`
 with radius `ρ/‖λ²Z²‖ = ρΔ` (`gmt20WardCouplingRescale_norm`) and majorant `‖2λ²‖ a`.
* `referenceTwoEdgeCutoffLimit_mixed_gaussian_of_pairingBound`: the iterated mixed limit with
 `hBound` replaced by this premise (for all large `L`, some `ρ` with `|g| < ρΔ` and summable
 `a`); `hv` is discharged for the Gaussian. Remaining named inputs: `hZF`, `hPair`, `hZero`.
* If O2 bounds the VARIATION of `ν_{N,r}` uniformly in `N`
 (`‖ν_{N,r}‖_{TV} ≤ A γ₀^{-r}`), then, since `|e_{(-k,k)}| ≤ 1`, it gives the premise only
 with a CONSTANT majorant `a k = A`, which is not summable on `ℤ²`; the premise needs decay in
 `k` uniform in `N` (e.g. bounds on `⟨ν_{N,r}, Δ^m e⟩`, i.e. regularity of the coefficient
 densities in the relative position). Moreover, at source order two the variation is not
 bounded uniformly in `N` (the free density cumulant has variation of order
 `L² log(L2^N)`), so the variation form cannot hold at `r = 0` for the same-chirality
 channel; the mixed channel vanishes at `r = 0`.
-/
