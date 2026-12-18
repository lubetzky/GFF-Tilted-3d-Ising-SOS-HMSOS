-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Tactic

/-!
# GMT20 §4: parameters, chart, modes and free covariance of the reference model

This file transcribes, in the source conventions, the data of the continuum reference model of
A. Giuliani, V. Mastropietro, F. L. Toninelli, *Non-integrable dimers: universal fluctuations of
tilted height profiles*, 2020, arXiv:1904.07526 (GMT20), §4, Eqs. (4.1)–(4.6), with the cutoff
profile fixed by §5.4.1 [`sec:infrared-scales`]. 

Only Mathlib is imported.

## The parameter record

* Source: GMT20 (4.1) (`\bar\alpha^j,\bar\beta^j ∈ ℝ`, `Δ = \bar\alpha^1\bar\beta^2 -
 \bar\alpha^2\bar\beta^1 > 0`), (4.3) (`Z > 0`, a `C^∞` profile `χ : ℝ⁺ → [0,1]` equal to one
 below `1` and to zero above `2`), (6.6) (the infrared profile is Gevrey of order two), and the
 manuscript's choice §5.4.1 [`sec:infrared-scales`] ("a nonincreasing radial Gevrey-2 cutoff equal to
  one on the unit ball and zero outside the radius-two ball"), used at §5.4.1 [`sec:infrared-scales`] for both the
 reference and the lattice side.
* Lean: `GMT20AdmissibleProfile` records the radial profile `r ↦ χ(r)` on all of `ℝ`
 (normalized to be one for `r ≤ 1`, so its even extension `q ↦ χ(|q|)` is smooth), its range in
 `[0,1]`, monotonicity, and the Gevrey-2 bound `|χ^{(m)}(r)| ≤ C^{m+1}(m!)^2`.
 `GMT20Parameters` holds only the four real velocities with `Δ > 0`, `Z > 0` and the profile.
 Couplings, correlations, jets, exponents and histories are not fields: they are outputs.
* Inhabited: a module not included in this release compiles the profile
 `χ(r) = S(2 - r)`, `S = Real.smoothTransition`, with its Gevrey-2 bound, and
 `gmt20Parameters_nonempty`. That file is not in the closure of input (a).

## Chart and chiral symbols

* Source: GMT20 (4.1) `M = Δ^{-1/2} (β̄¹ β̄²; -ᾱ¹ -ᾱ²)`, (4.4) `ᾱ_ω = ω ᾱ¹ + i ᾱ²`,
 `β̄_ω = ω β̄¹ + i β̄²`, `D̄_ω(k) = ᾱ_ω k₁ + β̄_ω k₂`, and (4.6).
* Lean: `GMT20Parameters.chart`, `chartInv`, `chartTranspose`, `chartInvTranspose` are the four
 linear maps written in coordinates; `chartInv_chart`, `chart_chartInv`, … are the inverse laws;
 `dispersion_chart` proves `D̄_ω(M q) = √Δ (-i q₁ + ω q₂)`, i.e. The passage from (4.3) to (4.6).

## Modes and covariance

* Source: GMT20 (4.3): modes `k = M p`, `p ∈ (2π/L)(ℤ + 1/2)²`; covariance
 `L² χ_N(k) / (Z D̄_ω(k))`, `χ_N(k) = χ(2^{-N}|M^{-1}k|)`; "only a finite number of non-zero
 Grassmann variables".
* Lean: modes are indexed by `n: ℤ × ℤ` through `adaptedMode L n = (2π/L)(n + (1/2,1/2))` and
 `modeMomentum P L n = M (adaptedMode L n)`; `uvCutoff P L N n = χ(2^{-N} |adaptedMode L n|)`;
 `activeModes P L N` is the finite set of modes with nonzero cutoff (`mem_activeModes_iff`, for
 `0 < L`); `modeCovariance` is the covariance of (4.3); `dispersion_modeMomentum_ne_zero` and
 `modeCovariance_ne_zero` show that it is well defined and nonzero on active modes.
-/

@[expose] public section

open scoped ContDiff

namespace TiltedIsing.Impl.Reference

/-! ### The admissible cutoff profile -/

/-- The radial cutoff profile of the manuscript (§5.4.1 [`sec:infrared-scales`]), which is admissible for GMT20
(4.3) and, after the rescaling of §5.4.1 [`sec:infrared-scales`], for GMT20 (6.6). The profile is recorded on all of
`ℝ` and is normalized to be one for `r ≤ 1`. -/
structure GMT20AdmissibleProfile where
  /-- The profile `r ↦ χ(r)`. -/
  toFun : ℝ → ℝ
  /-- `C^∞` regularity. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Values in `[0,1]`. -/
  nonneg : ∀ r, 0 ≤ toFun r
  /-- Values in `[0,1]`. -/
  le_one : ∀ r, toFun r ≤ 1
  /-- Equal to one on the unit ball. -/
  eq_one : ∀ r, r ≤ 1 → toFun r = 1
  /-- Equal to zero outside the radius-two ball. -/
  eq_zero : ∀ r, 2 ≤ r → toFun r = 0
  /-- Radially nonincreasing. -/
  antitone : Antitone toFun
  /-- Gevrey class of order two. -/
  gevrey : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (r : ℝ),
    |iteratedDeriv m toFun r| ≤ C ^ (m + 1) * ((m.factorial : ℝ)) ^ 2

instance : CoeFun GMT20AdmissibleProfile (fun _ => ℝ → ℝ) := ⟨GMT20AdmissibleProfile.toFun⟩

/-- A nonzero profile value forces the argument below two. -/
theorem GMT20AdmissibleProfile.lt_two_of_ne_zero (χ : GMT20AdmissibleProfile) {r : ℝ}
    (h : χ r ≠ 0) : r < 2 := by
  by_contra h'
  exact h (χ.eq_zero r (le_of_not_gt h'))

/-! ### The parameter record -/

/-- Parameters of the GMT20 reference model: the velocities of (4.1), the field normalization
`Z` of (4.3) and the admissible profile. Nothing else is a field. -/
structure GMT20Parameters where
  /-- `ᾱ¹`. -/
  alpha1 : ℝ
  /-- `ᾱ²`. -/
  alpha2 : ℝ
  /-- `β̄¹`. -/
  beta1 : ℝ
  /-- `β̄²`. -/
  beta2 : ℝ
  /-- `Δ = ᾱ¹β̄² - ᾱ²β̄¹ > 0`. -/
  discriminant_pos : 0 < alpha1 * beta2 - alpha2 * beta1
  /-- The field normalization `Z`. -/
  Z : ℝ
  /-- `Z > 0`. -/
  Z_pos : 0 < Z
  /-- The admissible cutoff profile `χ`. -/
  chi : GMT20AdmissibleProfile

namespace GMT20Parameters

variable (P : GMT20Parameters)

/-- `Δ = ᾱ¹β̄² - ᾱ²β̄¹`. -/
noncomputable def discriminant : ℝ := P.alpha1 * P.beta2 - P.alpha2 * P.beta1

theorem discriminant_pos' : 0 < P.discriminant := P.discriminant_pos

/-- `√Δ`. -/
noncomputable def sqrtDisc : ℝ := Real.sqrt P.discriminant

theorem sqrtDisc_pos : 0 < P.sqrtDisc := Real.sqrt_pos.mpr P.discriminant_pos

theorem sqrtDisc_sq : P.sqrtDisc ^ 2 = P.discriminant :=
  Real.sq_sqrt P.discriminant_pos.le

theorem sqrtDisc_mul_self : P.sqrtDisc * P.sqrtDisc = P.discriminant :=
  Real.mul_self_sqrt P.discriminant_pos.le

/-- The matrix `M` of (4.1), acting on momenta: `M p = Δ^{-1/2}(β̄¹p₁ + β̄²p₂, -ᾱ¹p₁ - ᾱ²p₂)`. -/
noncomputable def chart (p : ℝ × ℝ) : ℝ × ℝ :=
  (P.sqrtDisc⁻¹ * (P.beta1 * p.1 + P.beta2 * p.2),
    P.sqrtDisc⁻¹ * (-P.alpha1 * p.1 - P.alpha2 * p.2))

/-- The inverse matrix `M⁻¹ = Δ^{-1/2}(-ᾱ² -β̄²; ᾱ¹ β̄¹)`. -/
noncomputable def chartInv (k : ℝ × ℝ) : ℝ × ℝ :=
  (P.sqrtDisc⁻¹ * (-P.alpha2 * k.1 - P.beta2 * k.2),
    P.sqrtDisc⁻¹ * (P.alpha1 * k.1 + P.beta1 * k.2))

/-- The transpose `Mᵀ`, acting on positions; the adapted potential is `v(x) = v₀(Mᵀx)`. -/
noncomputable def chartTranspose (x : ℝ × ℝ) : ℝ × ℝ :=
  (P.sqrtDisc⁻¹ * (P.beta1 * x.1 - P.alpha1 * x.2),
    P.sqrtDisc⁻¹ * (P.beta2 * x.1 - P.alpha2 * x.2))

/-- The inverse transpose `(Mᵀ)⁻¹`; the torus of GMT20 is `Λ = (Mᵀ)⁻¹ 𝕋_L`. -/
noncomputable def chartInvTranspose (u : ℝ × ℝ) : ℝ × ℝ :=
  (P.sqrtDisc⁻¹ * (-P.alpha2 * u.1 + P.alpha1 * u.2),
    P.sqrtDisc⁻¹ * (-P.beta2 * u.1 + P.beta1 * u.2))

private theorem inv_sq_mul_disc : P.sqrtDisc⁻¹ * P.sqrtDisc⁻¹ * P.discriminant = 1 := by
  have h := P.sqrtDisc_pos.ne'
  rw [← P.sqrtDisc_mul_self]
  field_simp

theorem chartInv_chart (p : ℝ × ℝ) : P.chartInv (P.chart p) = p := by
  have h := P.inv_sq_mul_disc
  unfold chartInv chart discriminant at *
  ext <;> dsimp only
  · linear_combination p.1 * h
  · linear_combination p.2 * h

theorem chart_chartInv (k : ℝ × ℝ) : P.chart (P.chartInv k) = k := by
  have h := P.inv_sq_mul_disc
  unfold chartInv chart discriminant at *
  ext <;> dsimp only
  · linear_combination k.1 * h
  · linear_combination k.2 * h

theorem chartInvTranspose_chartTranspose (x : ℝ × ℝ) :
    P.chartInvTranspose (P.chartTranspose x) = x := by
  have h := P.inv_sq_mul_disc
  unfold chartInvTranspose chartTranspose discriminant at *
  ext <;> dsimp only
  · linear_combination x.1 * h
  · linear_combination x.2 * h

theorem chartTranspose_chartInvTranspose (u : ℝ × ℝ) :
    P.chartTranspose (P.chartInvTranspose u) = u := by
  have h := P.inv_sq_mul_disc
  unfold chartInvTranspose chartTranspose discriminant at *
  ext <;> dsimp only
  · linear_combination u.1 * h
  · linear_combination u.2 * h

/-- The Euclidean pairing of `ℝ²`. -/
def dot (k x : ℝ × ℝ) : ℝ := k.1 * x.1 + k.2 * x.2

/-- Duality of `M` and `Mᵀ`. -/
theorem dot_chart (p x : ℝ × ℝ) : dot (P.chart p) x = dot p (P.chartTranspose x) := by
  unfold dot chart chartTranspose
  ring

/-- Duality of `M` and `(Mᵀ)⁻¹`: the phase of a mode at a torus point is `p · u`. -/
theorem dot_chart_chartInvTranspose (p u : ℝ × ℝ) :
    dot (P.chart p) (P.chartInvTranspose u) = dot p u := by
  rw [dot_chart, chartTranspose_chartInvTranspose]

/-- The chirality-dependent complex velocity `ᾱ_ω = ω ᾱ¹ + i ᾱ²` of (4.4). -/
noncomputable def alphaBar (w : ℤˣ) : ℂ := ((w : ℤ) : ℂ) * P.alpha1 + Complex.I * P.alpha2

/-- The chirality-dependent complex velocity `β̄_ω = ω β̄¹ + i β̄²` of (4.4). -/
noncomputable def betaBar (w : ℤˣ) : ℂ := ((w : ℤ) : ℂ) * P.beta1 + Complex.I * P.beta2

/-- The chiral symbol `D̄_ω(k) = ᾱ_ω k₁ + β̄_ω k₂` of (4.3). -/
noncomputable def dispersion (w : ℤˣ) (k : ℝ × ℝ) : ℂ :=
  P.alphaBar w * k.1 + P.betaBar w * k.2

/-- GMT20 (4.6): in the adapted coordinates `q = M⁻¹k`, `D̄_ω(Mq) = √Δ (-i q₁ + ω q₂)`. -/
theorem dispersion_chart (w : ℤˣ) (q : ℝ × ℝ) :
    P.dispersion w (P.chart q) =
      (P.sqrtDisc : ℂ) * (-Complex.I * q.1 + ((w : ℤ) : ℂ) * q.2) := by
  have h : (P.sqrtDisc : ℂ)⁻¹ * (P.discriminant : ℂ) = P.sqrtDisc := by
    have hs : (P.sqrtDisc : ℂ) ≠ 0 := by exact_mod_cast P.sqrtDisc_pos.ne'
    rw [← P.sqrtDisc_mul_self, Complex.ofReal_mul]
    field_simp
  unfold dispersion alphaBar betaBar chart
  rw [← h]
  unfold discriminant
  push_cast
  ring

/-- The planar Euclidean norm. -/
noncomputable def planeNorm (q : ℝ × ℝ) : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)

theorem planeNorm_nonneg (q : ℝ × ℝ) : 0 ≤ planeNorm q := Real.sqrt_nonneg _

theorem abs_fst_le_planeNorm (q : ℝ × ℝ) : |q.1| ≤ planeNorm q := by
  unfold planeNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.2])

theorem abs_snd_le_planeNorm (q : ℝ × ℝ) : |q.2| ≤ planeNorm q := by
  unfold planeNorm
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q.1])

/-! ### Antiperiodic modes -/

/-- The adapted momentum `p = (2π/L)(n + (1/2,1/2))` of the antiperiodic mode `n`. -/
noncomputable def adaptedMode (L : ℝ) (n : ℤ × ℤ) : ℝ × ℝ :=
  (2 * Real.pi / L * ((n.1 : ℝ) + 1 / 2), 2 * Real.pi / L * ((n.2 : ℝ) + 1 / 2))

/-- The physical momentum `k = M p` of the mode `n`; these form the set `𝒦` of (4.3). -/
noncomputable def modeMomentum (L : ℝ) (n : ℤ × ℤ) : ℝ × ℝ := P.chart (adaptedMode L n)

theorem chartInv_modeMomentum (L : ℝ) (n : ℤ × ℤ) :
    P.chartInv (P.modeMomentum L n) = adaptedMode L n :=
  P.chartInv_chart _

/-- Adapted momenta of antiperiodic modes never vanish when `L > 0`. -/
theorem adaptedMode_ne_zero {L : ℝ} (hL : 0 < L) (n : ℤ × ℤ) : adaptedMode L n ≠ 0 := by
  intro h
  have h1 := congrArg Prod.fst h
  simp only [adaptedMode, Prod.fst_zero] at h1
  have hc : (2 * Real.pi / L) ≠ 0 := by positivity
  have h2 : ((n.1 : ℝ) + 1 / 2) = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h hc
    · exact h
  have h3 : (2 : ℝ) * n.1 + 1 = 0 := by linarith
  have h4 : (2 * n.1 + 1 : ℤ) = 0 := by exact_mod_cast h3
  omega

/-- The chiral symbol never vanishes on an antiperiodic mode. -/
theorem dispersion_modeMomentum_ne_zero {L : ℝ} (hL : 0 < L) (w : ℤˣ) (n : ℤ × ℤ) :
    P.dispersion w (P.modeMomentum L n) ≠ 0 := by
  rw [modeMomentum, dispersion_chart]
  have hs : (P.sqrtDisc : ℂ) ≠ 0 := by exact_mod_cast P.sqrtDisc_pos.ne'
  refine mul_ne_zero hs ?_
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp at hre him
  apply adaptedMode_ne_zero hL n
  rcases Int.units_eq_one_or w with rfl | rfl
  · ext
    · simpa using him
    · simpa using hre
  · ext
    · simpa using him
    · simpa using hre

/-- The ultraviolet cutoff `χ_N(k) = χ(2^{-N}|M⁻¹ k|)` at the mode `n`. -/
noncomputable def uvCutoff (L : ℝ) (N : ℤ) (n : ℤ × ℤ) : ℝ :=
  P.chi ((2 : ℝ) ^ (-N) * planeNorm (P.chartInv (P.modeMomentum L n)))

theorem uvCutoff_eq (L : ℝ) (N : ℤ) (n : ℤ × ℤ) :
    P.uvCutoff L N n = P.chi ((2 : ℝ) ^ (-N) * planeNorm (adaptedMode L n)) := by
  rw [uvCutoff, chartInv_modeMomentum]

/-- Radius of the integer box containing every active mode. -/
noncomputable def modeBoxRadius (L : ℝ) (N : ℤ) : ℤ :=
  ⌈(2 : ℝ) ^ (N + 1) * L / (2 * Real.pi)⌉ + 1

/-- The active modes: those with nonzero ultraviolet cutoff. They lie in an explicit box. -/
noncomputable def activeModes (L : ℝ) (N : ℤ) : Finset (ℤ × ℤ) := by
  classical
  exact (Finset.Icc (-(modeBoxRadius L N)) (modeBoxRadius L N) ×ˢ
      Finset.Icc (-(modeBoxRadius L N)) (modeBoxRadius L N)).filter
    (fun n => P.uvCutoff L N n ≠ 0)

private theorem abs_le_box_of_cutoff {L : ℝ} (hL : 0 < L) (N : ℤ) {n : ℤ × ℤ}
    (h : P.uvCutoff L N n ≠ 0) :
    |(n.1 : ℝ)| ≤ modeBoxRadius L N ∧ |(n.2 : ℝ)| ≤ modeBoxRadius L N := by
  rw [uvCutoff_eq] at h
  have h2 := P.chi.lt_two_of_ne_zero h
  have hpow : 0 < (2 : ℝ) ^ (-N) := by positivity
  have hnorm : planeNorm (adaptedMode L n) < 2 * (2 : ℝ) ^ N := by
    have hmul : (2 : ℝ) ^ (-N) * (2 : ℝ) ^ N = 1 := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; simp
    have : planeNorm (adaptedMode L n) = (2 : ℝ) ^ N * ((2 : ℝ) ^ (-N) *
        planeNorm (adaptedMode L n)) := by
      rw [← mul_assoc, mul_comm ((2 : ℝ) ^ N), hmul, one_mul]
    rw [this]
    have h2N : 0 < (2 : ℝ) ^ N := by positivity
    nlinarith
  have hc : 0 < 2 * Real.pi / L := by positivity
  have hR : (2 : ℝ) ^ (N + 1) * L / (2 * Real.pi) ≤ (⌈(2 : ℝ) ^ (N + 1) * L /
      (2 * Real.pi)⌉ : ℝ) := Int.le_ceil _
  have hpowsucc : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have key : ∀ c : ℝ, |2 * Real.pi / L * c| ≤ planeNorm (adaptedMode L n) →
      |c| ≤ (2 : ℝ) ^ (N + 1) * L / (2 * Real.pi) := by
    intro c hcn
    rw [abs_mul, abs_of_pos hc] at hcn
    rw [le_div_iff₀ (by positivity), hpowsucc]
    have : 2 * Real.pi / L * |c| < 2 * (2 : ℝ) ^ N := lt_of_le_of_lt hcn hnorm
    rw [div_mul_eq_mul_div, div_lt_iff₀ hL] at this
    nlinarith
  have hA := key _ (abs_fst_le_planeNorm (adaptedMode L n))
  have hB := key _ (abs_snd_le_planeNorm (adaptedMode L n))
  have hbox : ∀ m : ℤ, |(m : ℝ) + 1 / 2| ≤ (2 : ℝ) ^ (N + 1) * L / (2 * Real.pi) →
      |(m : ℝ)| ≤ modeBoxRadius L N := by
    intro m hm
    unfold modeBoxRadius
    push_cast
    have h1 := abs_sub ((m : ℝ) + 1 / 2) (1 / 2)
    simp only [add_sub_cancel_right] at h1
    have : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
    linarith
  exact ⟨hbox _ hA, hbox _ hB⟩

/-- For `0 < L`, a mode is active iff its ultraviolet cutoff is nonzero. -/
theorem mem_activeModes_iff {L : ℝ} (hL : 0 < L) (N : ℤ) (n : ℤ × ℤ) :
    n ∈ P.activeModes L N ↔ P.uvCutoff L N n ≠ 0 := by
  classical
  unfold activeModes
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro h
    obtain ⟨h1, h2⟩ := P.abs_le_box_of_cutoff hL N h
    rw [abs_le] at h1 h2
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h⟩
    · exact_mod_cast h1.1
    · exact_mod_cast h1.2
    · exact_mod_cast h2.1
    · exact_mod_cast h2.2

/-- The free covariance of (4.3): `L² χ_N(k) / (Z D̄_ω(k))` at `k = M p(n)`. -/
noncomputable def modeCovariance (L : ℝ) (N : ℤ) (n : ℤ × ℤ) (w : ℤˣ) : ℂ :=
  ((L ^ 2 * P.uvCutoff L N n : ℝ) : ℂ) / ((P.Z : ℂ) * P.dispersion w (P.modeMomentum L n))

/-- The covariance is nonzero exactly on active modes. -/
theorem modeCovariance_ne_zero {L : ℝ} (hL : 0 < L) (N : ℤ) {n : ℤ × ℤ}
    (hn : n ∈ P.activeModes L N) (w : ℤˣ) : P.modeCovariance L N n w ≠ 0 := by
  rw [P.mem_activeModes_iff hL] at hn
  unfold modeCovariance
  have hZ : (P.Z : ℂ) ≠ 0 := by exact_mod_cast P.Z_pos.ne'
  refine div_ne_zero ?_ (mul_ne_zero hZ (P.dispersion_modeMomentum_ne_zero hL w n))
  have : L ^ 2 * P.uvCutoff L N n ≠ 0 := mul_ne_zero (by positivity) hn
  exact_mod_cast this

/-- Off the active set the covariance vanishes, as `χ_N(k) = 0` there. -/
theorem modeCovariance_eq_zero {L : ℝ} (hL : 0 < L) (N : ℤ) {n : ℤ × ℤ}
    (hn : n ∉ P.activeModes L N) (w : ℤˣ) : P.modeCovariance L N n w = 0 := by
  rw [P.mem_activeModes_iff hL, not_not] at hn
  simp [modeCovariance, hn]

/-- GMT20 (4.6): the covariance in adapted coordinates,
`L² χ(2^{-N}|q|) / (Z √Δ (-i q₁ + ω q₂))` at `q = (2π/L)(n + 1/2)`. -/
theorem modeCovariance_adapted (L : ℝ) (N : ℤ) (n : ℤ × ℤ) (w : ℤˣ) :
    P.modeCovariance L N n w =
      ((L ^ 2 * P.chi ((2 : ℝ) ^ (-N) * planeNorm (adaptedMode L n)) : ℝ) : ℂ) /
        ((P.Z : ℂ) * (P.sqrtDisc : ℂ) *
          (-Complex.I * (adaptedMode L n).1 + ((w : ℤ) : ℂ) * (adaptedMode L n).2)) := by
  rw [modeCovariance, uvCutoff_eq, modeMomentum, dispersion_chart, mul_assoc]

end GMT20Parameters

end TiltedIsing.Impl.Reference
