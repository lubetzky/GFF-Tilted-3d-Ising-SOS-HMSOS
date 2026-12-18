-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import TiltedIsing.Impl.Reference.GMT20FiniteModelInteraction
public import Mathlib.Analysis.Analytic.Basic

/-! # GMT20 native reference

Giuliani, Mastropietro and Toninelli, *Non-integrable dimers: universal fluctuations of tilted
height profiles*, CMP 377 (2020), 1883–1959, arXiv:1904.07526.

The reference-side quartic model uses the chiral dispersion of (4.4) in its own units.
`GMT20FiniteModelParameters` supplies its determinant-one adapted chart and the antiperiodic
momenta (4.3). The integer UV regulator uses those same momenta. `GMT17PureLocalBeta` supplies the finite-mode
algebra, normalized Wick integration with an absorbed shell, and the Taylor jet probes.
The interaction below is the Fourier form of (4.11)–(4.12), with the full potential at
every UV cutoff. The RG step retains the full generated quartic and irrelevant terms.

The UV restart splits off the (6.6) scale-zero covariance in (4.3), removes the UV
cutoff at fixed period in its vacuum-normalized coefficients, and then uses the
infinite-period localization of (6.37) at each IR step. This specifies the regulator
prescription. Equation (4.16) has this order for correlations. The
fixed-scale identification for the running jets still requires verification.

Sections 6.4.7–6.4.9 and 6.6 use a second model, the square-lattice interacting dimers of
(2.7), Assumption 1 and (2.10)–(2.12). The dressed velocities (6.4)–(6.5) and the
infrared values of the lattice flow (6.87) are needed to determine the family
in (6.104) and the bare field normalization chosen after (6.105).
-/

@[expose] public section

open Filter MeasureTheory
open scoped ContDiff Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock

/-- The potential in the adapted coordinates of GMT20 (4.11)–(4.12). The norm in the radial
and decay conditions is Euclidean. -/
structure GMT20NativePotential where
  /-- The real potential before composition with the transpose of the momentum chart. -/
  toFun : ℝ × ℝ → ℝ
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Rotation invariance. -/
  radial : ∀ x y, planeNorm x = planeNorm y → toFun x = toFun y
  /-- Exponential spatial decay. -/
  decay : ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ x, |toFun x| ≤ C * Real.exp (-a * planeNorm x)
  /-- Normalization of the continuum integral. -/
  integral_eq_one : ∫ x, toFun x = 1

/-- The transfer multiplier of the periodized (4.11) potential at an adapted
momentum. The chart in (4.1) has Jacobian one. -/
noncomputable def GMT20NativePotential.fourier (v : GMT20NativePotential) (q : ℝ × ℝ) : ℂ :=
  ∫ x, (v.toFun x : ℂ) * Complex.exp (-Complex.I * (dot q x : ℂ))

/-- The UV profile of (4.3). Its argument is the scaled Euclidean radius. -/
structure GMT20NativeUVProfile where
  /-- The smooth scalar cutoff. -/
  toFun : ℝ → ℝ
  /-- Smoothness. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- The cutoff takes values in the unit interval. -/
  range : ∀ r, 0 ≤ toFun r ∧ toFun r ≤ 1
  /-- Unit plateau. -/
  eq_one : ∀ r, r ≤ 1 → toFun r = 1
  /-- Support bound. -/
  eq_zero : ∀ r, 2 ≤ r → toFun r = 0

/-- The multiplier χ(2^(-N) |M⁻¹k|) from (4.3). -/
noncomputable def GMT20NativeUVProfile.cutoff (χUV : GMT20NativeUVProfile)
    (P : GMT20Parameters) (L : ℝ) (N : ℤ) (n : ℤ × ℤ) : ℝ :=
  χUV.toFun ((2 : ℝ) ^ (-N) * planeNorm (P.chartInv (P.modeMomentum L n)))

/-- The outer radius of the support of (4.3). -/
noncomputable def gmt20NativeUVRadius (N : ℤ) : ℝ := (2 : ℝ) ^ (N + 1)

/-- The bare potential (4.11), in the fields already rescaled by the bare
`√Z` as in (4.9). The two terms of its chirality average coincide because
the potential is even and the two bilinears commute. -/
noncomputable def gmt20NativeUVVertex (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (v : GMT20NativePotential)
    (u : ℂ) (L : ℝ) (N : ℤ) : Alg (irDim (gmt20NativeUVRadius N) L) :=
  let b := gmt20NativeUVRadius N
  let field := fun p n w => if χUV.cutoff P L N n = 0 then 0 else phiMode b L p n w
  (u / (L : ℂ) ^ 6) •
    ∑ a ∈ irModes b L, ∑ d ∈ irModes b L, ∑ k ∈ irModes b L,
      v.fourier (adaptedMode L a - adaptedMode L d) •
        (field true a 1 * field false d 1 * field true k (-1) * field false (a - d + k) (-1))

/-- Restrict the external field to the scale-zero carrier after integrating the UV band.
The two carriers use the same momentum and chirality labels. -/
noncomputable def gmt20NativeRestrictModes (b c L : ℝ) :
    Alg (irDim b L) →ₐ[ℂ] Alg (irDim c L) := by
  classical
  exact ExteriorAlgebra.map
    ((Pi.basisFun ℂ (Fin (4 * irDim b L))).constr ℂ fun i =>
      if hi : i.val < 2 * irDim b L then
        let a := (irEquiv b L).symm ⟨i.val / 2, by omega⟩
        if ha : a.1.val ∈ irModes c L then
          Pi.single (phiIdx (irEquiv c L (⟨a.1.val, ha⟩, a.2)) (i.val % 2 == 1)) 1
        else 0
      else 0)

/-- The UV covariance minus the scale-zero covariance.
Here `χUV` supplies the profile in (4.3) and `P.chi` supplies the profile in (6.6).
In units of `√Z ψ` the factor `Z` cancels in the covariance.
The difference is used eventually in `N`, when the support of the lower cutoff is
inside the plateau of the upper one. -/
noncomputable def gmt20NativeUVCovariance (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c L : ℝ) (N : ℤ) : Fin (irDim (gmt20NativeUVRadius N) L) → ℂ :=
  fun i =>
    let a := (irEquiv (gmt20NativeUVRadius N) L).symm i
    let n := a.1.val
    (L : ℂ) ^ 2 * ((χUV.cutoff P L N n - P.irCutoff c 0 (adaptedMode L n) : ℝ) : ℂ) /
      P.dispersion a.2 (P.modeMomentum L n)

/-- Integrate the UV band and restrict the external field to the scale-zero modes. -/
noncomputable def gmt20NativeUVWeight (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (L : ℝ) (N : ℤ) : Alg (irDim c L) :=
  let b := gmt20NativeUVRadius N
  gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P χUV c L N)
      (expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N))))

/-- The scale-zero reference potential after UV removal at fixed period. The limit
is taken in the coefficients of the fixed external exterior algebra. -/
noncomputable def gmt20NativeUVRestart (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (L : ℝ) : Alg (irDim c L) :=
  ∑ S : Finset (Fin (4 * irDim c L)),
    (limUnder atTop fun N : ℤ =>
      (basis _).repr (logNormalized (gmt20NativeUVWeight P χUV c v u L N)) S) • basis _ S

/-- Pre-integration field rescaling and local kinetic subtraction from (6.42)–(6.48). -/
noncomputable def gmt20NativeShellInput (P : GMT20Parameters) (c L : ℝ) (z : ℂ)
    (V : Alg (irDim c L)) : Alg (irDim c L) :=
  let kinetic := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  rescaleEven (1 + z)⁻¹ (V - kinetic)

/-- The actual reference trajectory at scale `h = -j`. Equations (6.37), (6.42)–(6.45)
and (6.52)–(6.54) remove the local kinetic term, change the field units and integrate
one absorbed chiral shell. The kinetic subtraction uses the scalar jet of (6.42).
The zero constant quadratic jet is the native chiral-symmetry convention. -/
noncomputable def gmt20NativePotential (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) : ℕ → (L : ℝ) → Alg (irDim c L)
  | 0 => gmt20NativeUVRestart P χUV c v u
  | j + 1 => fun L =>
    let V := gmt20NativePotential P χUV c v u j
    let z := P.scalarRatio (limitLocalValues c V)
    logNormalized (partialWick (P.shellCovariance c L j z)
      (expTrunc (substitute (gmt20NativeShellInput P c L z (V L)))))

/-- The scale `h = -j` field renormalization `Z_{h;R}`, with
`Z_{h-1;R} = Z_{h;R}(1+z_h)` as in (6.45). The reference trajectory is in
fields rescaled by the current field normalization, so the absolute bare `Z`
enters only this product. -/
noncomputable def gmt20NativeField (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (j : ℕ) : ℂ :=
  (P.Z : ℂ) * ∏ k ∈ Finset.range j,
    (1 + P.scalarRatio (limitLocalValues c (gmt20NativePotential P χUV c v u k)))

/-- The quartic on scale `h = -j`. The ordered monomial readout counts the four
chirality-preserving presentations in (6.38), giving the `4 ŵ₄` of (6.49).
The field rescaling at this scale contributes `(1+z_h)⁻²`. -/
noncomputable def gmt20NativeQuartic (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (j : ℕ) : ℂ :=
  let a := limitLocalValues c (gmt20NativePotential P χUV c v u j)
  a.quartic / (1 + P.scalarRatio a) ^ 2

/-- The coefficient linear in a source in the normalized logarithm. If `W` has
nonzero scalar part, the finite geometric series inverts `W`. The scalar
subtraction removes the source derivative of the vacuum normalization. -/
noncomputable def gmt20NativeLogInsertion {m : ℕ} (W dW : Alg m) : Alg m :=
  let s := scalarPart W
  let inverse := s⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), (1 - s⁻¹ • W) ^ k
  let insertion := inverse * dW
  insertion - algebraMap ℂ (Alg m) (scalarPart insertion)

/-- The bare source (4.10) with zero transfer and labels `(ω₁, ω₂)`.
The source is written in the `√Z ψ` variables, hence its coefficient is `1/Z`. -/
noncomputable def gmt20NativeUVInsertion (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (L : ℝ) (N : ℤ)
    (ω₁ ω₂ : ℤˣ) : Alg (irDim (gmt20NativeUVRadius N) L) :=
  let b := gmt20NativeUVRadius N
  (((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹) •
    ∑ n ∈ irModes b L,
      if χUV.cutoff P L N n = 0 then 0
      else phiMode b L true n ω₁ * phiMode b L false n ω₂

/-- The reference potential linear in one source (4.10), before its local
projection. It uses the UV and IR integrations of the ordinary native history. -/
noncomputable def gmt20NativeSourcePotential (P : GMT20Parameters)
    (χUV : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential) (u : ℂ)
    (ω₁ ω₂ : ℤˣ) : ℕ → (L : ℝ) → Alg (irDim c L)
  | 0 => fun L =>
    ∑ S : Finset (Fin (4 * irDim c L)),
      (limUnder atTop fun N : ℤ =>
        let weight := expTrunc (substitute (gmt20NativeUVVertex P χUV v u L N))
        let marked := weight * substitute (gmt20NativeUVInsertion P χUV L N ω₁ ω₂)
        let dW := gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
          (partialWick (gmt20NativeUVCovariance P χUV c L N) marked)
        (basis _).repr (gmt20NativeLogInsertion (gmt20NativeUVWeight P χUV c v u L N) dW) S) •
        basis _ S
  | j + 1 => fun L =>
    let V := gmt20NativePotential P χUV c v u j
    let z := P.scalarRatio (limitLocalValues c V)
    let cov := P.shellCovariance c L j z
    let weight := expTrunc (substitute (gmt20NativeShellInput P c L z (V L)))
    let marked := substitute (rescaleEven (1 + z)⁻¹
      (gmt20NativeSourcePotential P χUV c v u ω₁ ω₂ j L))
    gmt20NativeLogInsertion (partialWick cov weight) (partialWick cov (weight * marked))

/-- The raw local source coefficient in (6.159) at `h = -j`. Equal chiralities
are the density insertion and opposite chiralities are the mass insertion.
The ordered bilinear is read at the mode approaching zero. Multiplication by
`Z_{h;R}` undoes the field units of the pre-absorption potential, as in (6.49).
The endpoint of (6.159) uses this raw coefficient divided by `Z_{h-1;R}`. -/
noncomputable def gmt20NativeRawSource (P : GMT20Parameters) (χUV : GMT20NativeUVProfile)
    (c : ℝ) (v : GMT20NativePotential) (u : ℂ) (ω₁ ω₂ : ℤˣ) (j : ℕ) : ℂ := by
  classical
  exact gmt20NativeField P χUV c v u j * limUnder atTop fun L : ℝ =>
    if hn : ((0 : ℤ), (0 : ℤ)) ∈ irModes c L then
      let i := phiIdx (irEquiv c L (⟨(0, 0), hn⟩, ω₁)) true
      let k := phiIdx (irEquiv c L (⟨(0, 0), hn⟩, ω₂)) false
      (L : ℂ) ^ 2 * (if i < k then 1 else -1) *
        (basis _).repr (gmt20NativeSourcePotential P χUV c v u ω₁ ω₂ j L) {i, k}
    else 0

/-- **GMT20 §6.4.7, paragraph following (6.104).**
Fix the reference model of (4.1)–(4.12) with real chiral velocities, `Δ > 0`,
bare `Z > 0`, continuum adapted antiperiodic squares of positive period, integer
UV cutoff (4.3), and a smooth radial exponentially decaying unit-integral potential.
Fix a Gevrey-2 IR profile (6.6) of outer radius `c > 0`, with plateau of radius
`c/2`, using the radially nonincreasing profiles in the existing reference carrier.
The UV profile is smooth with its own plateau and radius from (4.3).
The small-coupling radius and bounds are chosen for this reference model independently
of the IR scale. The infrared map extends analytically to that disc, equals `u + O(u²)`
for real `u`, and its running quartic has increments bounded by `C |u|² 2^(h/2)` at `h < 0`
(the choice of exponent is p. 27 n. 9). The limiting function is the one in
the reference side of (6.104). -/
def O4GMT20QuarticLimitR1Draft : Prop :=
  ∀ (P : GMT20Parameters) (χUV : GMT20NativeUVProfile) (c : ℝ)
    (v : GMT20NativePotential), 0 < c →
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∃ infrared : ℂ → ℂ,
      AnalyticOnNhd ℂ infrared (Metric.ball 0 r) ∧
      ∀ u : ℝ, |u| < r →
        (infrared (u : ℂ)).im = 0 ∧
        ‖infrared (u : ℂ) - (u : ℂ)‖ ≤ C * |u| ^ 2 ∧
        Tendsto (gmt20NativeQuartic P χUV c v u) atTop (𝓝 (infrared (u : ℂ))) ∧
        ∀ j : ℕ, ‖gmt20NativeQuartic P χUV c v u (j + 1) -
            gmt20NativeQuartic P χUV c v u j‖ ≤
          C * |u| ^ 2 * (2 : ℝ) ^ (-((j + 1 : ℕ) : ℝ) / 2)

end TiltedIsing.Impl.Reference
