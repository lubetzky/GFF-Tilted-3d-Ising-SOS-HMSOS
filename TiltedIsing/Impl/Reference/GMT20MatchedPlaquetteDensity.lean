-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalBeta
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# GMT20 matched plaquette density: finite continuum start

Giuliani, Mastropietro and Toninelli, arXiv:1904.07526. The definitions reach the
finite-cutoff connected UV block of the ordinary potential and its linear density
insertion. The block uses (4.3), (4.7), (4.9)–(4.12), pp. 23–24, and the cutoff shape
(6.6), p. 32. The conditional passage to a fixed-scale continuum localization is
an internal obligation. No matched-density input is declared at this stage.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace TiltedIsing.Impl.Reference.GMT20Printed

open GMT20Parameters TwoBlock

/-- The smooth UV profile `χ` of (4.3), p. 23. The IR profile in (6.6) is
supplied independently by `GMT20Parameters.irCutoff`. -/
structure UVProfile where
  /-- The radial multiplier. -/
  toFun : ℝ → ℝ
  /-- Smoothness of the multiplier. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- The multiplier lies in the unit interval. -/
  range : ∀ r, toFun r ∈ Set.Icc (0 : ℝ) 1
  /-- The unit plateau. -/
  eq_one : ∀ r, r ≤ 1 → toFun r = 1
  /-- The outer support bound. -/
  eq_zero : ∀ r, 2 ≤ r → toFun r = 0

/-- The potential `v₀` in adapted positions, (4.11)–(4.12), p. 24. -/
structure Potential where
  /-- The potential before composition with the transpose of the momentum chart. -/
  toFun : ℝ × ℝ → ℝ
  /-- Smoothness of the potential. -/
  smooth : ContDiff ℝ ∞ toFun
  /-- Radial symmetry in the Euclidean norm. -/
  radial : ∀ x y, planeNorm x = planeNorm y → toFun x = toFun y
  /-- Exponential decay. -/
  decay : ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ x, |toFun x| ≤ C * Real.exp (-a * planeNorm x)
  /-- The printed unit-integral normalization. -/
  integral_eq_one : ∫ x, toFun x = 1

/-- The adapted transfer multiplier of the potential in (4.11)–(4.12), p. 24.
On the torus the potential is periodized, so its periodic Fourier coefficient
is this multiplier evaluated at an adapted transfer momentum. -/
noncomputable def Potential.fourier (v : Potential) (p : ℝ × ℝ) : ℂ :=
  ∫ x, (v.toFun x : ℂ) * Complex.exp (-Complex.I * (dot p x : ℂ))

/-- The radial support bound of `χ_N` in (4.3), p. 23. -/
noncomputable def uvRadius (N : ℤ) : ℝ := (2 : ℝ) ^ (N + 1)

/-- The cutoff in (4.3), expressed on the antiperiodic grid in adapted
coordinates as in (4.6), p. 23. -/
noncomputable def uvCutoff (χ : UVProfile) (L : ℝ) (N : ℤ) (n : ℤ × ℤ) : ℝ :=
  χ.toFun ((2 : ℝ) ^ (-N) * planeNorm (adaptedMode L n))

/-- A mode of the field in (4.7), restricted to the nonzero modes of (4.3),
p. 24. The common carrier uses the support bound for the UV profile. -/
noncomputable def uvField (χ : UVProfile) (L : ℝ) (N : ℤ) (plus : Bool)
    (n : ℤ × ℤ) (w : ℤˣ) : Alg (irDim (uvRadius N) L) :=
  if uvCutoff χ L N n = 0 then 0 else phiMode (uvRadius N) L plus n w

/-- The ordinary term of (4.9), (4.11), p. 24, in `√Z ψ` units. The two
chirality orders in (4.11) coincide by evenness of the potential and the
exchange of the two even bilinears. -/
noncomputable def bareInteraction (χ : UVProfile) (v : Potential)
    (g L : ℝ) (N : ℤ) : Alg (irDim (uvRadius N) L) :=
  ((g : ℂ) / (L : ℂ) ^ 6) •
    ∑ a ∈ irModes (uvRadius N) L, ∑ b ∈ irModes (uvRadius N) L, ∑ d ∈ irModes (uvRadius N) L,
      v.fourier (adaptedMode L a - adaptedMode L b) •
        (uvField χ L N true a 1 * uvField χ L N false b 1 *
          uvField χ L N true d (-1) * uvField χ L N false (a - b + d) (-1))

/-- The coefficient of a single density source of chirality `w` in
(4.9)–(4.10), p. 24, for the complex-linear extension to the source wave `exp(-i p · x)`.
Here `p = M(2πm/L)`. The factor `1/Z` converts the unit insertion to the
same `√Z ψ` units as the ordinary interaction. -/
noncomputable def bareDensity (P : GMT20Parameters) (χ : UVProfile) (L : ℝ) (N : ℤ)
    (w : ℤˣ) (m : ℤ × ℤ) : Alg (irDim (uvRadius N) L) :=
  (((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹) •
    ∑ n ∈ irModes (uvRadius N) L,
      uvField χ L N true n w * uvField χ L N false (n - m) w

/-- The covariance of the finite UV band above scale zero, in `√Z ψ`
units. It subtracts (6.6), p. 32, from (4.3), p. 23. The band is used
when the lower cutoff is supported inside the plateau of the upper one. -/
noncomputable def uvBandCovariance (P : GMT20Parameters) (χ : UVProfile) (c L : ℝ)
    (N : ℤ) (i : Fin (irDim (uvRadius N) L)) : ℂ :=
  let a := (irEquiv (uvRadius N) L).symm i
  let n := a.1.val
  (L : ℂ) ^ 2 * ((uvCutoff χ L N n - P.irCutoff c 0 (adaptedMode L n) : ℝ) : ℂ) /
    P.dispersion a.2 (P.modeMomentum L n)

/-- Restrict the external antiperiodic modes to the radius-`c` carrier.
The source in (4.10), p. 24, is a coefficient parameter and is not projected. -/
noncomputable def restrictExternal (b c L : ℝ) : Alg (irDim b L) →ₐ[ℂ] Alg (irDim c L) := by
  classical
  exact ExteriorAlgebra.map
    ((Pi.basisFun ℂ (Fin (4 * irDim b L))).constr ℂ fun i =>
      if hi : i.val < 2 * irDim b L then
        let a := (irEquiv b L).symm ⟨i.val / 2, by omega⟩
        if ha : a.1.val ∈ irModes c L then
          Pi.single (phiIdx (irEquiv c L (⟨a.1.val, ha⟩, a.2)) (i.val % 2 == 1)) 1
        else 0
      else 0)

/-- Both components of the finite UV Wick integral of (4.9), p. 24,
before taking the connected logarithm. The integral uses one band
covariance and one ordinary weight for all single-source coefficients. -/
noncomputable def uvWeight (P : GMT20Parameters) (χ : UVProfile) (v : Potential)
    (c g L : ℝ) (N : ℤ) :
    Alg (irDim c L) × (ℤˣ → ℤ × ℤ → Alg (irDim c L)) :=
  let integrate := (restrictExternal (uvRadius N) c L).toLinearMap ∘ₗ
    partialWick (uvBandCovariance P χ c L N)
  let weight := expTrunc (substitute (bareInteraction χ v g L N))
  (integrate weight, fun w m => integrate (weight * substitute (bareDensity P χ L N w m)))

/-- The linear variation of the vacuum-normalized logarithm at an even
weight `W` of nonzero scalar part. This is the linear-in-source part of
the connected expansion in (6.54), p. 42, with the scalar insertion removed. -/
noncomputable def logDensity {d : ℕ} (W dW : Alg d) : Alg d :=
  let s := scalarPart W
  let inv := s⁻¹ • ∑ k ∈ Finset.range (4 * d + 1), (1 - s⁻¹ • W) ^ k
  let insertion := inv * dW
  insertion - algebraMap ℂ (Alg d) (scalarPart insertion)

/-- The two parts of the finite-cutoff effective potential at the bottom
of the UV band. The scalar guard precedes the ordinary logarithm and
its linear variation. This is the finite UV construction of BFM09 §3.2
as referenced in GMT20 §4, before any UV, volume or momentum limit. -/
def FiniteUVBlock (P : GMT20Parameters) (χ : UVProfile) (v : Potential)
    (c g L : ℝ) (N : ℤ) (V : Alg (irDim c L))
    (S : ℤˣ → ℤ × ℤ → Alg (irDim c L)) : Prop :=
  let W := uvWeight P χ v c g L N
  0 < L ∧ 0 < c ∧ c ≤ (2 : ℝ) ^ N ∧ scalarPart W.1 ≠ 0 ∧
    V = logNormalized W.1 ∧ ∀ w m, S w m = logDensity W.1 (W.2 w m)

end TiltedIsing.Impl.Reference.GMT20Printed
