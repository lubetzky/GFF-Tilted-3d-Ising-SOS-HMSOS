-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3TestedDensity
import TiltedIsing.Impl.Reference.GMT17PureLocalNilpotent
import Mathlib.Tactic

/-! # The signed two-density coefficients of the absorbed C.3 recursion

The two point insertions have independent labels. Their mixed scalar coefficient
is recorded before removing the scalar part of the effective action. The ordinary
action and the kinetic ratios are exactly those of the native restart.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- The ordinary, two linear and mixed coefficients of a weight with two
independent square-zero source labels. -/
structure Packet7C3MarkedWeight (m : ℕ) where
  /-- The ordinary weight. -/
  ordinary : Alg m
  /-- Coefficient of the insertion at the first point. -/
  left : Alg m
  /-- Coefficient of the insertion at the second point. -/
  right : Alg m
  /-- Coefficient of the product of the two labels. -/
  mixed : Alg m

/-- The signed mixed coefficient of the logarithm of the weight, including
its scalar part. The geometric inverse is exact when the ordinary vacuum
coefficient is nonzero. -/
noncomputable def Packet7C3MarkedWeight.mixedLog {m : ℕ} (W : Packet7C3MarkedWeight m) :
    Alg m :=
  let s := scalarPart W.ordinary
  let I := s⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), (1 - s⁻¹ • W.ordinary) ^ k
  I * W.mixed - (I * W.left) * (I * W.right)

/-- The mixed scalar readout is the signed connected coefficient of the
two labelled insertions. -/
theorem Packet7C3MarkedWeight.scalarPart_mixedLog {m : ℕ} (W : Packet7C3MarkedWeight m)
    (hW : scalarPart W.ordinary ≠ 0) :
    scalarPart W.mixedLog =
      scalarPart W.mixed / scalarPart W.ordinary -
        (scalarPart W.left / scalarPart W.ordinary) *
          (scalarPart W.right / scalarPart W.ordinary) := by
  let t := 1 - (scalarPart W.ordinary)⁻¹ • W.ordinary
  have ht : scalarPart t = 0 := by
    simp [t, scalarPart_one, hW]
  have hs : scalarPart (∑ k ∈ Finset.range (4 * m + 1), t ^ k) = 1 := by
    rw [map_sum, Finset.sum_eq_single 0]
    · simp [scalarPart_one]
    · intro k _ hk
      rw [scalarPart_pow, ht, zero_pow hk]
    · simp
  unfold mixedLog
  change scalarPart
    (((scalarPart W.ordinary)⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), t ^ k) * W.mixed -
      (((scalarPart W.ordinary)⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), t ^ k) * W.left) *
      (((scalarPart W.ordinary)⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), t ^ k) * W.right)) = _
  simp only [map_sub, scalarPart_mul, map_smul, hs, smul_eq_mul, mul_one, div_eq_mul_inv]
  ring

/-- The positive-degree source coefficients of the normalized logarithm. -/
noncomputable def Packet7C3MarkedWeight.normalizedMarks {m : ℕ}
    (W : Packet7C3MarkedWeight m) : Alg m × Alg m × Alg m :=
  ⟨gmt20NativeLogInsertion W.ordinary W.left, gmt20NativeLogInsertion W.ordinary W.right,
    W.mixedLog - algebraMap ℂ (Alg m) (scalarPart W.mixedLog)⟩

/-- The finite UV endpoint with the same ordered point fields as the GMT20 separated-point input.
The ordinary weight is the native UV weight on the retained carrier. -/
noncomputable def packet7C3UVMarkedWeight (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ)
    (w : ℤˣ) (x : ℝ × ℝ) : Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let b := gmt20NativeUVRadius N
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let ρ (y : ℝ × ℝ) := substitute
    (packet7C3PointField G L N true w y * packet7C3PointField G L N false w y)
  let integrate := fun A => gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) A)
  ⟨gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N,
    integrate (U * ρ x), integrate (U * ρ 0), integrate (U * ρ x * ρ 0)⟩

/-- The signed UV scalar coefficient before taking either cutoff limit. -/
noncomputable def packet7C3UVScalar (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ)
    (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  scalarPart (packet7C3UVMarkedWeight G g L N w x).mixedLog

private theorem uvScalar_restrictModes (b c L : ℝ) (A : Alg (irDim b L)) :
    scalarPart (gmt20NativeRestrictModes b c L A) = scalarPart A := by
  have h : (ExteriorAlgebra.algebraMapInv : Alg (irDim c L) →ₐ[ℂ] ℂ).comp
      (gmt20NativeRestrictModes b c L) = ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro x
    unfold gmt20NativeRestrictModes
    simp [ExteriorAlgebra.algebraMapInv]
  simp only [scalarPart_apply, ← AlgHom.comp_apply, h]

/-- At the UV start the retained-field restriction preserves the signed
mixed scalar of the UV band. -/
theorem packet7C3UVScalar_eq_bandDensity_zero_of_nonzero
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ)
    (h : scalarPart (packet7C3UVMarkedWeight G g L N w x).ordinary ≠ 0) :
    packet7C3UVScalar G g L N w x = packet7C3BandDensity G g L N 0 w x := by
  rw [packet7C3UVScalar, Packet7C3MarkedWeight.scalarPart_mixedLog _ h]
  simp only [packet7C3UVMarkedWeight, gmt20NativeUVWeight, uvScalar_restrictModes,
    packet7C3BandDensity, pow_zero, div_one]

/-- Take the fixed-period UV limit in the coordinates of the retained
exterior algebra, using the same prescription as the ordinary restart. -/
noncomputable def packet7C3UVMarkLimit {m : ℕ} (A : ℤ → Alg m) : Alg m :=
  ∑ S : Finset (Fin (4 * m)),
    (limUnder atTop fun N : ℤ => (basis m).coord S (A N)) • basis m S

/-- The signed marked weight obtained by integrating one covariance in the
given fields. The term linear in both labels in the exponential is the mixed
action plus the ordered product of the two linear actions. -/
noncomputable def packet7C3IntegrateMarks {m : ℕ} (cov : Fin m → ℂ) (V : Alg m)
    (A : Alg m × Alg m × Alg m) : Packet7C3MarkedWeight m :=
  let W := expTrunc (substitute V)
  let left := substitute A.1
  let right := substitute A.2.1
  ⟨partialWick cov W, partialWick cov (W * left), partialWick cov (W * right),
    partialWick cov (W * (substitute A.2.2 + left * right))⟩

/-- The source-free native action with the selected chart, cutoff and coupling. -/
noncomputable def packet7C3Ordinary (G : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (L : ℝ) :
    Alg (irDim (packet7InitialRadius G) L) :=
  gmt20NativePotential (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) packet7Gaussian g j L

/-- The kinetic jet moved into the Gaussian at the next step of the actual
source-free native history. -/
noncomputable def packet7C3KineticRatio (G : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) : ℂ :=
  (packet7C3Parameters G).scalarRatio
    (limitLocalValues (packet7InitialRadius G) (packet7C3Ordinary G g j))

/-- One absorbed step, in the new normalized fields, with the kinetic
subtraction and dressed shell of the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The Gaussian vacuum factor
has no source labels. -/
noncomputable def packet7C3AbsorbedWeight (G : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)) :
    Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let z := packet7C3KineticRatio G g j
  let rescale := rescaleEven (m := irDim c L) (1 + z)⁻¹
  packet7C3IntegrateMarks (P.shellCovariance c L j z)
    (gmt20NativeShellInput P c L z (packet7C3Ordinary G g j L))
    ⟨rescale A.1, rescale A.2.1, rescale A.2.2⟩

/-- Projecting the ordinary part of the marked step gives the next native
ordinary potential. -/
theorem packet7C3AbsorbedWeight_ordinary (G : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)) :
    logNormalized (packet7C3AbsorbedWeight G g L j A).ordinary =
      packet7C3Ordinary G g (j + 1) L := by
  rw [packet7C3Ordinary, gmt20NativePotential]
  rfl

/-- The three nonconstant source coefficients of the native action after
the UV band and `j` dressed IR shells. -/
noncomputable def packet7C3AbsorbedMarks (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (w : ℤˣ) (x : ℝ × ℝ) :
    ℕ → Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)
  | 0 =>
    let marks := fun N => (packet7C3UVMarkedWeight G g L N w x).normalizedMarks
    ⟨packet7C3UVMarkLimit (fun N => (marks N).1),
      packet7C3UVMarkLimit (fun N => (marks N).2.1),
      packet7C3UVMarkLimit (fun N => (marks N).2.2)⟩
  | j + 1 => (packet7C3AbsorbedWeight G g L j
    (packet7C3AbsorbedMarks G g L w x j)).normalizedMarks

/-- The signed mixed scalar increment from the dressed IR shell at depth `j`. -/
noncomputable def packet7C3AbsorbedScalar (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (j : ℕ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  scalarPart (packet7C3AbsorbedWeight G g L j (packet7C3AbsorbedMarks G g L w x j)).mixedLog

/-- The absorbed covariance in the new fields splits into the dressed shell
and the next retained covariance. The previous cutoff is on its unit
plateau wherever the next cutoff is nonzero. -/
theorem packet7C3AbsorbedShell_add_retained (P : GMT20Parameters) (c : ℝ) (j : ℕ)
    (z : ℂ) (q : ℝ × ℝ) (hz : 1 + z ≠ 0) :
    P.absorbedShell c j z q + (P.irCutoff c (j + 1) q : ℂ) =
      (P.irCutoff c j q : ℂ) * (1 + z) / (1 + z * (P.irCutoff c j q : ℂ)) := by
  by_cases hn : P.irCutoff c (j + 1) q = 0
  · simp [GMT20Parameters.absorbedShell, GMT20Parameters.irShell, hn]
  have hp : P.irCutoff c j q = 1 := by
    unfold GMT20Parameters.irCutoff GMT20Parameters.irProfile at *
    apply P.chi.eq_one
    have harg : 2 * ((2 : ℝ) ^ (j + 1) * planeNorm q) / c =
        2 * (2 * ((2 : ℝ) ^ j * planeNorm q) / c) := by
      rw [pow_succ]
      simp only [div_eq_mul_inv]
      ring
    rw [harg] at hn
    by_contra! h
    exact hn (P.chi.eq_zero _ (by linarith))
  have hs : P.irShell c j q = 1 - P.irCutoff c (j + 1) q := by
    rw [GMT20Parameters.irShell, hp]
  simp only [GMT20Parameters.absorbedShell, hp, hs, Complex.ofReal_one,
    Complex.ofReal_sub, mul_one, mul_div_cancel_right₀ _ hz, sub_add_cancel]

/-- The retained covariance after `j` dressed shells in the current field
units. On its support the previous cumulative cutoff is one, so the
previous absorption and change of field units leave this covariance. -/
noncomputable def packet7C3RetainedCovariance (G : AdaptedInfraredCutoffData)
    (L : ℝ) (j : ℕ) (i : Fin (irDim (packet7InitialRadius G) L)) : ℂ :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let a := (irEquiv c L).symm i
  (L : ℂ)^2 * (P.irCutoff c j (adaptedMode L a.1.val) : ℂ) /
    P.dispersion a.2 (P.modeMomentum L a.1.val)

/-- The weight after integrating all modes retained at a stop, in the fields
of that stop. This uses the source coefficients of the very same recursion. -/
noncomputable def packet7C3TerminalWeight (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (j : ℕ) (w : ℤˣ) (x : ℝ × ℝ) : Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) :=
  packet7C3IntegrateMarks (packet7C3RetainedCovariance G L j) (packet7C3Ordinary G g j L)
    (packet7C3AbsorbedMarks G g L w x j)

/-- The terminal mixed scalar of the actual stopped fields. -/
noncomputable def packet7C3TerminalScalar (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (j : ℕ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  scalarPart (packet7C3TerminalWeight G g L j w x).mixedLog

end TiltedIsing.Impl.Reference
