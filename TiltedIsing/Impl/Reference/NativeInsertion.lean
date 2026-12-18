-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeField
import Mathlib.Algebra.Algebra.Bilinear

/-! # The signed one-source transfer before cutoff and volume limits -/

public section

open Filter

namespace TiltedIsing.Impl.Reference.Packet7R1

open GMT20Parameters TwoBlock

/-- A dyadic change of adapted momentum moves the retained profile by one shell. -/
theorem irCutoff_halve (P : GMT20Parameters) (c : ℝ) (j : ℕ) (q : ℝ × ℝ) :
    P.irCutoff c (j + 1) (q.1 / 2, q.2 / 2) = P.irCutoff c j q := by
  have hnorm : planeNorm (q.1 / 2, q.2 / 2) = planeNorm q / 2 := by
    unfold planeNorm
    change Real.sqrt ((q.1 / 2) ^ 2 + (q.2 / 2) ^ 2) = _
    rw [show (q.1 / 2) ^ 2 + (q.2 / 2) ^ 2 = (q.1 ^ 2 + q.2 ^ 2) / 4 by ring,
      Real.sqrt_div (by positivity)]
    norm_num
  rw [irCutoff, irCutoff, hnorm, pow_succ]
  congr 1
  ring

/-- At a common ratio the complete absorbed shell profile aligns under the
same dilation, including its dressing denominator. -/
theorem absorbedShell_halve (P : GMT20Parameters) (c : ℝ) (j : ℕ) (z : ℂ)
    (q : ℝ × ℝ) :
    P.absorbedShell c (j + 1) z (q.1 / 2, q.2 / 2) = P.absorbedShell c j z q := by
  simp only [absorbedShell, irShell, irCutoff_halve]

/-- The native continuum multiplier at equal ratios scales as a line of
dimension minus one. -/
theorem shellLine_halve (P : GMT20Parameters) (c : ℝ) (j : ℕ) (z : ℂ) (w : ℤˣ)
    (q : ℝ × ℝ) :
    P.absorbedShell c (j + 1) z (q.1 / 2, q.2 / 2) /
        P.dispersion w (P.chart (q.1 / 2, q.2 / 2)) =
      2 * (P.absorbedShell c j z q / P.dispersion w (P.chart q)) := by
  have hsymbol : P.dispersion w (P.chart (q.1 / 2, q.2 / 2)) =
      P.dispersion w (P.chart q) / 2 := by
    simp only [dispersion_chart, Complex.ofReal_div, Complex.ofReal_ofNat]
    ring
  rw [absorbedShell_halve, hsymbol, div_div_eq_mul_div]
  ring

/-- At a fixed ordinary weight, the source derivative of the vacuum-normalized
logarithm is a linear map. It retains the scalar subtraction. -/
@[expose] noncomputable def logInsertionLinear {m : ℕ} (W : Alg m) : Alg m →ₗ[ℂ] Alg m :=
  let s := scalarPart W
  let inverse := s⁻¹ • ∑ k ∈ Finset.range (4 * m + 1), (1 - s⁻¹ • W) ^ k
  (LinearMap.id - (Algebra.linearMap ℂ (Alg m)).comp scalarPart).comp
    (LinearMap.mulLeft ℂ inverse)

theorem logInsertionLinear_apply {m : ℕ} (W dW : Alg m) :
    logInsertionLinear W dW = gmt20NativeLogInsertion W dW := rfl

/-- The finite-volume signed one-source transfer on the ordinary native
trajectory. The ordinary weight is fixed independently of the input
insertion. -/
@[expose] noncomputable def nativeSourceTransfer
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (g : ℂ) (j : ℕ) (L : ℝ) : Alg (irDim c L) →ₗ[ℂ] Alg (irDim c L) :=
  let V := gmt20NativePotential P χ c v g j
  let z := P.scalarRatio (limitLocalValues c V)
  let wick := partialWick (P.shellCovariance c L j z)
  let weight := expTrunc (substitute (gmt20NativeShellInput P c L z (V L)))
  (logInsertionLinear (wick weight)).comp
    (wick.comp ((LinearMap.mulLeft ℂ weight).comp
      (substitute.toLinearMap.comp (rescaleEven (1 + z)⁻¹))))

/-- The transfer applies to the actual finite-volume source insertion on
the very same ordinary run. -/
theorem nativeSourcePotential_succ_eq_transfer
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (g : ℂ) (w₁ w₂ : ℤˣ) (j : ℕ) (L : ℝ) :
    gmt20NativeSourcePotential P χ c v g w₁ w₂ (j + 1) L =
      nativeSourceTransfer P χ c v g j L (gmt20NativeSourcePotential P χ c v g w₁ w₂ j L) := by
  simp only [gmt20NativeSourcePotential, nativeSourceTransfer, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, AlgHom.toLinearMap_apply, logInsertionLinear_apply]

/-- The exact signed split for replacing one finite-volume source transfer.
Both transfer differences are taken before a coefficient norm. -/
theorem sourceTransfer_sub_apply {m : ℕ} (T U : Alg m →ₗ[ℂ] Alg m) (S R : Alg m) :
    T S - U R = (T - U) R + T (S - R) := by
  simp only [LinearMap.sub_apply, map_sub]
  abel

/-- The oriented bilinear read at a mesh mode, with its exterior-order sign
and the volume factor from the native raw density. -/
@[expose] noncomputable def nativeSourceProbe (c L : ℝ) (n : ℤ × ℤ) (w₁ w₂ : ℤˣ) :
    Alg (irDim c L) →ₗ[ℂ] ℂ := by
  classical
  exact if hn : n ∈ irModes c L then
    let i := phiIdx (irEquiv c L (⟨n, hn⟩, w₁)) true
    let k := phiIdx (irEquiv c L (⟨n, hn⟩, w₂)) false
    ((L : ℂ) ^ 2 * (if i < k then 1 else -1)) • (basis _).coord {i, k}
  else 0

/-- The observed source transfer is projected before the large-volume limit,
which is in incoming field units. -/
theorem nativeRawSource_eq_field_mul_probe_limit
    (P : GMT20Parameters) (χ : GMT20NativeUVProfile) (c : ℝ) (v : GMT20NativePotential)
    (g : ℂ) (w₁ w₂ : ℤˣ) (j : ℕ) :
    gmt20NativeRawSource P χ c v g w₁ w₂ j =
      gmt20NativeField P χ c v g j * limUnder atTop (fun L : ℝ =>
        nativeSourceProbe c L (0, 0) w₁ w₂ (gmt20NativeSourcePotential P χ c v g w₁ w₂ j L)) := by
  classical
  unfold gmt20NativeRawSource
  congr 1
  apply congrArg (limUnder (atTop : Filter ℝ))
  funext L
  unfold nativeSourceProbe
  split <;> simp only [LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply,
    LinearMap.zero_apply]

/-- Split an observed transfer into the incoming local coefficient and the
signed remainder. This identity precedes the continuum local-jet limit;
the outgoing probe and the transfer both act on the same signed input. -/
theorem observedSourceTransfer_split {m : ℕ} (T : Alg m →ₗ[ℂ] Alg m)
    (probe : Alg m →ₗ[ℂ] ℂ) (unit S : Alg m) :
    probe (T S) = probe S * probe (T unit) +
      probe (T (S - (probe S) • unit)) := by
  simp only [map_sub, map_smul, smul_eq_mul]
  abel

/-- Cancel the incoming field factor exactly once in the outgoing
density. This keeps the readout on the unmodified native run. -/
theorem nativeOutgoingDensity_eq_probe_divisor
    (D : TiltedIsing.Impl.RG.AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (w : ℤˣ)
    (hfield : packet7C3Field D g j ≠ 0) :
    packet7C3OutgoingDensity D g j w =
      (limUnder atTop (fun L : ℝ =>
        nativeSourceProbe (packet7InitialRadius D) L (0, 0) w w
          (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
            (packet7InitialRadius D) packet7Gaussian g w w j L))) / nativeDivisor D g j := by
  rw [packet7C3OutgoingDensity, packet7C3RawDensity, nativeRawSource_eq_field_mul_probe_limit,
    nativeField_succ]
  exact mul_div_mul_left _ _ hfield

end TiltedIsing.Impl.Reference.Packet7R1
