-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVPhysicalPlaneWave
public import TiltedIsing.Impl.Reference.NativeLagRows
import Mathlib.Tactic

/-! # Ultraviolet normalization of the labelled first source -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter Finset TiltedIsing.Impl.Grassmann TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock
open scoped Topology

/-- A single constant-profile chirality is exactly the zero-transfer bare
insertion used to normalize the selected one-source density. -/
theorem packet8_nativeUVPlaneWave_zero_eq_bareInsertion
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ) (w : ℤˣ) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
      (packet8UVPlaneWave L w (packet8UVTransfer D L 0)) =
    gmt20NativeUVInsertion (packet7C3Parameters D) packet7C3UVProfile L N w w := by
  classical
  rw [packet9UV_planeWaveInsertion_eq_densityMode D hL]
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let χ := packet7C3UVProfile.cutoff P L N
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hZ : (P.Z : ℂ) ≠ 0 := by exact_mod_cast P.Z_pos.ne'
  unfold packet7C3WardDensityMode gmt20NativeUVInsertion
  simp only [smul_smul, sub_eq_zero]
  refine congrArg₂ (fun (a : ℂ) (X : Alg (irDim b L)) => a • X) ?_ ?_
  · change (L : ℂ) ^ 2 / P.Z * ((L : ℂ) ^ 4)⁻¹ = ((P.Z : ℂ) * (L : ℂ) ^ 2)⁻¹
    field_simp
  · apply sum_congr rfl
    intro a ha
    rw [sum_eq_single_of_mem a ha]
    · by_cases hχ : χ a = 0 <;> simp [P, b, χ, hχ]
    · intro d _ hd
      simp [hd]

/-- The finite-cutoff first exterior insertion uses the actual plane-wave
profile, vacuum normalization and the selected bare density calibration. -/
@[expose] noncomputable def nativeUVCalibratedTransferInsertion
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ) (N : ℤ)
    (n : ℤ × ℤ) : Alg (irDim (packet7InitialRadius D) L) :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let J := gmt20NativeProfileInsertion P packet7C3UVProfile L N
    (packet8UVPlaneWave L w (packet8UVTransfer D L n))
  let dW := gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) (U * substitute J))
  (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ •
    gmt20NativeLogInsertion (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N) dW

/-- Coordinatewise removal of the UV cutoff ties the zero member of the
transfer family to the normalized first label of the mixed recurrence. -/
theorem nativeUVCalibratedTransferInsertion_zero_eq_of_coordinate_limits
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) {L : ℝ} (hL : 0 < L)
    (hcal : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0)
    (X : Alg (irDim (packet7InitialRadius D) L))
    (hX : ∀ S, Tendsto
      (fun N => (basis _).repr (nativeUVCalibratedTransferInsertion D g w L N 0) S)
      atTop (𝓝 ((basis _).repr X S))) :
    X = nativeCalibratedInsertion D g w L 0 := by
  classical
  let ρ := packet7C3ComplexOutgoingDensity D g 0 w
  have hρ : ρ ≠ 0 := hcal
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let A (N : ℤ) := gmt20NativeLogInsertion
    (gmt20NativeUVWeight P packet7C3UVProfile c packet7Gaussian g L N)
    (gmt20NativeRestrictModes (gmt20NativeUVRadius N) c L
      (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N)
        (expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N)) *
          substitute (gmt20NativeUVInsertion P packet7C3UVProfile L N w w))))
  have heq (N : ℤ) : nativeUVCalibratedTransferInsertion D g w L N 0 = ρ⁻¹ • A N := by
    simp only [nativeUVCalibratedTransferInsertion, packet8_nativeUVPlaneWave_zero_eq_bareInsertion D hL]
    rfl
  have hlim (S) : Tendsto (fun N => (basis _).repr (A N) S)
      atTop (𝓝 ((basis _).repr (ρ • X) S)) := by
    have h := (tendsto_const_nhds (x := ρ)).mul (hX S)
    simpa only [heq, map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hρ, one_mul] using h
  have hSeed : gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w 0 L =
      ρ • X := by
    change ∑ S, (limUnder atTop fun N => (basis _).repr (A N) S) • basis _ S = ρ • X
    simp_rw [fun S => (hlim S).limUnder_eq]
    exact (basis _).sum_repr _
  change X = ρ⁻¹ • gmt20NativeSourcePotential P packet7C3UVProfile c packet7Gaussian g w w 0 L
  rw [hSeed, smul_smul, inv_mul_cancel₀ hρ, one_smul]

end TiltedIsing.Impl.Reference.Packet7R1
