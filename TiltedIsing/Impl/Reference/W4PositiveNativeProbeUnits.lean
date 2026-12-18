-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeLagRows
public import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
public import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import Mathlib.Tactic

/-! # Native probe units for the depth-one marked comparison -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem nativeSourceUnitAtomAmplitude_mul_seedPhysicalFactor
    (G : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) :
    nativeSourceUnitAtomAmplitude G g j * (packet7C3SeedPhysicalFactor G 2 : ℂ) =
      nativeDivisor G g j := by
  let r := packet7InitialRadius G / 2
  have hr : r ≠ 0 := (packet7C3PositionScale_pos G).ne'
  have hdisc := (packet7C3Parameters G).sqrtDisc_pos.ne'
  rw [packet7C3SeedPhysicalFactor_two, nativeSourceUnitAtomAmplitude]
  have hrCast : (r : ℂ) = (packet7InitialRadius G : ℂ) / 2 := by
    simp only [r, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [← hrCast]
  change nativeDivisor G g j * (↑((r ^ 3 * (packet7C3Parameters G).sqrtDisc)⁻¹ : ℝ)) *
      (r : ℂ)^2 * (↑(r * (packet7C3Parameters G).sqrtDisc) : ℂ) = _
  simp only [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_pow]
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hdiscC : ((packet7C3Parameters G).sqrtDisc : ℂ) ≠ 0 := by exact_mod_cast hdisc
  field_simp

/-- A depth-one calibrated column limit in marked atom units gives the
raw positive-chirality probe limit in the physical two-field units. -/
theorem packet7W4_positiveNativeProbe_tendsto_of_calibratedColumn
    (G : AdaptedInfraredCutoffData) (g : ℂ) {t : ℂ}
    (hcal : packet7C3ComplexOutgoingDensity G g 0 1 ≠ 0)
    (hdiv : nativeDivisor G g 1 ≠ 0)
    (hlim : Tendsto (fun L : ℝ =>
      nativeOutgoingProbe G g 1 L 1
        (nativeReceivingTransfer G g L 0 (nativeCalibratedInsertion G g 1 L 0)))
      atTop (𝓝 (t / nativeSourceUnitAtomAmplitude G g 1))) :
    Tendsto (fun L : ℝ => nativeSourceProbe (packet7InitialRadius G) L (0, 0) 1 1
      (gmt20NativeSourcePotential (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g 1 1 1 L)) atTop
      (𝓝 ((packet7C3ComplexOutgoingDensity G g 0 1 *
        (packet7C3SeedPhysicalFactor G 2 : ℂ)) * t)) := by
  let b := packet7C3ComplexOutgoingDensity G g 0 1
  let d := nativeDivisor G g 1
  let a := nativeSourceUnitAtomAmplitude G g 1
  let f := (packet7C3SeedPhysicalFactor G 2 : ℂ)
  have haf : a * f = d := nativeSourceUnitAtomAmplitude_mul_seedPhysicalFactor G g 1
  have ha : a ≠ 0 := by
    intro ha
    exact hdiv (haf.symm.trans (by simp [ha]))
  have hvalue : (b * d) * (t / a) = (b * f) * t := by
    rw [← haf]
    field_simp
  have h := hlim.const_mul (b * d)
  rw [hvalue] at h
  refine h.congr fun L => ?_
  have hstep : nativeCalibratedInsertion G g 1 L 1 =
      nativeReceivingTransfer G g L 0 (nativeCalibratedInsertion G g 1 L 0) := by
    dsimp only [nativeCalibratedInsertion, nativeReceivingTransfer]
    rw [nativeSourcePotential_succ_eq_transfer, map_smul]
  rw [← hstep]
  simp only [nativeOutgoingProbe, nativeCalibratedInsertion, LinearMap.smul_apply, map_smul,
    smul_eq_mul]
  let p := nativeSourceProbe (packet7InitialRadius G) L (0, 0) 1 1
    (gmt20NativeSourcePotential (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) packet7Gaussian g 1 1 1 L)
  change (b * d) * (b⁻¹ * (d⁻¹ * p)) = p
  calc
    _ = (d * d⁻¹) * (b * b⁻¹) * p := by ring
    _ = p := by
      have hd : d * d⁻¹ = 1 := mul_inv_cancel₀ (show d ≠ 0 from hdiv)
      have hb : b * b⁻¹ = 1 := mul_inv_cancel₀ (show b ≠ 0 from hcal)
      rw [hd, hb, one_mul, one_mul]

end TiltedIsing.Impl.Reference.Packet7R1
