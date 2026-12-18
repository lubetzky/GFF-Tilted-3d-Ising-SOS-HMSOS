-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInput
public import TiltedIsing.Impl.Reference.C3WardLabelledWeight
import TiltedIsing.Impl.RG.ReferenceTerminalTailAdapted
import Mathlib.Tactic

/-! # Physical plane waves on the finite native UV carrier -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- A plane wave reads the Ward density at its exact periodic
transfer. Both the ultraviolet masks and the ordered plus-minus
generator product are retained. -/
theorem packet9UV_planeWaveInsertion_eq_densityMode
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L) (N : ℤ)
    (w : ℤˣ) (n : ℤ × ℤ) :
    gmt20NativeProfileInsertion (packet7C3Parameters D) packet7C3UVProfile L N
      (packet8UVPlaneWave L w (packet8UVTransfer D L n)) =
      ((L : ℂ)^2 / ((packet7C3Parameters D).Z : ℂ)) •
        packet7C3WardDensityMode D L N w n := by
  classical
  let P := packet7C3Parameters D
  let b := gmt20NativeUVRadius N
  let χ := packet7C3UVProfile.cutoff P L N
  let A := irModes b L
  let φ p a v := phiMode b L p a v
  let M p a v := if χ a = 0 then 0 else φ p a v
  let ℓ : ℂ := L
  let z : ℂ := P.Z
  have htransfer (a d : ℤ × ℤ) :
      P.modeMomentum L d - P.modeMomentum L a = packet8UVTransfer D L n ↔ d - a = n := by
    change P.modeMomentum L d - P.modeMomentum L a = packet8UVTransfer D L n ↔ _
    rw [show P.modeMomentum L d - P.modeMomentum L a = packet8UVTransfer D L (d-a) from
      packet9_modeMomentum_sub P L a d]
    constructor
    · intro h
      have hpair := congrArg P.chartInv h
      change P.chartInv (P.chart _) = P.chartInv (P.chart _) at hpair
      simp only [chartInv_chart] at hpair
      have hscale : 2 * Real.pi / L ≠ 0 := by positivity
      exact Prod.ext
        (by exact_mod_cast mul_left_cancel₀ hscale (congrArg Prod.fst hpair))
        (by exact_mod_cast mul_left_cancel₀ hscale (congrArg Prod.snd hpair))
    · exact congrArg _
  change (z * ℓ^4)⁻¹ •
    (∑ a ∈ A, ∑ d ∈ A, ∑ v : ℤˣ,
      (if v = w ∧ P.modeMomentum L d - P.modeMomentum L a = packet8UVTransfer D L n
        then ℓ^2 else 0) • (M true a v * M false d v)) =
    (ℓ^2 / z) • (ℓ^4)⁻¹ •
      (∑ a ∈ A, ∑ d ∈ A,
        if d-a = n ∧ χ a ≠ 0 ∧ χ d ≠ 0 then φ true a w * φ false d w else 0)
  simp_rw [htransfer, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w)]
  · by_cases h : d-a = n <;> by_cases ha : χ a = 0 <;> by_cases hd : χ d = 0 <;>
      simp [M, h, ha, hd, smul_smul, mul_inv_rev, div_eq_mul_inv, mul_comm, mul_left_comm]
  · intro v _ hv
    simp [hv]

end TiltedIsing.Impl.RG.Weak51
