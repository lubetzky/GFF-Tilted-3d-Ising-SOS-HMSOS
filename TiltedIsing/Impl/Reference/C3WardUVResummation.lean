-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardSinglePolarization
import all TiltedIsing.Impl.Reference.C3WardUVPartition
import all TiltedIsing.Impl.Reference.C3AnnularNativeResummation
import all TiltedIsing.Impl.Reference.C3AnnularLogResummation

/-! # Evaluation of the two-label native UV logarithm -/

public section

open MvPowerSeries

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

attribute [local instance] markedFinite markedNormedRing markedComplete
attribute [local instance] resummationNormedAlgebra resummationAddGroup resummationContinuousSMul

/-- The full mixed formal coefficient reads the signed native cumulant
of the actual two-source UV partition, including the empty field word. -/
theorem packet7C3WardUVPartition_mixed_coord
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (r : ℕ) :
    let Z := packet7C3WardUVPartition G g L N ω a
    let S := referenceUV_formalSourceLog Z
    let R := packet7C3UVMarkedReadout G L N
    (basis _).coord u (R (PowerSeries.coeff r
      (referenceUV_couplingRestriction (pderiv (some 0) (pderiv (some 1) S))))) =
      packet7C3WardUVOrder G g L N r ω a u := by
  intro Z S R
  rw [referenceUV_coeff_restrictedTwoSourceDerivative S (by decide : (0 : Fin 2) ≠ 1)]
  let C := Matrix.diagonal (gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
    (packet7InitialRadius G) L N)
  let index : Option (Fin 2) →₀ ℕ :=
    Finsupp.single none r + Finsupp.single (some 0) 1 + Finsupp.single (some 1) 1
  have h := packet7C3_exponentialPartition_log_twoMarks_eq_cumulant C
    (packet7C3UVMarkedSplit _) (packet7C3_parityMap_markedSplit _)
    (packet7C3WardUVEvenInsertions G g L N ω a) r
  change (coeff index S).val = _ at h
  simp_rw [show ∀ i : Fin (r+2),
    packet7C3UVMarkedSplit _ (Fin.addCases (fun _ : Fin r => packet7C3WardUVEvenInsertions G g L N ω a none)
      (fun j : Fin 2 => packet7C3WardUVEvenInsertions G g L N ω a (some j)) i) =
    splitAlg (substitute (Fin.addCases
      (fun _ : Fin r => packet7C3WardUVInsertions G g L N ω a none)
      (fun j : Fin 2 => packet7C3WardUVInsertions G g L N ω a (some j)) i)) from
    fun i => Fin.addCases
      (fun j => by simp only [Fin.addCases_left, wardMarkedSplit_evenInsertions])
      (fun j => by simp only [Fin.addCases_right, wardMarkedSplit_evenInsertions]) i] at h
  let Q := ((basis _).coord u).comp
    ((gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).comp phiEmbed).toLinearMap
  change Q (coeff index S).val = _
  rw [h, map_smul, smul_eq_mul]
  rfl

/-- The two independently differentiated Ward series evaluate to the
actual finite mixed logarithm under absolute summability. The second
identity uses all retained coordinates, including the scalar readout. -/
theorem packet7C3WardUVWeight_mixedLog_hasSum_of_summable
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (N : ℤ)
    (ω : Fin 2 → ℤˣ) (a : Fin 2 → (ℤ × ℤ) → ℂ) :
    let Z := packet7C3WardUVPartition G g L N ω a
    let R := packet7C3UVMarkedReadout G L N
    let W := packet7C3WardUVWeight G g L N (ω 0) (ω 1) (a 0) (a 1)
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    scalarPart W.ordinary ≠ 0 →
    (∀ i, Summable fun r => ‖PowerSeries.coeff r (read (D i S))‖) →
    (Summable fun r => ‖PowerSeries.coeff r (read (D 0 (D 1 S)))‖) →
    ∀ u, HasSum (fun r => packet7C3WardUVOrder G g L N r ω a u) ((basis _).coord u W.mixedLog) := by
  intro Z R W read D S hW h₁ h₁₂ u
  obtain ⟨hn, hZ₀, hZ₁, hZ₂, hZ₁₂⟩ := packet7C3WardUVPartition_eval G g L N ω a
  have hsum := W.mixedLog_eq_tsum_of_summable R.toRingHom Z
    (packet7C3WardUVPartition_constant G g L N ω a) hW
    (by
      intro U hU
      change U ∈ ({read Z, read (D 0 S), read (D 1 S), read (D 0 (D 1 S))} :
        Set (PowerSeries (Alg _))) at hU
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU
      obtain rfl | rfl | rfl | rfl := hU
      · exact hn
      · exact h₁ 0
      · exact h₁ 1
      · exact h₁₂) hZ₀.tsum_eq hZ₁.tsum_eq hZ₂.tsum_eq hZ₁₂.tsum_eq
  let Q := (basis (irDim (packet7InitialRadius G) L)).coord u
  refine (hsum.map Q Q.continuous_of_finiteDimensional).congr_fun ?_
  intro r
  simpa only [Function.comp_apply, Q, read, D, S, R, Z, PowerSeries.coeff_map,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe] using
    (packet7C3WardUVPartition_mixed_coord G g L N ω a u r).symm

end TiltedIsing.Impl.Reference
