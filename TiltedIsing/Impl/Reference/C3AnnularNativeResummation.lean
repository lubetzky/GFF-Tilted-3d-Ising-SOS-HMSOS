-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AnnularNativeMoments
import all TiltedIsing.Impl.Reference.C3AnnularLogResummation
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Tactic

/-! # The resummed mixed UV mark in native field coordinates -/

public section

open MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock GMT20Parameters

attribute [local instance] markedFinite markedNormedRing markedComplete

noncomputable local instance resummationNormedAlgebra (m : ℕ) : NormedAlgebra ℂ (Alg m) :=
  firstSourceFiniteAlgebraNormedAlgebra (Alg m)

local instance resummationAddGroup (m : ℕ) : IsTopologicalAddGroup (Alg m) :=
  SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance resummationContinuousSMul (m : ℕ) : ContinuousSMul ℂ (Alg m) := by
  letI scalarBound : IsBoundedSMul ℂ (Alg m) :=
    IsBoundedSMul.of_norm_smul_le NormedAlgebra.norm_smul_le
  exact IsBoundedSMul.continuousSMul

/-- The mixed logarithm readout of the actual finite marked weight is
the sum of its formal mixed coefficients, with the three marked absolute
sums and the finite vacuum guard supplied by the coefficient estimates. -/
theorem packet7C3UVMarkedWeight_mixedLog_hasSum_of_summable (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ) :
    let Z := packet7C3UVMarkedPartition G g L N w x
    let R := packet7C3UVMarkedReadout G L N
    let W := packet7C3UVMarkedWeight G g L N w x
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    let S₁ := read (D 0 S)
    let S₂ := read (D 1 S)
    let S₁₂ := read (D 0 (D 1 S))
    scalarPart W.ordinary ≠ 0 →
    (Summable fun r => ‖PowerSeries.coeff r S₁‖) →
    (Summable fun r => ‖PowerSeries.coeff r S₂‖) →
    (Summable fun r => ‖PowerSeries.coeff r S₁₂‖) →
    HasSum (fun r => PowerSeries.coeff r S₁₂) W.mixedLog := by
  intro Z R W read D S S₁ S₂ S₁₂ hW h₁ h₂ h₁₂
  obtain ⟨hn, hZ₀, hZ₁, hZ₂, hZ₁₂⟩ := packet7C3UVMarkedPartition_eval G g L N w x
  refine W.mixedLog_eq_tsum_of_summable R.toRingHom Z
    (packet7C3UVMarkedPartition_constant G g L N w x) hW ?_
    hZ₀.tsum_eq hZ₁.tsum_eq hZ₂.tsum_eq hZ₁₂.tsum_eq
  intro P hP
  change P ∈ ({read Z, S₁, S₂, S₁₂} : Set (PowerSeries (Alg _))) at hP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hP
  obtain rfl | rfl | rfl | rfl := hP
  · exact hn
  · exact h₁
  · exact h₂
  · exact h₁₂

/-- On a nonempty retained word the normalized marked action has
exactly the summed signed two-mark Wick cumulants, with (1/r!).
Both labels are differentiated once, so the (2!) of the symmetric
two-source kernel is restored in this readout. -/
theorem packet7C3UVNormalizedMixed_coord_hasSum_of_summable (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (N : ℤ) (w : ℤˣ) (x : ℝ × ℝ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius G) L))) (hu : u.Nonempty) :
    let Z := packet7C3UVMarkedPartition G g L N w x
    let R := packet7C3UVMarkedReadout G L N
    let W := packet7C3UVMarkedWeight G g L N w x
    let read (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) :=
      PowerSeries.map R.toRingHom (referenceUV_couplingRestriction U)
    let D (i : Fin 2) (U : MvPowerSeries (Option (Fin 2)) (Algebra.even _)) := pderiv (some i) U
    let S := referenceUV_formalSourceLog Z
    let U := packet7C3UVMarkedInsertions G g L N w x
    let C := gmt20NativeUVCovariance (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) L N
    let E := (gmt20NativeRestrictModes (gmt20NativeUVRadius N) (packet7InitialRadius G) L).comp phiEmbed
    let B r : Alg (irDim (packet7InitialRadius G) L) :=
      (r.factorial : ℂ)⁻¹ • E (gaussianCovarianceJointCumulant (Matrix.diagonal C)
        (fun i : Fin (r+2) => splitAlg (substitute
          (Fin.addCases (fun _ : Fin r => U none) (fun j : Fin 2 => U (some j)) i))))
    scalarPart W.ordinary ≠ 0 →
    (Summable fun r => ‖PowerSeries.coeff r (read (D 0 S))‖) →
    (Summable fun r => ‖PowerSeries.coeff r (read (D 1 S))‖) →
    (Summable fun r => ‖PowerSeries.coeff r (read (D 0 (D 1 S)))‖) →
    HasSum (fun r => (basis _).coord u (B r)) ((basis _).coord u W.normalizedMarks.2.2) := by
  intro Z R W read D S U C E B hW h₁ h₂ h₁₂
  let Q := (basis (irDim (packet7InitialRadius G) L)).coord u
  have hsum := packet7C3UVMarkedWeight_mixedLog_hasSum_of_summable G g L N w x hW h₁ h₂ h₁₂
  change HasSum (fun r => PowerSeries.coeff r (read (D 0 (D 1 S)))) W.mixedLog at hsum
  have hB (r : ℕ) : PowerSeries.coeff r (read (D 0 (D 1 S))) = B r := by
    simp only [read, D, PowerSeries.coeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [referenceUV_coeff_restrictedTwoSourceDerivative S (by decide : (0 : Fin 2) ≠ 1)]
    change E (coeff _ S).val = B r
    rw [show S = referenceUV_formalSourceLog (packet7C3UVMarkedPartition G g L N w x) from rfl]
    rw [packet7C3UVMarkedPartition_twoMarks_eq_cumulant, map_smul]
  simp_rw [hB] at hsum
  have hQ : Q W.normalizedMarks.2.2 = Q W.mixedLog := by
    change Q (W.mixedLog - algebraMap ℂ _ (scalarPart W.mixedLog)) = _
    rw [map_sub, show Q (algebraMap ℂ _ (scalarPart W.mixedLog)) = 0 from
      coord_algebraMap_of_nonempty hu _, sub_zero]
  change HasSum (fun r => Q (B r)) (Q W.normalizedMarks.2.2)
  rw [hQ]
  exact hsum.map Q Q.continuous_of_finiteDimensional

end TiltedIsing.Impl.Reference
