-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryFirstInput
import all TiltedIsing.Impl.Reference.ReceivingContractions
import Mathlib.Tactic

/-! # Signed summation against a positive-field test of the depth-one input -/

public section

open Filter
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Positive-field linear tests of the actual depth-one input sum the
signed connected orders on the same guarded native history. The unary
term contains the outgoing kinetic subtraction, and each order gets
one outgoing field conversion. -/
theorem selectedOrdinaryFirstInput_test_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g
        let z := nativeStepRatio D g 1
        ‖z‖ ≤ 1/2 ∧ nativeDivisor D g 1 ≠ 0 ∧
        ∀ᶠ L : ℝ in atTop,
          let K := localQuadratic c L (fun _ => 0) (fun w =>
            (z * Complex.I * Q.sqrtDisc, -z * ((w : ℤ) : ℂ) * Q.sqrtDisc))
          let A n := stepLogCoefficient (nativeReceivingCovariance D g L 0)
            (substitute (gmt20NativeShellInput Q c L (nativeStepRatio D g 0) (V 0 L))) (n+1)
          nativeReceivingVacuum D g L 0 ≠ 0 ∧
          ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ), read 1 = 0 →
            HasSum (fun n => read (rescaleEven (1+z)⁻¹ (A n - if n = 0 then K else 0)))
              (read (gmt20NativeShellInput Q c L z (V 1 L))) := by
  classical
  obtain ⟨d,hd,H⟩ := selectedOrdinaryFirstInput_coord_hasSum P
  refine ⟨d,hd,?_⟩
  intro i g hg D c Q V z
  obtain ⟨hz,hDiv,hL⟩ := H i g hg
  refine ⟨hz,hDiv,?_⟩
  filter_upwards [hL] with L hL
  intro K A
  refine ⟨hL.1,?_⟩
  intro read hread
  let C (S : Finset (Fin (4*irDim c L))) := (basis _).coord S
  let G n := rescaleEven (1+z)⁻¹ (A n - if n = 0 then K else 0)
  let X := gmt20NativeShellInput Q c L z (V 1 L)
  have hCoeff (S : Finset (Fin (4*irDim c L))) :
      HasSum (fun n => C S (G n) * read (basis _ S)) (C S X * read (basis _ S)) := by
    by_cases hS : S.Nonempty
    · have h := (hL.2 S hS).2.mul_right (read (basis _ S))
      refine h.congr_fun fun n => ?_
      by_cases hn : n = 0 <;>
        simp only [C, G, A, coord_rescaleEven, nativeCenteredLogCoefficient, zero_mul, add_zero, mul_one,
          map_sub, apply_ite, map_zero, hn, ite_true, ite_false, mul_sub, mul_zero, sub_zero] <;> rfl
    · have h : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      simp only [h, basis_empty, hread, mul_zero]
      exact hasSum_zero
  have hsum := hasSum_sum (s := Finset.univ) (fun S _ => hCoeff S)
  have hExpand (Y : Alg (irDim c L)) : (∑ S, C S Y * read (basis _ S)) = read Y := by
    simp only [C, ← smul_eq_mul, ← map_smul, ← map_sum]
    exact congrArg read ((basis (irDim c L)).sum_repr Y)
  simpa only [hExpand] using hsum

end TiltedIsing.Impl.Reference.Packet7R1
