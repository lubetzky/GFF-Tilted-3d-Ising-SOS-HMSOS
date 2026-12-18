-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionQuadraticMeshPair
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContraction
import TiltedIsing.Impl.Reference.PositionHistoryTorusLimit
import Mathlib.Tactic

/-! # Exact diagonal tests of canonical local quadratic atoms -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The mass and slope meshes pick out their corresponding ordered
quadratic contacts in either chirality. The chart Jacobian and the
normalization of the finite difference determine the readout factors. -/
theorem nativePositionQuadraticMeshRead_canonicalAtom
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (w : ℤˣ) (χ : Bool) (axis contact : Option (Fin 2)) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let dirs := nativePositionQuadraticContactDirs (contact.map fun i => (1, i))
    (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a
      (nativePositionQuadraticMeshRead c L w axis) (nativePositionLocalPairColors χ)
      (fun i => (dirs i).map ![(1,0),(0,1)]) 0 =
      if χ = decide (w = 1) ∧ axis = contact then
        if axis.isSome then (Q.sqrtDisc : ℂ) * Complex.I else ((s * Q.sqrtDisc : ℝ) : ℂ)
      else 0 := by
  intro c s T Q a dirs
  let β := nativePositionLocalPairColors χ
  let d := fun i => (dirs i).map (![ (1,0), (0,1) ] : Fin 2 → ℝ × ℝ)
  let A := ((s * Q.sqrtDisc : ℝ) : ℂ)
  let p := adaptedMode T
  let F (n : ℤ × ℤ) : ℂ :=
    if χ = decide (w = 1) then
      A * (match contact with
        | none => 1
        | some i => Complex.I * (nativePositionQuadraticComponent (p n) i : ℂ))
    else 0
  have hProbe (n : ℤ × ℤ) (hn : n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ))) :
      (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a (nativeSourceProbe c L n w w) β d 0 =
        F n := by
    have H := nativePositionSourceProbe_pairJet_area D hL n (hMode n hn) w β d 0
    change _ = (A * _) * _ at H
    rw [H]
    have hForward : (β 0 = (decide (w = 1), true) ∧ β 1 = (decide (w = 1), false)) ↔
        χ = decide (w = 1) := by simp [β, nativePositionLocalPairColors]
    have hReverse : ¬ (β 0 = (decide (w = 1), false) ∧ β 1 = (decide (w = 1), true)) := by
      simp [β, nativePositionLocalPairColors]
    simp only [hForward, hReverse, ite_false, Pi.zero_apply, sub_self, twoPointFourierPhase,
      dot, Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, Complex.ofReal_zero,
      Complex.exp_zero, neg_zero, F, p]
    split_ifs with hχ
    · rcases contact with _ | i
      · simp [β, d, dirs, nativePositionQuadraticContactDirs, nativeOrdinaryJetMultiplier]
      · fin_cases i <;>
          simp [β, d, dirs, nativePositionQuadraticContactDirs, nativePositionLocalPairColors,
            nativeOrdinaryJetMultiplier, nativePositionQuadraticComponent, momentumPairing, p, T, s, c] <;> ring
    · ring
  have h00 := hProbe (0,0) (by simp)
  have h01 := hProbe (0,-1) (by simp)
  have h10 := hProbe (-1,0) (by simp)
  have h11 := hProbe (-1,-1) (by simp)
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hLC : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  change (T : ℂ)^2 * nativeOrdinaryLabelledRetainedRead c L T a
    (nativePositionQuadraticMeshRead c L w axis) β d 0 = _
  have hRead : ∀ (u v : Alg (irDim c L) →ₗ[ℂ] ℂ),
      nativeOrdinaryLabelledRetainedRead c L T a (u + v) β d 0 =
        nativeOrdinaryLabelledRetainedRead c L T a u β d 0 +
          nativeOrdinaryLabelledRetainedRead c L T a v β d 0 := fun _ _ => rfl
  have hSub : ∀ (u v : Alg (irDim c L) →ₗ[ℂ] ℂ),
      nativeOrdinaryLabelledRetainedRead c L T a (u - v) β d 0 =
        nativeOrdinaryLabelledRetainedRead c L T a u β d 0 -
          nativeOrdinaryLabelledRetainedRead c L T a v β d 0 := fun _ _ => rfl
  have hSmul : ∀ (k : ℂ) (u : Alg (irDim c L) →ₗ[ℂ] ℂ),
      nativeOrdinaryLabelledRetainedRead c L T a (k • u) β d 0 =
        k * nativeOrdinaryLabelledRetainedRead c L T a u β d 0 := fun _ _ => rfl
  rcases axis with _ | axis
  · simp only [nativePositionQuadraticMeshRead, hSmul, hRead, mul_left_comm ((T : ℂ)^2),
      mul_add, h00, h01, h10, h11]
    rcases contact with _ | i
    · by_cases h : χ = decide (w = 1) <;> simp [F, A, h] <;> ring
    · fin_cases i <;>
        by_cases h : χ = decide (w = 1) <;>
        simp [F, A, p, h, nativePositionQuadraticComponent, adaptedMode] <;> ring
  · fin_cases axis <;>
      simp [nativePositionQuadraticMeshRead, hSmul, hRead, hSub,
        mul_left_comm ((T : ℂ)^2), mul_add, mul_sub, h00, h01, h10, h11] <;>
      rcases contact with _ | i
    all_goals try (fin_cases i)
    all_goals
      by_cases h : χ = decide (w = 1) <;>
        simp [F, A, p, h, nativePositionQuadraticComponent, adaptedMode, T,
          Complex.ofReal_mul, Complex.ofReal_div] <;>
        field_simp [hsC, hLC, hπ] <;> ring

end TiltedIsing.Impl.Reference.Packet7R1
