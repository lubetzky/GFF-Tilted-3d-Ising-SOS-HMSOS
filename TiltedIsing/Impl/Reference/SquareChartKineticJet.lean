-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContraction
import all TiltedIsing.Impl.Reference.SelectedOrdinaryKineticReadout
import all TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import all TiltedIsing.Impl.Reference.GMT20UVKineticCoefficient
import Mathlib.Tactic

/-! # Kinetic mesh of an already differentiated square-chart pair -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- At a chosen mode each derivative of an ordered pair contributes the
multiplier on its own field, before the native probe combines the slots. -/
theorem nativeSquareSourceProbe_retainedPairJet_eq_mul
    (c L T : ℝ) (a : ℂ) (n : ℤ × ℤ) (hn : n ∈ irModes c L) (w : ℤˣ)
    (β : Fin 2 → Bool × Bool) (d : Fin 2 → List (ℝ × ℝ)) (y : Fin 2 → ℝ × ℝ) :
    let p := adaptedMode T n
    let M := nativeOrdinaryJetMultiplier (β 0).2 (d 0) p *
      nativeOrdinaryJetMultiplier (β 1).2 (d 1) p
    nativeSourceProbe c L n w w
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => nativeOrdinaryOccurrenceJet c L T a (β i) (d i) (y i))) =
      M * nativeSourceProbe c L n w w
        (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i))) := by
  intro p M
  let k := irEquiv c L (⟨n,hn⟩, w)
  have hProbe (Z : Alg (irDim c L)) :
      nativeSourceProbe c L n w w Z =
        (-(L : ℂ)^2) * (basis (irDim c L)).coord {phiIdx k false, phiIdx k true} Z := by
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel, dite_eq_left hn]
    simp only [pairCoeff, Module.Basis.coord_apply, k, mul_neg, neg_mul]
  have hCoord (X : Fin 2 → Gen (irDim c L)) :
      (basis (irDim c L)).coord {phiIdx k false, phiIdx k true} (ExteriorAlgebra.ιMulti ℂ 2 X) =
        X 0 (phiIdx k false) * X 1 (phiIdx k true) -
          X 0 (phiIdx k true) * X 1 (phiIdx k false) := by
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    exact nativeExteriorCoord_pair k (X 0) (X 1)
  rw [hProbe, hProbe, hCoord, hCoord]
  simp only [nativeOrdinaryOccurrenceJet_apply_mode, k, Equiv.symm_apply_apply]
  dsimp only [M, p]
  ring

private noncomputable def kineticJetMesh (T : ℝ) (x v : ℝ × ℝ) : ℂ :=
  let term (n : ℤ × ℤ) := (Complex.I * (dot (adaptedMode T n) v : ℂ)) *
    twoPointFourierPhase (adaptedMode T n) x
  (T / (4 * Real.pi)) • (term (0,0) - term (0,-1) + term (-1,0) - term (-1,-1))

private theorem kineticJetMesh_zero (T : ℝ) (hT : 0 < T) (v : ℝ × ℝ) :
    kineticJetMesh T 0 v = Complex.I * (v.2 : ℂ) := by
  simp only [kineticJetMesh, twoPointFourierPhase, dot, adaptedMode,
    Int.cast_zero, Int.cast_neg, Int.cast_one, Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Prod.fst_zero, Prod.snd_zero,
    mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one, Complex.ofReal_add,
    Complex.ofReal_neg]
  field_simp [Complex.ofReal_ne_zero.mpr hT.ne', Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  push_cast
  ring

private theorem norm_kineticJetMesh_sub_zero_le
    {T : ℝ} (hT : 0 < T) (x v : ℝ × ℝ) :
    ‖kineticJetMesh T x v - Complex.I * (v.2 : ℂ)‖ ≤
      (4 * Real.pi / T) * ‖x‖ * ‖v‖ := by
  rw [← kineticJetMesh_zero T hT v]
  let A := Real.pi / T
  let q (n : ℤ × ℤ) := adaptedMode T n
  let E (n : ℤ × ℤ) := (Complex.I * (dot (q n) v : ℂ)) *
    (twoPointFourierPhase (q n) x - 1)
  have hA : 0 < A := div_pos Real.pi_pos hT
  have hDot (n : ℤ × ℤ) (hn₁ : |(q n).1| = A) (hn₂ : |(q n).2| = A) (u : ℝ × ℝ) :
      |dot (q n) u| ≤ 2*A*‖u‖ := by
    unfold dot
    calc
      _ ≤ |(q n).1*u.1| + |(q n).2*u.2| := abs_add_le _ _
      _ = A * |u.1| + A * |u.2| := by rw [abs_mul, abs_mul, hn₁, hn₂]
      _ ≤ A * ‖u‖ + A * ‖u‖ := add_le_add
        (mul_le_mul_of_nonneg_left (norm_fst_le u) hA.le)
        (mul_le_mul_of_nonneg_left (norm_snd_le u) hA.le)
      _ = _ := by ring
  have hTerm (n : ℤ × ℤ) (hn₁ : |(q n).1| = A) (hn₂ : |(q n).2| = A) :
      ‖E n‖ ≤ (2*A*‖v‖)*(2*A*‖x‖) := by
    rw [show E n = _ from rfl, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_mul (hDot n hn₁ hn₂ v)
      (Real.norm_exp_I_mul_ofReal_sub_one_le.trans (hDot n hn₁ hn₂ x))
      (norm_nonneg _) (by positivity)
  have hP : (T / (4 * Real.pi)) • (E (0,0) - E (0,-1) + E (-1,0) - E (-1,-1)) =
      kineticJetMesh T x v - kineticJetMesh T 0 v := by
    simp only [E, q, kineticJetMesh, twoPointFourierPhase, dot, Prod.fst_zero, Prod.snd_zero,
      mul_zero, add_zero, Complex.ofReal_zero, Complex.exp_zero, Complex.real_smul]
    ring
  rw [← hP, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < T / (4 * Real.pi))]
  have hplus : |2 * Real.pi / T * (0 + 1/2)| = A := by
    rw [abs_of_nonneg (by positivity)]
    dsimp [A]
    ring
  have hminus : |2 * Real.pi / T * (-1 + 1/2)| = A := by
    rw [show (2 * Real.pi / T * (-1 + 1/2) : ℝ) = -A by dsimp [A]; ring, abs_neg, abs_of_pos hA]
  have a₀ := hTerm (0,0) (by simpa [q, adaptedMode] using hplus)
    (by simpa [q, adaptedMode] using hplus)
  have a₁ := hTerm (0,-1) (by simpa [q, adaptedMode] using hplus)
    (by simpa [q, adaptedMode] using hminus)
  have a₂ := hTerm (-1,0) (by simpa [q, adaptedMode] using hminus)
    (by simpa [q, adaptedMode] using hplus)
  have a₃ := hTerm (-1,-1) (by simpa [q, adaptedMode] using hminus)
    (by simpa [q, adaptedMode] using hminus)
  have hSum : ‖E (0,0) - E (0,-1) + E (-1,0) - E (-1,-1)‖ ≤
      4 * ((2*A*‖v‖)*(2*A*‖x‖)) := by
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have h := (norm_sub_le (E (0,0)) (E (0,-1))).trans (add_le_add a₀ a₁)
    linarith
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans_eq ?_
  dsimp [A]
  field_simp
  ring

/-- Moving the derivative to the first leg changes the sign of the relative
direction. The reflected colour order gives the same signed stencil. -/
theorem nativeKineticTestTwo_retainedPair_oneJet_area
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (k : Fin 2) (v : ℝ × ℝ) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let Q := packet7C3Parameters D
    let a : ℂ := ((Real.sqrt (s^3 * Q.sqrtDisc))⁻¹ : ℝ)
    let good := (β 0 = (true,true) ∧ β 1 = (true,false)) ∨
      (β 0 = (true,false) ∧ β 1 = (true,true))
    let w := if k = 0 then -v else v
    let localSlope := if good then (Q.sqrtDisc : ℂ) * (Complex.I * (w.2 : ℂ)) else 0
    ‖(T : ℂ)^2 * nativeKineticTestTwo c L
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i =>
        nativeOrdinaryOccurrenceJet c L T a (β i) (if i = k then [v] else []) (y i))) -
      localSlope‖ ≤ Q.sqrtDisc * ((4 * Real.pi / T) * ‖y 1 - y 0‖ * ‖v‖) := by
  intro c s T Q a good w localSlope
  let d (i : Fin 2) := if i = k then [v] else []
  let X := ExteriorAlgebra.ιMulti ℂ 2 (fun i => nativeOrdinaryOccurrenceJet c L T a (β i) (d i) (y i))
  let x := y 1 - y 0
  let K (n : ℤ × ℤ) := (T : ℂ)^2 * nativeSourceProbe c L n 1 1 X
  let F (p : ℝ × ℝ) :=
    if β 0 = (true,true) ∧ β 1 = (true,false) then twoPointFourierPhase p x
    else if β 0 = (true,false) ∧ β 1 = (true,true) then -twoPointFourierPhase (-p) x else 0
  let M (p : ℝ × ℝ) := nativeOrdinaryJetMultiplier (β 0).2 (d 0) p *
    nativeOrdinaryJetMultiplier (β 1).2 (d 1) p
  have h (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
      K n = ((s * Q.sqrtDisc : ℝ) : ℂ) * (M (adaptedMode T n) * F (adaptedMode T n)) := by
    dsimp only [K, X]
    rw [nativeSquareSourceProbe_retainedPairJet_eq_mul c L T a n hn 1, ← mul_left_comm,
      kineticModes_area_pair D hL n hn β y]
    dsimp only [M, F, x]
    ring
  have hLHS : (T : ℂ)^2 * nativeKineticTestTwo c L X =
      ((L : ℂ) / (4 * Real.pi)) * (K (0,0) - K (0,-1) + K (-1,0) - K (-1,-1)) := by
    simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, smul_eq_mul, K]
    ring
  have hscale :
      ((L : ℂ) / (4 * Real.pi)) * ((s * Q.sqrtDisc : ℝ) : ℂ) =
        (Q.sqrtDisc : ℂ) * ((T : ℂ) / (4 * Real.pi)) := by
    simp only [T, Complex.ofReal_mul]
    ring
  have hArea : (T : ℂ)^2 * nativeKineticTestTwo c L X =
      if good then (Q.sqrtDisc : ℂ) * kineticJetMesh T x w else 0 := by
    rw [hLHS, h (0,0) (hMode _ (by simp)), h (0,-1) (hMode _ (by simp)),
      h (-1,0) (hMode _ (by simp)), h (-1,-1) (hMode _ (by simp)),
      ← mul_sub, ← mul_add, ← mul_sub, ← mul_assoc, hscale, mul_assoc]
    have hp (n : ℤ × ℤ) : -adaptedMode T n = adaptedMode T (-n.1-1,-n.2-1) :=
      (wardAdaptedMode_reflect T n).symm
    have hpa : -adaptedMode T (0,0) = adaptedMode T (-1,-1) := by simpa using hp (0,0)
    have hpb : -adaptedMode T (0,-1) = adaptedMode T (-1,0) := by simpa using hp (0,-1)
    have hpc : -adaptedMode T (-1,0) = adaptedMode T (0,-1) := by simpa using hp (-1,0)
    have hpd : -adaptedMode T (-1,-1) = adaptedMode T (0,0) := by simpa using hp (-1,-1)
    by_cases hA : β 0 = (true,true) ∧ β 1 = (true,false)
    · rw [ite_eq_left (Or.inl hA)]
      have hM (p : ℝ × ℝ) : M p = Complex.I * (dot p w : ℂ) := by
        fin_cases k <;> simp [M, d, w, hA.1, hA.2, nativeOrdinaryJetMultiplier,
          momentumPairing, dot] <;> ring
      simp only [F, ite_eq_left hA, hM, kineticJetMesh, Complex.real_smul,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    by_cases hB : β 0 = (true,false) ∧ β 1 = (true,true)
    · rw [ite_eq_left (Or.inr hB)]
      have hM (p : ℝ × ℝ) : M p = Complex.I * (dot (-p) w : ℂ) := by
        fin_cases k <;> simp [M, d, w, hB.1, hB.2, nativeOrdinaryJetMultiplier,
          momentumPairing, dot] <;> ring
      simp only [F, ite_eq_right hA, ite_eq_left hB, hM, kineticJetMesh, Complex.real_smul,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hpa, hpb, hpc, hpd]
      ring
    · simp [F, good, hA, hB]
  change ‖(T : ℂ)^2 * nativeKineticTestTwo c L X - localSlope‖ ≤ _
  rw [hArea]
  unfold localSlope
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  split_ifs
  · rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg Q.sqrtDisc_pos.le]
    have hw : ‖w‖ = ‖v‖ := by unfold w; split_ifs <;> simp
    exact mul_le_mul_of_nonneg_left
      ((norm_kineticJetMesh_sub_zero_le hT x w).trans_eq (by rw [hw])) Q.sqrtDisc_pos.le
  · rw [sub_self, norm_zero]
    positivity [Q.sqrtDisc_pos]

end TiltedIsing.Impl.Reference.Packet7R1
