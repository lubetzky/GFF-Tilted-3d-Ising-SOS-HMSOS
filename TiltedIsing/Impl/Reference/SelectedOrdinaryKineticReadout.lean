-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredPairPhase
public import TiltedIsing.Impl.Reference.C3WardUVKineticMesh
import all TiltedIsing.Impl.Reference.C3WardUVKineticOrder
import all TiltedIsing.Impl.Reference.FreeRun
import all TiltedIsing.Impl.Reference.GMT20UVKineticWrap
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic

/-! # The four-mode kinetic test on the ordinary shell output -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The second kinetic coefficient of the actual finite potential, as a
linear test in the original, undivided outgoing field units. -/
@[expose] noncomputable def nativeKineticTestTwo (c L : ℝ) :
    Alg (irDim c L) →ₗ[ℂ] ℂ :=
  ((L : ℂ) / (4 * Real.pi)) •
    (nativeSourceProbe c L (0, 0) 1 1 - nativeSourceProbe c L (0, -1) 1 1 +
      nativeSourceProbe c L (-1, 0) 1 1 - nativeSourceProbe c L (-1, -1) 1 1)

/-- The position-space test after the signed momentum differences are
taken. Its argument is the relative displacement of the retained pair. -/
@[expose] noncomputable def nativeKineticPhaseTwo (T : ℝ) (x : ℝ × ℝ) : ℂ :=
  (T / (4 * Real.pi)) •
    (twoPointFourierPhase (adaptedMode T (0, 0)) x -
      twoPointFourierPhase (adaptedMode T (0, -1)) x +
      twoPointFourierPhase (adaptedMode T (-1, 0)) x -
      twoPointFourierPhase (adaptedMode T (-1, -1)) x)

theorem nativeKineticTestTwo_eq_grad (c L : ℝ) (V : Alg (irDim c L)) :
    nativeKineticTestTwo c L V = ((finiteLocalValues c L V).grad 1).2 := by
  simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul, nativeSourceProbe_eq_twoPointKernel, finiteLocalValues]

private theorem norm_exp_I_sub_exp_I_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one]
    congr 2
    push_cast
    ring
  rw [h, norm_mul, mul_comm Complex.I (b : ℂ), Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The signed kinetic mesh is bounded by the separation of the two
retained fields uniformly in the finite period. -/
theorem norm_nativeKineticPhaseTwo_le {T : ℝ} (hT : 0 < T) (x : ℝ × ℝ) :
    ‖nativeKineticPhaseTwo T x‖ ≤ |x.2| := by
  have h (n : ℤ) : ‖twoPointFourierPhase (adaptedMode T (n, 0)) x -
      twoPointFourierPhase (adaptedMode T (n, -1)) x‖ ≤ (2 * Real.pi / T) * |x.2| := by
    unfold twoPointFourierPhase
    refine (norm_exp_I_sub_exp_I_le _ _).trans_eq ?_
    have he : dot (adaptedMode T (n, 0)) x - dot (adaptedMode T (n, -1)) x =
        (2 * Real.pi / T) * x.2 := by
      simp only [dot, adaptedMode, Int.cast_zero, Int.cast_neg, Int.cast_one]
      ring
    rw [he, abs_mul, abs_of_pos (by positivity)]
  unfold nativeKineticPhaseTwo
  rw [show ∀ a b c d : ℂ, a - b + c - d = (a - b) + (c - d) by intros; ring,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < T / (4 * Real.pi))]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (h 0) (h (-1))))
    (by positivity)).trans_eq ?_
  field_simp
  ring

/-- The signed kinetic mesh tends to the second displacement moment. -/
theorem tendsto_nativeKineticPhaseTwo (x : ℝ × ℝ) :
    Tendsto (fun T : ℝ => nativeKineticPhaseTwo T x) atTop (𝓝 (Complex.I * (x.2 : ℂ))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := ((tendsto_const_nhds (x := 6 * Real.pi)).div_atTop (tendsto_id (α := ℝ))).mul_const
    (‖x‖^2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_mul] using h)
    (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  exact norm_fourModeTwo_sub_linear_le hT x

private theorem kineticModes_area_pair
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (n : ℤ × ℤ) (hn : n ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let Q := packet7C3Parameters D
    let T := s*L
    let a : ℝ := (Real.sqrt (s^3 * Q.sqrtDisc))⁻¹
    let x := y 1 - y 0
    let p := adaptedMode T n
    (T : ℂ)^2 * nativeSourceProbe c L n 1 1
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i))) =
      ((s * Q.sqrtDisc : ℝ) : ℂ) *
        (if β 0 = (true, true) ∧ β 1 = (true, false) then twoPointFourierPhase p x
          else if β 0 = (true, false) ∧ β 1 = (true, true) then -twoPointFourierPhase (-p) x
          else 0) := by
  intro c s Q T a x p
  have hs : 0 < s := half_pos (packet7Radius_pos D)
  have hT : 0 < T := mul_pos hs hL
  let X (i : Fin 2) := packet7C3RetainedPositionProbe c L T a (β i) (y i)
  let i := irEquiv c L (⟨n, hn⟩, (1 : ℤˣ))
  let K := (basis (irDim c L)).coord {phiIdx i false, phiIdx i true}
  let F := if β 0 = (true, true) ∧ β 1 = (true, false) then twoPointFourierPhase p x
    else if β 0 = (true, false) ∧ β 1 = (true, true) then -twoPointFourierPhase (-p) x else 0
  have hpair : (-((T : ℂ)^4)) * K (ExteriorAlgebra.ιMulti ℂ 2 X) = ((a : ℂ)⁻¹)^2 * F := by
    dsimp only [K, X, i, F, x, p]
    rw [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one]
    have hsuc : Fin.succ (0 : Fin 1) = (1 : Fin 2) := rfl
    simpa only [Matrix.vecTail, Function.comp_apply, hsuc,
      wardPhase_neg (adaptedMode T n) (y 0) (y 1)] using
        packet7C3RetainedPositionProbe_quadratic c L T hT a n hn (β 0) (β 1) (y 0) (y 1)
  have ha : ((a : ℂ)⁻¹)^2 = (s : ℂ)^3 * (Q.sqrtDisc : ℂ) := by
    simp only [a, Complex.ofReal_inv, inv_inv, ← Complex.ofReal_pow,
      Real.sq_sqrt (by positivity [Q.sqrtDisc_pos] : 0 ≤ s^3 * Q.sqrtDisc)]
    push_cast
    rfl
  have hprobe (V : Alg (irDim c L)) :
      nativeSourceProbe c L n 1 1 V = -((L : ℂ)^2) * K V := by
    change n ∈ irModes c L at hn
    rw [nativeSourceProbe_eq_twoPointKernel, twoPointKernel, dite_eq_left hn]
    simp only [pairCoeff, Module.Basis.coord_apply, K, i, mul_neg, neg_mul]
  change (T : ℂ)^2 * nativeSourceProbe c L n 1 1 (ExteriorAlgebra.ιMulti ℂ 2 X) = _ * F
  rw [hprobe]
  have hScale : (T : ℂ)^2 * (-((L : ℂ)^2)) = ((s : ℂ)^2)⁻¹ * (-((T : ℂ)^4)) := by
    simp only [T, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr hs.ne']
  rw [← mul_assoc, hScale, mul_assoc, hpair, ha, ← mul_assoc]
  congr 1
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne']

/-- On the actual retained fields, the free area cancels the two
external normalizations and the four-mode difference cancels the
remaining length dilation. The two allowed exterior orders give the
same signed kinetic moment. -/
theorem nativeKineticTestTwo_retainedPair_area
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let Q := packet7C3Parameters D
    let T := s*L
    let a : ℝ := (Real.sqrt (s^3 * Q.sqrtDisc))⁻¹
    (T : ℂ)^2 * nativeKineticTestTwo c L
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i))) =
      if (β 0 = (true, true) ∧ β 1 = (true, false)) ∨
          (β 0 = (true, false) ∧ β 1 = (true, true)) then
        (Q.sqrtDisc : ℂ) * nativeKineticPhaseTwo T (y 1 - y 0)
      else 0 := by
  intro c s Q T a
  let X := ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i))
  let x := y 1 - y 0
  let K (n : ℤ × ℤ) := nativeSourceProbe c L n 1 1 X
  let F (p : ℝ × ℝ) :=
    if β 0 = (true,true) ∧ β 1 = (true,false) then twoPointFourierPhase p x
    else if β 0 = (true,false) ∧ β 1 = (true,true) then -twoPointFourierPhase (-p) x else 0
  have h (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
      (T : ℂ)^2 * K n = ((s * Q.sqrtDisc : ℝ) : ℂ) * F (adaptedMode T n) :=
    kineticModes_area_pair D hL n hn β y
  have h₀ := h (0,0) (hMode _ (by simp))
  have h₁ := h (0,-1) (hMode _ (by simp))
  have h₂ := h (-1,0) (hMode _ (by simp))
  have h₃ := h (-1,-1) (hMode _ (by simp))
  have hLHS : (T : ℂ)^2 * nativeKineticTestTwo c L X =
      ((L : ℂ) / (4 * Real.pi)) * ((T : ℂ)^2 * K (0,0) -
        (T : ℂ)^2 * K (0,-1) + (T : ℂ)^2 * K (-1,0) - (T : ℂ)^2 * K (-1,-1)) := by
    simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, smul_eq_mul, K]
    ring
  change (T : ℂ)^2 * nativeKineticTestTwo c L X = _
  rw [hLHS, h₀, h₁, h₂, h₃, ← mul_sub, ← mul_add, ← mul_sub, ← mul_assoc]
  have hscale :
      ((L : ℂ) / (4 * Real.pi)) * ((s * Q.sqrtDisc : ℝ) : ℂ) =
        (Q.sqrtDisc : ℂ) * ((T : ℂ) / (4 * Real.pi)) := by
    simp only [T, Complex.ofReal_mul]
    ring
  rw [hscale, mul_assoc]
  have hp (n : ℤ × ℤ) : -adaptedMode T n = adaptedMode T (-n.1-1,-n.2-1) :=
    (wardAdaptedMode_reflect T n).symm
  have hpa : -adaptedMode T (0,0) = adaptedMode T (-1,-1) := by simpa using hp (0,0)
  have hpb : -adaptedMode T (0,-1) = adaptedMode T (-1,0) := by simpa using hp (0,-1)
  have hpc : -adaptedMode T (-1,0) = adaptedMode T (0,-1) := by simpa using hp (-1,0)
  have hpd : -adaptedMode T (-1,-1) = adaptedMode T (0,0) := by simpa using hp (-1,-1)
  by_cases hA : β 0 = (true,true) ∧ β 1 = (true,false)
  · rw [ite_eq_left (Or.inl hA)]
    simp only [F, ite_eq_left hA, nativeKineticPhaseTwo, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, x]
  by_cases hB : β 0 = (true,false) ∧ β 1 = (true,true)
  · rw [ite_eq_left (Or.inr hB)]
    simp only [F, ite_eq_right hA, ite_eq_left hB, nativeKineticPhaseTwo, Complex.real_smul,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hpa, hpb, hpc, hpd, x]
    ring
  · simp [F, hA, hB]

/-- The absolute kinetic mesh depends only on the torus displacement.
All four antiperiodic phases acquire the same image sign. -/
theorem norm_nativeKineticPhaseTwo_le_torus {T : ℝ} [Fact (0 < T)] (hT : 0 < T)
    (x : ℝ × ℝ) :
    ‖nativeKineticPhaseTwo T x‖ ≤ ‖referenceUV_toSquareTorus T x‖ := by
  let p := referenceUV_toSquareTorus T x
  let y := referenceUV_squareCellLift T p
  obtain ⟨k, hk⟩ : ∃ k : ℤ × ℤ, x = y + referenceUV_imageDisplacement T k :=
    ⟨referenceUV_liftImageIndex T y x, referenceUV_add_image_of_quotient_eq T y x
      (referenceUV_squareCellLift_quotient T p).symm⟩
  have h : nativeKineticPhaseTwo T x =
      referenceDensityTorusImageSign k * nativeKineticPhaseTwo T y := by
    conv_lhs => rw [hk]
    simp only [nativeKineticPhaseTwo, phase_shift T hT, Complex.real_smul]
    ring
  have hk₁ : ‖referenceDensityTorusImageSign k‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  rw [h, norm_mul, hk₁, one_mul]
  exact (norm_nativeKineticPhaseTwo_le hT y).trans
    ((norm_snd_le y).trans_eq (referenceUV_squareCellLift_norm T hT p))

/-- The finite kinetic probe is bounded by the actual distance of its
retained fields on the restored torus. -/
theorem nativeKineticTestTwo_retainedPair_area_norm_le
    (D : AdaptedInfraredCutoffData) {L : ℝ} (hL : 0 < L)
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hMode : ∀ n ∈ ({(0,0), (0,-1), (-1,0), (-1,-1)} : Finset (ℤ × ℤ)),
      n ∈ irModes (packet7InitialRadius D) L)
    (β : Fin 2 → Bool × Bool) (y : Fin 2 → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let Q := packet7C3Parameters D
    let T := s*L
    let a : ℝ := (Real.sqrt (s^3 * Q.sqrtDisc))⁻¹
    ‖(T : ℂ)^2 * nativeKineticTestTwo c L
      (ExteriorAlgebra.ιMulti ℂ 2 (fun i => packet7C3RetainedPositionProbe c L T a (β i) (y i)))‖ ≤
      Q.sqrtDisc * dist (referenceUV_toSquareTorus T (y 1)) (referenceUV_toSquareTorus T (y 0)) := by
  intro c s Q T a
  rw [nativeKineticTestTwo_retainedPair_area D hL hMode β y]
  have hT : 0 < T := Fact.out
  have hd : referenceUV_toSquareTorus T (y 1 - y 0) =
      referenceUV_toSquareTorus T (y 1) - referenceUV_toSquareTorus T (y 0) :=
    Prod.ext (AddCircle.coe_sub T _ _) (AddCircle.coe_sub T _ _)
  split_ifs
  · rw [norm_mul, Complex.norm_of_nonneg Q.sqrtDisc_pos.le, dist_eq_norm, ← hd]
    exact mul_le_mul_of_nonneg_left (norm_nativeKineticPhaseTwo_le_torus hT _) Q.sqrtDisc_pos.le
  · rw [norm_zero]
    exact mul_nonneg Q.sqrtDisc_pos.le dist_nonneg

end TiltedIsing.Impl.Reference.Packet7R1
