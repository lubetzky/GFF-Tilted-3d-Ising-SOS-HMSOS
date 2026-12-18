-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeMomentum
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailCanonical
import Mathlib.Tactic

public section
namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

local notation "MomentumCircle" => AddCircle (2 * Real.pi)

/-- Pair a Fourier momentum with an integer period, modulo `2π`. -/
@[expose] noncomputable def rgPeriodPhase (u v : ℤ) (k : FourierTorus) : AddCircle (2 * Real.pi) :=
  u • k.1 + v • k.2

private theorem norm_rgPeriodPhase_sub_le (u v : ℤ) (k p : FourierTorus) :
    ‖rgPeriodPhase u v k - rgPeriodPhase u v p‖ ≤
      (|(u : ℝ)| + |(v : ℝ)|) * dist k p := by
  rw [rgPeriodPhase, rgPeriodPhase, add_sub_add_comm, ← smul_sub, ← smul_sub, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_zsmul_le u (k.1 - p.1)).trans ?_
    rw [Int.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg _)
  · refine (norm_zsmul_le v (k.2 - p.2)).trans ?_
    rw [Int.norm_eq_abs, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)

/-- Period pairing on real representatives is the ordinary dot product. -/
theorem rgPeriodPhase_coe (u v : ℤ) (x z : ℝ) :
    rgPeriodPhase u v ((x : MomentumCircle), (z : MomentumCircle)) =
      (((u : ℝ) * x + (v : ℝ) * z : ℝ) : MomentumCircle) := by
  simp only [rgPeriodPhase, ← AddCircle.coe_zsmul, ← AddCircle.coe_add, zsmul_eq_mul]

/-- The reciprocal-grid point has the two prescribed period phases. -/
theorem rgMomentumPoint_periodPhases (B : RGPeriodBasis) (θ : ℝ × ℝ) (m : ℤ × ℤ) :
    rgPeriodPhase B.a B.c (rgMomentumPoint B θ m) = (θ.1 : MomentumCircle) ∧
      rgPeriodPhase B.b B.d (rgMomentumPoint B θ m) = (θ.2 : MomentumCircle) := by
  let x := 2 * Real.pi * (m.1 : ℝ) + θ.1
  let z := 2 * Real.pi * (m.2 : ℝ) + θ.2
  have h (j : ℤ) (t : ℝ) : ((2 * Real.pi * (j : ℝ) + t : ℝ) : MomentumCircle) =
      (t : MomentumCircle) := by
    rw [mul_comm (2 * Real.pi), ← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul,
      AddCircle.coe_period, smul_zero, zero_add]
  constructor
  · unfold rgMomentumPoint
    rw [rgPeriodPhase_coe]
    change (((B.a : ℝ) * (B.i₁₁*x+B.i₂₁*z) + B.c * (B.i₁₂*x+B.i₂₂*z) : ℝ) :
      MomentumCircle) = _
    rw [show (B.a : ℝ) * (B.i₁₁*x+B.i₂₁*z) + B.c * (B.i₁₂*x+B.i₂₂*z) = x by
      calc
        _ = (B.i₁₁*B.a+B.i₁₂*B.c)*x + (B.i₂₁*B.a+B.i₂₂*B.c)*z := by ring
        _ = _ := by rw [B.right₁₁, B.right₂₁]; ring]
    exact h _ _
  · unfold rgMomentumPoint
    rw [rgPeriodPhase_coe]
    change (((B.b : ℝ) * (B.i₁₁*x+B.i₂₁*z) + B.d * (B.i₁₂*x+B.i₂₂*z) : ℝ) :
      MomentumCircle) = _
    rw [show (B.b : ℝ) * (B.i₁₁*x+B.i₂₁*z) + B.d * (B.i₁₂*x+B.i₂₂*z) = z by
      calc
        _ = (B.i₁₁*B.b+B.i₁₂*B.d)*x + (B.i₂₁*B.b+B.i₂₂*B.d)*z := by ring
        _ = _ := by rw [B.right₁₂, B.right₂₂]; ring]
    exact h _ _

private theorem coe_eq_of_exp_I_mul_eq {a b : ℝ}
    (h : Complex.exp (Complex.I * (a : ℂ)) = Complex.exp (Complex.I * (b : ℂ))) :
    (a : MomentumCircle) = (b : MomentumCircle) := by
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hh := congrArg Complex.im hj
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im] at hh
  norm_num at hh
  have hab : a - b = j • (2 * Real.pi) := by rw [zsmul_eq_mul]; linarith
  rw [← sub_eq_zero, ← AddCircle.coe_sub, hab, AddCircle.coe_zsmul, AddCircle.coe_period,
    smul_zero]

private theorem exists_unitTwist_rgPeriodPhases (T : RGTorusShape) (u v : ℝ) :
    ∃ y : Fin 3 → ℂ, IsUnitTwist y ∧
      (((rgKasteleynModeShift T y).1 : ℝ) : MomentumCircle) = (u : MomentumCircle) ∧
      (((rgKasteleynModeShift T y).2 : ℝ) : MomentumCircle) = (v : MomentumCircle) := by
  let B := rgKasteleynModeBasis T.basis
  let x := B.i₁₁*u + B.i₂₁*v
  let z := B.i₁₂*u + B.i₂₂*v
  let y : Fin 3 → ℂ := ![1, Complex.exp (Complex.I * ((x-z : ℝ) : ℂ)),
    Complex.exp (Complex.I * ((-z : ℝ) : ℂ))]
  have hy : IsUnitTwist y := by
    exact ⟨rfl, Complex.norm_exp_I_mul_ofReal (x-z), Complex.norm_exp_I_mul_ofReal (-z)⟩
  have harg (t : ℝ) :
      Complex.exp (Complex.I * ((Complex.exp (Complex.I * (t : ℂ))).arg : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp (Complex.I * (t : ℂ)))
    rw [Complex.norm_exp_I_mul_ofReal, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h
  have hg : torusFirstStepModeGauge y = Complex.exp (Complex.I * (z : ℂ)) := by
    unfold torusFirstStepModeGauge
    change Complex.exp (Complex.I * -((Complex.exp (Complex.I * ((-z : ℝ) : ℂ))).arg : ℂ)) = _
    rw [mul_neg, Complex.exp_neg, harg (-z)]
    rw [Complex.ofReal_neg, mul_neg, Complex.exp_neg, inv_inv]
  have hx : ((torusFirstStepModeGauge y * y 1).arg : MomentumCircle) = (x : MomentumCircle) := by
    apply coe_eq_of_exp_I_mul_eq
    rw [hg]
    change Complex.exp (Complex.I * ((Complex.exp (Complex.I * (z : ℂ)) *
      Complex.exp (Complex.I * ((x-z : ℝ) : ℂ))).arg : ℂ)) = _
    rw [← Complex.exp_add, ← mul_add, Complex.ofReal_sub, add_sub_cancel]
    exact harg x
  have hz : ((torusFirstStepModeGauge y * y 0).arg : MomentumCircle) = (z : MomentumCircle) := by
    rw [hy.1, mul_one, hg]
    exact coe_eq_of_exp_I_mul_eq (harg z)
  refine ⟨y, hy, ?_, ?_⟩
  · change (((B.a : ℝ) * (torusFirstStepModeGauge y * y 1).arg +
        B.c * (torusFirstStepModeGauge y * y 0).arg : ℝ) : MomentumCircle) = _
    rw [← rgPeriodPhase_coe, rgPeriodPhase, hx, hz, ← rgPeriodPhase, rgPeriodPhase_coe]
    congr 1
    dsimp only [x, z]
    calc
      _ = (B.i₁₁*B.a+B.i₁₂*B.c)*u + (B.i₂₁*B.a+B.i₂₂*B.c)*v := by ring
      _ = _ := by rw [B.right₁₁, B.right₂₁]; ring
  · change (((B.b : ℝ) * (torusFirstStepModeGauge y * y 1).arg +
        B.d * (torusFirstStepModeGauge y * y 0).arg : ℝ) : MomentumCircle) = _
    rw [← rgPeriodPhase_coe, rgPeriodPhase, hx, hz, ← rgPeriodPhase, rgPeriodPhase_coe]
    congr 1
    dsimp only [x, z]
    calc
      _ = (B.i₁₁*B.b+B.i₁₂*B.d)*u + (B.i₂₁*B.b+B.i₂₂*B.d)*v := by ring
      _ = _ := by rw [B.right₁₂, B.right₂₂]; ring

private theorem span_le_of_shape (T : RGTorusShape) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H) :
    |(T.basis.a : ℝ)| + |(T.basis.c : ℝ)| ≤ 2 * H * (T.scale : ℝ) ∧
      |(T.basis.b : ℝ)| + |(T.basis.d : ℝ)| ≤ 2 * H * (T.scale : ℝ) := by
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  let a := (T.basis.a : ℝ) / N
  let b := (T.basis.b : ℝ) / N
  let c := (T.basis.c : ℝ) / N
  let d := (T.basis.d : ℝ) / N
  have hF : rgMatrixFrobenius a b c d ≤ H :=
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hshape
  have hentry {r : ℝ} (hr : (r/N)^2 ≤ a^2+b^2+c^2+d^2) : |r| ≤ H*N := by
    apply (div_le_iff₀ hN).1
    have heq : |r| / N = |r / N| := by rw [abs_div, abs_of_pos hN]
    rw [heq]
    rw [← Real.sqrt_sq_eq_abs]
    exact (Real.sqrt_le_sqrt hr).trans hF
  constructor
  · have ha := hentry (r := T.basis.a) (by change a^2 ≤ _; nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d])
    have hc := hentry (r := T.basis.c) (by change c^2 ≤ _; nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg d])
    linarith
  · have hb := hentry (r := T.basis.b) (by change b^2 ≤ _; nlinarith [sq_nonneg a,sq_nonneg c,sq_nonneg d])
    have hd := hentry (r := T.basis.d) (by change d^2 ≤ _; nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c])
    linarith

/-- Statement for the geometric part of `thm:canonical-local-limit#good-twist` (the proof of Theorem 5.39 [`thm:canonical-local-limit`]).
For a bounded-shape torus, a single unit character places the entire
shifted reciprocal grid at distance at least `π/(2HN)` from each of two
given points (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The first period phase is antipodal to
the first point's phase, and the second is antipodal to the second point's. -/
theorem exists_unitTwist_separates_rgKasteleynGrid (T : RGTorusShape) {H : ℝ}
    (hH : 0 < H) (hshape : rgTorusShapeNorm T ≤ H) (p₁ p₂ : FourierTorus) :
    ∃ y : Fin 3 → ℂ, IsUnitTwist y ∧
      ∀ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y),
        Real.pi / (2 * H * (T.scale : ℝ)) ≤ dist k p₁ ∧
          Real.pi / (2 * H * (T.scale : ℝ)) ≤ dist k p₂ := by
  let T' := rgKasteleynModeTorus T
  let B := T'.basis
  obtain ⟨p₁x, p₁z⟩ := p₁
  obtain ⟨p₂x, p₂z⟩ := p₂
  obtain ⟨x₁⟩ := p₁x
  obtain ⟨z₁⟩ := p₁z
  obtain ⟨x₂⟩ := p₂x
  obtain ⟨z₂⟩ := p₂z
  obtain ⟨y, hy, hu, hv⟩ := exists_unitTwist_rgPeriodPhases T
    ((B.a : ℝ) * x₁ + B.c * z₁ + Real.pi) ((B.b : ℝ) * x₂ + B.d * z₂ + Real.pi)
  refine ⟨y, hy, ?_⟩
  intro k hk
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨h₁, h₂⟩ := rgMomentumPoint_periodPhases B (rgKasteleynModeShift T y) m
  obtain ⟨hspan₁, hspan₂⟩ := span_le_of_shape T' ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape)
  have hL : 0 < 2 * H * (T.scale : ℝ) := by
    have : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    positivity
  have hπ : ‖(Real.pi : MomentumCircle)‖ = Real.pi := by
    have h := AddCircle.norm_half_period_eq (p := 2 * Real.pi)
    rw [abs_of_pos Real.two_pi_pos, show (2 * Real.pi) / 2 = Real.pi by ring] at h
    exact h
  have hsep (k : FourierTorus) (u v : ℤ) (x z : ℝ)
      (hs : |(u : ℝ)| + |(v : ℝ)| ≤ 2 * H * (T.scale : ℝ))
      (hk : rgPeriodPhase u v k =
        (((u : ℝ) * x + v * z + Real.pi : ℝ) : MomentumCircle)) :
      Real.pi / (2 * H * (T.scale : ℝ)) ≤
        dist k ((x : MomentumCircle), (z : MomentumCircle)) := by
    have h := norm_rgPeriodPhase_sub_le u v k ((x : MomentumCircle), (z : MomentumCircle))
    rw [hk, rgPeriodPhase_coe, AddCircle.coe_add, add_sub_cancel_left, hπ] at h
    apply (div_le_iff₀ hL).mpr
    rw [mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right hs dist_nonneg)
  exact ⟨hsep _ _ _ _ _ hspan₁ (h₁.trans hu), hsep _ _ _ _ _ hspan₂ (h₂.trans hv)⟩

end TiltedIsing.Impl.Transfer
