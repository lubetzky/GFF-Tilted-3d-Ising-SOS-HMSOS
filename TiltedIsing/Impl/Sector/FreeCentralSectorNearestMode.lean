-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorTilt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import TiltedIsing.Impl.Transfer.FreeWeightUniform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Reciprocal modes near singular free boundary characters -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

noncomputable section

/-- Restrict the free momentum to the two torus periods. The second coordinate
in each period is reflected to match the free dispersion (the proof of Lemma 5.41 [`lem:free-central-sector`]). -/
def freeSectorMomentumCharacter (T : RGTorusShape) (k : ℝ × ℝ) : Circle × Circle :=
  (Circle.exp ((T.basis.a : ℝ) * k.1 - (T.basis.c : ℝ) * k.2),
    Circle.exp ((T.basis.b : ℝ) * k.1 - (T.basis.d : ℝ) * k.2))

/-- The inverse transpose of the reflected period basis. -/
def freeSectorReciprocalShift (T : RGTorusShape) (u : ℝ × ℝ) : ℝ × ℝ :=
  (freeSectorLogWeightTilt T u 1, freeSectorLogWeightTilt T u 2)

/-- Lift a momentum of the prescribed character by correcting the two period
phases of the given momentum by principal arguments. -/
def freeSectorCharacterMode (T : RGTorusShape) (θ : Circle × Circle) (p : ℝ × ℝ) : ℝ × ℝ :=
  let ζ := freeSectorMomentumCharacter T p
  p + freeSectorReciprocalShift T
    (Complex.arg (θ.1 / ζ.1 : Circle), Complex.arg (θ.2 / ζ.2 : Circle))

/-- Correction of the period phases yields an exact character mode. -/
theorem freeSectorCharacterMode_spec (T : RGTorusShape) (θ : Circle × Circle) (p : ℝ × ℝ) :
    freeSectorMomentumCharacter T (freeSectorCharacterMode T θ p) = θ := by
  let B := T.basis
  let ζ := freeSectorMomentumCharacter T p
  let u : ℝ × ℝ := (Complex.arg (θ.1 / ζ.1 : Circle), Complex.arg (θ.2 / ζ.2 : Circle))
  have h₁ : (B.a : ℝ) * (freeSectorReciprocalShift T u).1 -
      (B.c : ℝ) * (freeSectorReciprocalShift T u).2 = u.1 := by
    change (B.a : ℝ) * (B.i₁₁ * u.1 + B.i₂₁ * u.2) -
      (B.c : ℝ) * -(B.i₁₂ * u.1 + B.i₂₂ * u.2) = u.1
    linear_combination u.1 * B.right₁₁ + u.2 * B.right₂₁
  have h₂ : (B.b : ℝ) * (freeSectorReciprocalShift T u).1 -
      (B.d : ℝ) * (freeSectorReciprocalShift T u).2 = u.2 := by
    change (B.b : ℝ) * (B.i₁₁ * u.1 + B.i₂₁ * u.2) -
      (B.d : ℝ) * -(B.i₁₂ * u.1 + B.i₂₂ * u.2) = u.2
    linear_combination u.1 * B.right₁₂ + u.2 * B.right₂₂
  apply Prod.ext
  · change Circle.exp ((B.a : ℝ) * (p.1 + (freeSectorReciprocalShift T u).1) -
      (B.c : ℝ) * (p.2 + (freeSectorReciprocalShift T u).2)) = θ.1
    rw [show (B.a : ℝ) * (p.1 + (freeSectorReciprocalShift T u).1) -
      (B.c : ℝ) * (p.2 + (freeSectorReciprocalShift T u).2) =
      ((B.a : ℝ) * p.1 - (B.c : ℝ) * p.2) + u.1 by linear_combination h₁, Circle.exp_add]
    change ζ.1 * Circle.exp (Complex.arg (θ.1 / ζ.1 : Circle)) = θ.1
    rw [Circle.exp_arg, mul_comm, div_mul_cancel]
  · change Circle.exp ((B.b : ℝ) * (p.1 + (freeSectorReciprocalShift T u).1) -
      (B.d : ℝ) * (p.2 + (freeSectorReciprocalShift T u).2)) = θ.2
    rw [show (B.b : ℝ) * (p.1 + (freeSectorReciprocalShift T u).1) -
      (B.d : ℝ) * (p.2 + (freeSectorReciprocalShift T u).2) =
      ((B.b : ℝ) * p.1 - (B.d : ℝ) * p.2) + u.2 by linear_combination h₂, Circle.exp_add]
    change ζ.2 * Circle.exp (Complex.arg (θ.2 / ζ.2 : Circle)) = θ.2
    rw [Circle.exp_arg, mul_comm, div_mul_cancel]

private theorem freeSectorReciprocalShift_norm_le (T : RGTorusShape) (H : ℝ)
    (hshape : rgTorusShapeNorm T ≤ H) (u : ℝ × ℝ) :
    ‖freeSectorReciprocalShift T u‖ ≤ 2 * (H / (T.scale : ℝ)) * ‖u‖ := by
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := torusCut_inverse_bounds T H hshape
  have hu₁ : |u.1| ≤ ‖u‖ := by simpa using norm_fst_le u
  have hu₂ : |u.2| ≤ ‖u‖ := by simpa using norm_snd_le u
  have hH := (abs_nonneg T.basis.i₁₁).trans h₁₁
  have hbound (a b : ℝ) (ha : |a| ≤ H / (T.scale : ℝ)) (hb : |b| ≤ H / (T.scale : ℝ)) :
      |a * u.1 + b * u.2| ≤ 2 * (H / (T.scale : ℝ)) * ‖u‖ := by
    calc
      _ ≤ |a| * |u.1| + |b| * |u.2| := by simpa only [abs_mul] using abs_add_le (a * u.1) (b * u.2)
      _ ≤ H / (T.scale : ℝ) * ‖u‖ + H / (T.scale : ℝ) * ‖u‖ :=
        add_le_add (mul_le_mul ha hu₁ (abs_nonneg _) hH) (mul_le_mul hb hu₂ (abs_nonneg _) hH)
      _ = _ := by ring
  apply norm_prod_le_iff.mpr
  constructor
  · change |T.basis.i₁₁ * u.1 + T.basis.i₂₁ * u.2| ≤ _
    exact hbound _ _ h₁₁ h₂₁
  · change |-(T.basis.i₁₂ * u.1 + T.basis.i₂₂ * u.2)| ≤ _
    rw [abs_neg]
    exact hbound _ _ h₁₂ h₂₂

/-- The phase-corrected momentum is at distance at most \(2H\pi/N\)
from the given lift, for every boundary character. -/
theorem freeSectorCharacterMode_sub_norm_le (T : RGTorusShape) (H : ℝ)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : Circle × Circle) (p : ℝ × ℝ) :
    ‖freeSectorCharacterMode T θ p - p‖ ≤ 2 * H * Real.pi / (T.scale : ℝ) := by
  let ζ := freeSectorMomentumCharacter T p
  let u : ℝ × ℝ := (Complex.arg (θ.1 / ζ.1 : Circle), Complex.arg (θ.2 / ζ.2 : Circle))
  have hu : ‖u‖ ≤ Real.pi := norm_prod_le_iff.mpr
    ⟨Complex.abs_arg_le_pi _, Complex.abs_arg_le_pi _⟩
  have hscale : 0 ≤ H / (T.scale : ℝ) :=
    (abs_nonneg _).trans (torusCut_inverse_bounds T H hshape).1
  change ‖p + freeSectorReciprocalShift T u - p‖ ≤ _
  rw [add_sub_cancel_left]
  calc
    _ ≤ 2 * (H / (T.scale : ℝ)) * ‖u‖ := freeSectorReciprocalShift_norm_le T H hshape u
    _ ≤ 2 * (H / (T.scale : ℝ)) * Real.pi := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

/-- Any lift sufficiently close to the reference momentum has the principal
period differences, so it must be the phase-corrected mode. This gives the
exclusion radius for all other grid points in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
theorem freeSectorCharacterMode_eq_of_close (T : RGTorusShape) (H : ℝ)
    (hshape : rgTorusShapeNorm T ≤ H) (k p : ℝ × ℝ)
    (hclose : ‖k - p‖ < Real.pi / (2 * max 1 H * (T.scale : ℝ))) :
    k = freeSectorCharacterMode T (freeSectorMomentumCharacter T k) p := by
  let B := T.basis
  let n := (T.scale : ℝ)
  let G := max 1 H
  have hn : 0 < n := by
    change 0 < (T.scale : ℝ)
    exact_mod_cast T.scale.pos
  have hG : 0 < G := zero_lt_one.trans_le (le_max_left _ _)
  have hF : rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n)
      ((B.c : ℝ) / n) ((B.d : ℝ) / n) ≤ G := by
    have h := hshape.trans (le_max_right 1 H)
    unfold rgTorusShapeNorm at h
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h
  obtain ⟨ha, hb, hc, hd⟩ := abs_le_rgMatrixFrobenius ((B.a : ℝ) / n) ((B.b : ℝ) / n)
    ((B.c : ℝ) / n) ((B.d : ℝ) / n)
  have hbound (a : ℝ) (h : |a / n| ≤ G) : |a| ≤ G * n := by
    rw [abs_div, abs_of_pos hn] at h
    exact (div_le_iff₀ hn).mp h
  let q := k - p
  let v : ℝ × ℝ :=
    ((B.a : ℝ) * q.1 - (B.c : ℝ) * q.2, (B.b : ℝ) * q.1 - (B.d : ℝ) * q.2)
  have hq₁ : |q.1| ≤ ‖q‖ := by simpa using norm_fst_le q
  have hq₂ : |q.2| ≤ ‖q‖ := by simpa using norm_snd_le q
  have hpair (a b : ℝ) (ha : |a| ≤ G * n) (hb : |b| ≤ G * n) :
      |a * q.1 - b * q.2| < Real.pi := by
    calc
      _ ≤ |a| * |q.1| + |b| * |q.2| := by
        simpa only [sub_zero, zero_sub, abs_neg, abs_mul] using abs_sub_le (a * q.1) 0 (b * q.2)
      _ ≤ G * n * ‖q‖ + G * n * ‖q‖ :=
        add_le_add (mul_le_mul ha hq₁ (abs_nonneg _) (by positivity))
          (mul_le_mul hb hq₂ (abs_nonneg _) (by positivity))
      _ = ‖q‖ * (2 * G * n) := by ring
      _ < _ := (lt_div_iff₀ (by positivity : 0 < 2 * G * n)).mp hclose
  have h₁ := abs_lt.mp (hpair _ _ (hbound _ (ha.trans hF)) (hbound _ (hc.trans hF)))
  have h₂ := abs_lt.mp (hpair _ _ (hbound _ (hb.trans hF)) (hbound _ (hd.trans hF)))
  change -Real.pi < v.1 ∧ v.1 < Real.pi at h₁
  change -Real.pi < v.2 ∧ v.2 < Real.pi at h₂
  have hx : (freeSectorMomentumCharacter T k).1 / (freeSectorMomentumCharacter T p).1 =
      Circle.exp v.1 := by
    simp only [freeSectorMomentumCharacter, ← Circle.exp_sub]
    congr 1
    dsimp only [v, q, Prod.fst_sub, Prod.snd_sub, B]
    ring
  have hy : (freeSectorMomentumCharacter T k).2 / (freeSectorMomentumCharacter T p).2 =
      Circle.exp v.2 := by
    simp only [freeSectorMomentumCharacter, ← Circle.exp_sub]
    congr 1
    dsimp only [v, q, Prod.fst_sub, Prod.snd_sub, B]
    ring
  simp only [freeSectorCharacterMode, hx, hy, Circle.arg_exp h₁.1 h₁.2.le, Circle.arg_exp h₂.1 h₂.2.le]
  have hv : freeSectorReciprocalShift T v = q := by
    apply Prod.ext
    · change B.i₁₁ * ((B.a : ℝ) * q.1 - (B.c : ℝ) * q.2) +
        B.i₂₁ * ((B.b : ℝ) * q.1 - (B.d : ℝ) * q.2) = q.1
      linear_combination q.1 * B.left₁₁ - q.2 * B.left₂₁
    · change -(B.i₁₂ * ((B.a : ℝ) * q.1 - (B.c : ℝ) * q.2) +
        B.i₂₂ * ((B.b : ℝ) * q.1 - (B.d : ℝ) * q.2)) = q.2
      linear_combination -(q.1 * B.left₁₂) + q.2 * B.left₂₂
  rw [hv]
  simp [q]

/-- Principal angular separation is at most π/2 times chordal separation. -/
theorem freeSector_circle_arg_div_le (z w : Circle) :
    |Complex.arg (z / w : Circle)| ≤ (Real.pi / 2) * dist z w := by
  let v := z / w
  let x := Complex.arg (v : ℂ)
  have hx : |x| ≤ Real.pi := Complex.abs_arg_le_pi (v : ℂ)
  have hs := Real.mul_le_sin (by positivity : 0 ≤ |x| / 2)
    (div_le_div_of_nonneg_right hx (by norm_num : (0 : ℝ) ≤ 2))
  have harg : (Circle.exp x : ℂ) = (v : ℂ) := congrArg Subtype.val (Circle.exp_arg v)
  have hnorm : ‖(v : ℂ) - 1‖ = 2 * |Real.sin (x / 2)| := by
    rw [← harg, Circle.coe_exp, mul_comm, Complex.norm_exp_I_mul_ofReal_sub_one]
    simp
  have hdist : ‖(v : ℂ) - 1‖ = dist z w := by
    rw [show dist z w = dist (z : ℂ) (w : ℂ) from rfl, dist_eq_norm]
    have hv : (v : ℂ) - 1 = ((z : ℂ) - (w : ℂ)) / (w : ℂ) := by
      dsimp only [v]
      rw [Circle.coe_div, sub_div, div_self w.coe_ne_zero]
    rw [hv, norm_div, Circle.norm_coe, div_one]
  have hhalf : |x / 2| = |x| / 2 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habs : |Real.sin (x / 2)| = Real.sin (|x| / 2) := by
    rw [← hhalf]
    exact Real.abs_sin_eq_sin_abs_of_abs_le_pi (by rw [hhalf]; linarith [Real.pi_pos])
  rw [habs, hdist] at hnorm
  change |x| ≤ _
  have hpi := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  rw [show Real.pi * (2 / Real.pi * (|x| / 2)) = |x| by field_simp] at hpi
  rw [hnorm]
  convert hpi using 1
  ring

private theorem freeSectorExp_sub_le (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have heq : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, add_sub_cancel, mul_one]
  rw [heq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [mul_comm Complex.I, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y))

private theorem freeSectorDispersion_sub_le (ρ : OpenDensitySimplex) (k p : ℝ × ℝ) :
    ‖freeDispersion (freeWeights ρ) k - freeDispersion (freeWeights ρ) p‖ ≤
      (freeWeights ρ 1 + freeWeights ρ 2) * ‖k - p‖ := by
  let w := freeWeights ρ
  have h₁ : |k.1 - p.1| ≤ ‖k - p‖ := by simpa using norm_fst_le (k - p)
  have h₂ : |k.2 - p.2| ≤ ‖k - p‖ := by simpa using norm_snd_le (k - p)
  rw [show freeDispersion w k - freeDispersion w p =
    (w 1 : ℂ) * (Complex.exp ((k.1 : ℂ) * Complex.I) - Complex.exp ((p.1 : ℂ) * Complex.I)) +
    (w 2 : ℂ) * (Complex.exp ((k.2 : ℂ) * Complex.I) - Complex.exp ((p.2 : ℂ) * Complex.I)) by
      unfold freeDispersion
      ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, w,
    abs_of_pos (Transfer.freeWeights_positive ρ _), add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left ((freeSectorExp_sub_le _ _).trans h₁)
      (Transfer.freeWeights_positive ρ _).le)
    (mul_le_mul_of_nonneg_left ((freeSectorExp_sub_le _ _).trans h₂)
      (Transfer.freeWeights_positive ρ _).le)

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Fix a compact density set and a shape
bound before selecting the constant. At either prescribed free zero, the mode
obtained by correcting the two period phases has eigenvalue norm at most
the character distance times C/N. The estimate includes zero distance. -/
theorem freeSectorCharacterMode_dispersion_le (K : Set OpenDensitySimplex) (hK : IsCompact K)
    (H : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H →
      ∀ ρ ∈ K, ∀ p : ℝ × ℝ, (p = freeFermiMomentum ρ ∨ p = -freeFermiMomentum ρ) →
        ∀ θ : Circle × Circle,
          ‖freeDispersion (freeWeights ρ) (freeSectorCharacterMode T θ p)‖ ≤
            C * dist θ (freeSectorMomentumCharacter T p) / (T.scale : ℝ) := by
  by_cases hne : K.Nonempty
  · have hcont := (Transfer.continuous_freeWeights 1).add (Transfer.continuous_freeWeights 2)
    obtain ⟨ρmax, _, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    let A := freeWeights ρmax 1 + freeWeights ρmax 2
    have hA : 0 < A :=
      add_pos (Transfer.freeWeights_positive ρmax 1) (Transfer.freeWeights_positive ρmax 2)
    refine ⟨A * Real.pi * max 1 H, mul_pos (mul_pos hA Real.pi_pos)
      (zero_lt_one.trans_le (le_max_left _ _)), ?_⟩
    intro T hshape ρ hρ p hp θ
    let ζ := freeSectorMomentumCharacter T p
    let u : ℝ × ℝ := (Complex.arg (θ.1 / ζ.1 : Circle), Complex.arg (θ.2 / ζ.2 : Circle))
    have hθ : ‖u‖ ≤ (Real.pi / 2) * dist θ ζ := by
      rw [Prod.dist_eq]
      refine norm_prod_le_iff.mpr ⟨?_, ?_⟩
      · exact (freeSector_circle_arg_div_le θ.1 ζ.1).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
      · exact (freeSector_circle_arg_div_le θ.2 ζ.2).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
    have hz : freeDispersion (freeWeights ρ) p = 0 := by
      rcases hp with rfl | rfl
      · exact (Transfer.freeDispersion_prescribed_zeros ρ).1
      · exact (Transfer.freeDispersion_prescribed_zeros ρ).2
    have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
    have hscale : 0 ≤ H / (T.scale : ℝ) :=
      (abs_nonneg _).trans (torusCut_inverse_bounds T H hshape).1
    have hsum : freeWeights ρ 1 + freeWeights ρ 2 ≤ A := hmax hρ
    have hd := freeSectorDispersion_sub_le ρ (freeSectorCharacterMode T θ p) p
    rw [hz, sub_zero] at hd
    change _ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * ‖p + freeSectorReciprocalShift T u - p‖ at hd
    rw [add_sub_cancel_left] at hd
    calc
      _ ≤ (freeWeights ρ 1 + freeWeights ρ 2) * ‖freeSectorReciprocalShift T u‖ := hd
      _ ≤ A * ‖freeSectorReciprocalShift T u‖ := mul_le_mul_of_nonneg_right hsum (norm_nonneg _)
      _ ≤ A * (2 * (H / (T.scale : ℝ)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left (freeSectorReciprocalShift_norm_le T H hshape u) hA.le
      _ ≤ A * (2 * (H / (T.scale : ℝ)) * ((Real.pi / 2) * dist θ ζ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ (by positivity)) hA.le
      _ = (A * Real.pi * H) * dist θ ζ / (T.scale : ℝ) := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) dist_nonneg) hn.le
  · exact ⟨1, zero_lt_one, fun _ _ ρ hρ => (hne ⟨ρ, hρ⟩).elim⟩

end

end TiltedIsing.Impl.RG

end
