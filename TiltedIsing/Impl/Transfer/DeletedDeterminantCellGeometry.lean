-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantCellHaar
import Mathlib.Tactic

/-! # Shape-uniform geometry of centered reciprocal cells -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Set

/-- The real lift of a centered reciprocal cell has radius at most
`2π H/N` in the maximum norm (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgCenteredReciprocalLinear_norm_le (T : RGTorusShape) {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) {e : ℝ × ℝ} (he : e ∈ rgCenteredCellCoordinates) :
    ‖rgCenteredReciprocalLinear T.basis e‖ ≤ 2*Real.pi * H / (T.scale : ℝ) := by
  let B := T.basis
  let N : ℝ := T.scale
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  let a := N * B.i₁₁
  let b := N * B.i₁₂
  let c := N * B.i₂₁
  let d := N * B.i₂₂
  have hF : rgMatrixFrobenius a b c d ≤ H :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hshape
  have hentry {u : ℝ} (hu : (N*u)^2 ≤ a^2+b^2+c^2+d^2) : |u| ≤ H/N := by
    have h := (Real.sqrt_le_sqrt hu).trans hF
    rw [Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hN] at h
    exact (le_div_iff₀ hN).mpr (by rwa [mul_comm])
  have ha : |B.i₁₁| ≤ H/N := hentry (by change a^2 ≤ _; nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])
  have hb : |B.i₁₂| ≤ H/N := hentry (by change b^2 ≤ _; nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])
  have hc : |B.i₂₁| ≤ H/N := hentry (by change c^2 ≤ _; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])
  have hd : |B.i₂₂| ≤ H/N := hentry (by change d^2 ≤ _; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])
  have h₁ : |e.1| ≤ 1/2 := abs_le.mpr ⟨he.1.1, he.1.2.le⟩
  have h₂ : |e.2| ≤ 1/2 := abs_le.mpr ⟨he.2.1, he.2.2.le⟩
  have hHN : 0 ≤ H/N := (abs_nonneg _).trans ha
  have hvec (u v : ℝ) (hu : |u| ≤ H/N) (hv : |v| ≤ H/N) :
      |2*Real.pi*u*e.1 + 2*Real.pi*v*e.2| ≤ 2*Real.pi*H/N := by
    calc
      _ ≤ |2*Real.pi*u*e.1| + |2*Real.pi*v*e.2| := abs_add_le _ _
      _ ≤ (2*Real.pi)*(H/N)*(1/2) + (2*Real.pi)*(H/N)*(1/2) := by
        simp only [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)),
          abs_of_pos Real.pi_pos]
        exact add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity)) h₁ (abs_nonneg _) (by positivity))
          (mul_le_mul (mul_le_mul_of_nonneg_left hv (by positivity)) h₂ (abs_nonneg _) (by positivity))
      _ = _ := by ring
  have hcoords : rgCenteredReciprocalLinear B e =
      (2*Real.pi*B.i₁₁*e.1 + 2*Real.pi*B.i₂₁*e.2,
        2*Real.pi*B.i₁₂*e.1 + 2*Real.pi*B.i₂₂*e.2) := by
    unfold rgCenteredReciprocalLinear
    rw [Matrix.toLin_apply]
    simp only [Fin.sum_univ_two, Module.Basis.finTwoProd_zero, Module.Basis.finTwoProd_one,
      Module.Basis.coe_finTwoProd_repr, Matrix.mulVec, dotProduct, rgReciprocalCellMatrix]
    apply Prod.ext <;> simp <;> ring
  rw [show T.basis = B from rfl, hcoords, Prod.norm_def, max_le_iff]
  exact ⟨by simpa [Real.norm_eq_abs] using hvec _ _ ha hc,
    by simpa [Real.norm_eq_abs] using hvec _ _ hb hd⟩

/-- At sufficiently large scale, the real cell fits in the fundamental box
centered at any real lift of its grid point. -/
theorem rgCenteredReciprocalCell_subset_box (T : RGTorusShape) {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) (hN : 2*H < (T.scale : ℝ)) (z : ℝ × ℝ) :
    ((fun e => z + rgCenteredReciprocalLinear T.basis e) '' rgCenteredCellCoordinates) ⊆
      Ioc (z.1-Real.pi) (z.1-Real.pi+2*Real.pi) ×ˢ
        Ioc (z.2-Real.pi) (z.2-Real.pi+2*Real.pi) := by
  intro k hk
  obtain ⟨e, he, rfl⟩ := hk
  have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have h := (rgCenteredReciprocalLinear_norm_le T hshape he).trans_lt
    ((div_lt_iff₀ hNpos).mpr (by nlinarith [mul_lt_mul_of_pos_left hN Real.pi_pos]))
  let v := rgCenteredReciprocalLinear T.basis e
  have h₁ := abs_lt.mp (lt_of_le_of_lt (norm_fst_le v) h)
  have h₂ := abs_lt.mp (lt_of_le_of_lt (norm_snd_le v) h)
  exact ⟨⟨by change z.1-Real.pi < z.1+v.1; linarith [h₁.1],
    by change z.1+v.1 ≤ z.1-Real.pi+2*Real.pi; linarith [h₁.2]⟩,
    ⟨by change z.2-Real.pi < z.2+v.2; linarith [h₂.1],
     by change z.2+v.2 ≤ z.2-Real.pi+2*Real.pi; linarith [h₂.2]⟩⟩

/-- The torus cell integral can be computed in the real lift as soon as
the bounded-shape scale exceeds twice the shape bound. -/
theorem rgIntegral_centeredFourierCell_eq_realLift_of_shape
    (T : RGTorusShape) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H) (hN : 2*H < (T.scale : ℝ))
    (z : ℝ × ℝ) (f : FourierTorus → ℝ) (hf : Measurable f) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    (∫ k in rgCenteredFourierCell T.basis (rgFourierProjection z), f k) =
      ∫ x in ((fun e => z + rgCenteredReciprocalLinear T.basis e) '' rgCenteredCellCoordinates),
        f (rgFourierProjection x) :=
  rgIntegral_centeredFourierCell_eq_realLift T.basis z (z.1-Real.pi) (z.2-Real.pi) f hf
    (rgCenteredReciprocalCell_subset_box T hshape hN z)

/-- The Fourier Haar area of every sufficiently small reciprocal cell is
`(2π)^2/|det B|`, the normalization used in the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]. -/
theorem rgCenteredFourierCell_realVolume_of_shape
    (T : RGTorusShape) {H : ℝ} (hshape : rgTorusShapeNorm T ≤ H) (hN : 2*H < (T.scale : ℝ))
    (k : FourierTorus) :
    letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
    (volume : Measure FourierTorus).real (rgCenteredFourierCell T.basis k) =
      (2*Real.pi)^2 / (rgTorusVolume T : ℝ) := by
  letI : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
  obtain ⟨k₁, k₂⟩ := k
  obtain ⟨a⟩ := k₁
  obtain ⟨b⟩ := k₂
  let z : ℝ × ℝ := (a,b)
  let V := rgCenteredReciprocalLinear T.basis '' rgCenteredCellCoordinates
  let U := (fun e => z + rgCenteredReciprocalLinear T.basis e) '' rgCenteredCellCoordinates
  have hU : U = (fun x => -z + x) ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨e, he, rfl⟩
      exact ⟨e, he, by simp⟩
    · rintro ⟨e, he, hx⟩
      refine ⟨e,he,?_⟩
      change z + rgCenteredReciprocalLinear T.basis e = x
      rw [hx]
      simp
  change (volume : Measure FourierTorus).real (rgCenteredFourierCell T.basis
    (rgFourierProjection z)) = _
  have h := rgIntegral_centeredFourierCell_eq_realLift_of_shape T hshape hN z
    (fun _ => (1:ℝ)) measurable_const
  have h' : (volume : Measure FourierTorus).real (rgCenteredFourierCell T.basis
      (rgFourierProjection z)) = (volume : Measure (ℝ × ℝ)).real U := by
    simpa [U, measureReal_def, integral_const, smul_eq_mul] using h
  rw [h', measureReal_def, hU, measure_preimage_add]
  change (volume (rgCenteredReciprocalLinear T.basis '' rgCenteredCellCoordinates)).toReal = _
  rw [rgCenteredReciprocalCell_volume, ENNReal.toReal_ofReal (by positivity)]
  rfl

/-- A shortest real lift of a Fourier-torus displacement realizes its
quotient distance (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem exists_rgFourierProjection_norm_eq_dist (k p : FourierTorus) :
    ∃ u : ℝ × ℝ, rgFourierProjection u = k - p ∧ ‖u‖ = dist k p := by
  obtain ⟨k₁,k₂⟩ := k
  obtain ⟨p₁,p₂⟩ := p
  obtain ⟨x₁⟩ := k₁
  obtain ⟨x₂⟩ := k₂
  obtain ⟨y₁⟩ := p₁
  obtain ⟨y₂⟩ := p₂
  let P := 2*Real.pi
  let r (v : ℝ) := v - (round (P⁻¹*v) : ℝ)*P
  have hproj (v : ℝ) : (r v : AddCircle P) = v := by
    simp only [r, AddCircle.coe_sub]
    have hzero : (((round (P⁻¹*v) : ℤ) : ℝ) * P : AddCircle P) = 0 := by
      rw [← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero]
    rw [hzero, sub_zero]
  refine ⟨(r (x₁-y₁),r (x₂-y₂)), ?_, ?_⟩
  · apply Prod.ext
    · change (r (x₁-y₁) : AddCircle P) = (x₁ : AddCircle P) - (y₁ : AddCircle P)
      rw [← AddCircle.coe_sub]
      exact hproj _
    · change (r (x₂-y₂) : AddCircle P) = (x₂ : AddCircle P) - (y₂ : AddCircle P)
      rw [← AddCircle.coe_sub]
      exact hproj _
  · rw [Prod.norm_def, Prod.dist_eq, Real.norm_eq_abs, Real.norm_eq_abs]
    congr 1
    · change |r (x₁-y₁)| = dist (x₁ : AddCircle P) (y₁ : AddCircle P)
      rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]
    · change |r (x₂-y₂)| = dist (x₂ : AddCircle P) (y₂ : AddCircle P)
      rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq]

/-- A real displacement of maximum norm at most π has its original norm
on the Fourier torus. -/
theorem rgFourierProjection_dist_eq_norm_of_le_pi (z u : ℝ × ℝ) (hu : ‖u‖ ≤ Real.pi) :
    dist (rgFourierProjection (z+u)) (rgFourierProjection z) = ‖u‖ := by
  let P := 2*Real.pi
  rw [Prod.dist_eq, Prod.norm_def]
  congr 1
  · change dist (((z.1+u.1 : ℝ)) : AddCircle P) (z.1 : AddCircle P) = ‖u.1‖
    rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left, Real.norm_eq_abs]
    apply (AddCircle.norm_coe_eq_abs_iff P (by dsimp [P]; positivity)).mpr
    have hp : |P|/2 = Real.pi := by dsimp [P]; rw [abs_of_pos (by positivity)]; ring
    rw [hp, ← Real.norm_eq_abs]
    exact (norm_fst_le _).trans hu
  · change dist (((z.2+u.2 : ℝ)) : AddCircle P) (z.2 : AddCircle P) = ‖u.2‖
    rw [dist_eq_norm, ← AddCircle.coe_sub, add_sub_cancel_left, Real.norm_eq_abs]
    apply (AddCircle.norm_coe_eq_abs_iff P (by dsimp [P]; positivity)).mpr
    have hp : |P|/2 = Real.pi := by dsimp [P]; rw [abs_of_pos (by positivity)]; ring
    rw [hp, ← Real.norm_eq_abs]
    exact (norm_snd_le _).trans hu

end TiltedIsing.Impl.Transfer
