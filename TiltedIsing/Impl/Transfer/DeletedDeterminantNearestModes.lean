-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic

/-! # Nearest modes of the shifted reciprocal grid -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical

/-- The nearest-point condition on the actual finite shifted reciprocal grid
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). Ties are allowed. -/
def IsNearestRgMomentum (B : RGPeriodBasis) (θ : ℝ × ℝ) (p k : FourierTorus) : Prop :=
  k ∈ rgMomentumGrid B θ ∧ ∀ l ∈ rgMomentumGrid B θ, dist k p ≤ dist l p

/-- Every shifted reciprocal grid has a nearest mode to every point. -/
theorem exists_isNearestRgMomentum (B : RGPeriodBasis) (θ : ℝ × ℝ) (p : FourierTorus) :
    ∃ k, IsNearestRgMomentum B θ p k :=
  (rgMomentumGrid B θ).exists_min_image (fun k => dist k p)
    ⟨_, rgMomentumPoint_mem_rgMomentumGrid B θ 0⟩

private theorem rgPeriodBasis_entry_bounds (T : RGTorusShape) {H : ℝ}
    (hH : rgTorusShapeNorm T ≤ H) :
    |(T.basis.a : ℝ)| ≤ H * (T.scale : ℝ) ∧ |(T.basis.b : ℝ)| ≤ H * (T.scale : ℝ) ∧
    |(T.basis.c : ℝ)| ≤ H * (T.scale : ℝ) ∧ |(T.basis.d : ℝ)| ≤ H * (T.scale : ℝ) := by
  let N : ℝ := T.scale
  let a := (T.basis.a : ℝ) / N
  let b := (T.basis.b : ℝ) / N
  let c := (T.basis.c : ℝ) / N
  let d := (T.basis.d : ℝ) / N
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hF : rgMatrixFrobenius a b c d ≤ H := by
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hH
  have hentry {u : ℝ} (hu : u ^ 2 ≤ a^2 + b^2 + c^2 + d^2) :
      |u| ≤ rgMatrixFrobenius a b c d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hu
  have hscale (u : ℝ) (hu : |u / N| ≤ H) : |u| ≤ H * N := by
    rw [abs_div, abs_of_pos hN] at hu
    exact (div_le_iff₀ hN).mp hu
  exact ⟨hscale _ ((hentry (by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])).trans hF),
    hscale _ ((hentry (by linarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])).trans hF),
    hscale _ ((hentry (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])).trans hF),
    hscale _ ((hentry (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])).trans hF)⟩

private noncomputable def rgMomentumLift (B : RGPeriodBasis) (θ : ℝ × ℝ) (m : ℤ × ℤ) :
    ℝ × ℝ :=
  (B.i₁₁ * (2 * Real.pi * m.1 + θ.1) + B.i₂₁ * (2 * Real.pi * m.2 + θ.2),
   B.i₁₂ * (2 * Real.pi * m.1 + θ.1) + B.i₂₂ * (2 * Real.pi * m.2 + θ.2))

private theorem reciprocal_displacement_bounds (B : RGPeriodBasis) (θ : ℝ × ℝ)
    (m n : ℤ × ℤ) (j₁ j₂ : ℤ) :
    let P := 2 * Real.pi
    let x := (rgMomentumLift B θ m).1 - (rgMomentumLift B θ n).1 - j₁ * P
    let y := (rgMomentumLift B θ m).2 - (rgMomentumLift B θ n).2 - j₂ * P
    (B.a : ℝ) * x + (B.c : ℝ) * y =
      P * ((m.1 - n.1 - (B.a * j₁ + B.c * j₂) : ℤ) : ℝ) ∧
    (B.b : ℝ) * x + (B.d : ℝ) * y =
      P * ((m.2 - n.2 - (B.b * j₁ + B.d * j₂) : ℤ) : ℝ) := by
  dsimp only
  constructor
  · push_cast
    calc
      _ = (B.i₁₁ * B.a + B.i₁₂ * B.c) * (2 * Real.pi * ((m.1 : ℝ) - n.1)) +
          (B.i₂₁ * B.a + B.i₂₂ * B.c) * (2 * Real.pi * ((m.2 : ℝ) - n.2)) -
          2 * Real.pi * ((B.a : ℝ) * j₁ + (B.c : ℝ) * j₂) := by
            simp only [rgMomentumLift]
            ring
      _ = _ := by rw [B.right₁₁, B.right₂₁]; ring
  · push_cast
    calc
      _ = (B.i₁₁ * B.b + B.i₁₂ * B.d) * (2 * Real.pi * ((m.1 : ℝ) - n.1)) +
          (B.i₂₁ * B.b + B.i₂₂ * B.d) * (2 * Real.pi * ((m.2 : ℝ) - n.2)) -
          2 * Real.pi * ((B.b : ℝ) * j₁ + (B.d : ℝ) * j₂) := by
            simp only [rgMomentumLift]
            ring
      _ = _ := by rw [B.right₁₂, B.right₂₂]; ring

/-- Distinct points in the shifted reciprocal grid of a bounded-shape torus
are separated by a constant times the inverse torus scale (eq. (5.41) [`eq:finite-mixed-source-kernel`]).
The estimate uses the standard maximum product metric on the two circles. -/
theorem rgMomentumGrid_dist_ge_of_ne (T : RGTorusShape) {H : ℝ} (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : ℝ × ℝ)
    {k l : FourierTorus} (hk : k ∈ rgMomentumGrid T.basis θ)
    (hl : l ∈ rgMomentumGrid T.basis θ) (hne : k ≠ l) :
    Real.pi / (H * (T.scale : ℝ)) ≤ dist k l := by
  obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hl
  let B := T.basis
  let P := 2 * Real.pi
  let dx := (rgMomentumLift B θ m).1 - (rgMomentumLift B θ n).1
  let dy := (rgMomentumLift B θ m).2 - (rgMomentumLift B θ n).2
  let i := round (P⁻¹ * dx)
  let j := round (P⁻¹ * dy)
  let x := dx - (i : ℝ) * P
  let y := dy - (j : ℝ) * P
  let D := dist (rgMomentumPoint B θ m) (rgMomentumPoint B θ n)
  let L := H * (T.scale : ℝ)
  have hL : 0 < L := mul_pos hH (by exact_mod_cast T.scale.pos)
  have hdx : dist (rgMomentumPoint B θ m).1 (rgMomentumPoint B θ n).1 = |x| := by
    rw [dist_eq_norm]
    change ‖((rgMomentumLift B θ m).1 : AddCircle P) -
      ((rgMomentumLift B θ n).1 : AddCircle P)‖ = _
    rw [← AddCircle.coe_sub, AddCircle.norm_eq]
  have hdy : dist (rgMomentumPoint B θ m).2 (rgMomentumPoint B θ n).2 = |y| := by
    rw [dist_eq_norm]
    change ‖((rgMomentumLift B θ m).2 : AddCircle P) -
      ((rgMomentumLift B θ n).2 : AddCircle P)‖ = _
    rw [← AddCircle.coe_sub, AddCircle.norm_eq]
  have hx : |x| ≤ D := hdx.symm.le.trans (le_max_left _ _)
  have hy : |y| ≤ D := hdy.symm.le.trans (le_max_right _ _)
  have hD : 0 ≤ D := dist_nonneg
  obtain ⟨ha, hb, hc, hd⟩ := rgPeriodBasis_entry_bounds T hshape
  obtain ⟨h1, h2⟩ := reciprocal_displacement_bounds B θ m n i j
  have hboundary {u v : ℝ} (hu : |u| ≤ L) (hv : |v| ≤ L)
      {I : ℤ} (hI : I ≠ 0) (h : u * x + v * y = P * (I : ℝ)) :
      Real.pi / L ≤ D := by
    have hI' : (1 : ℝ) ≤ |(I : ℝ)| := by
      rcases lt_or_gt_of_ne hI with hI' | hI'
      · have hh : (I : ℝ) ≤ -1 := by exact_mod_cast (show I ≤ -1 by omega)
        rw [abs_of_nonpos (by linarith)]
        linarith
      · have hh : (1 : ℝ) ≤ (I : ℝ) := by exact_mod_cast (show 1 ≤ I by omega)
        rw [abs_of_nonneg (by linarith)]
        exact hh
    have hP : 0 ≤ P := by dsimp [P]; positivity
    have hsize : P ≤ 2 * (L * D) := by
      calc
        P ≤ P * |(I : ℝ)| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hI' hP
        _ = |u*x + v*y| := by rw [h, abs_mul, abs_of_nonneg hP]
        _ ≤ |u| * |x| + |v| * |y| := by simpa only [abs_mul] using abs_add_le (u*x) (v*y)
        _ ≤ L * D + L * D :=
          add_le_add (mul_le_mul hu hx (abs_nonneg _) hL.le) (mul_le_mul hv hy (abs_nonneg _) hL.le)
        _ = _ := by ring
    apply (div_le_iff₀ hL).2
    dsimp [P] at hsize
    nlinarith
  by_cases hI : m.1 - n.1 - (B.a * i + B.c * j) = 0
  swap
  · exact hboundary ha hc hI h1
  by_cases hJ : m.2 - n.2 - (B.b * i + B.d * j) = 0
  swap
  · exact hboundary hb hd hJ h2
  exfalso
  have h1' : (B.a : ℝ) * x + (B.c : ℝ) * y = 0 := by simpa only [hI, Int.cast_zero, mul_zero] using h1
  have h2' : (B.b : ℝ) * x + (B.d : ℝ) * y = 0 := by simpa only [hJ, Int.cast_zero, mul_zero] using h2
  have hx0 : x = 0 := by
    calc
      x = (B.a * B.i₁₁ + B.b * B.i₂₁) * x +
          (B.c * B.i₁₁ + B.d * B.i₂₁) * y := by rw [B.left₁₁, B.left₂₁]; ring
      _ = B.i₁₁ * ((B.a : ℝ) * x + B.c * y) + B.i₂₁ * (B.b * x + B.d * y) := by ring
      _ = 0 := by rw [h1', h2']; ring
  have hy0 : y = 0 := by
    calc
      y = (B.a * B.i₁₂ + B.b * B.i₂₂) * x +
          (B.c * B.i₁₂ + B.d * B.i₂₂) * y := by rw [B.left₁₂, B.left₂₂]; ring
      _ = B.i₁₂ * ((B.a : ℝ) * x + B.c * y) + B.i₂₂ * (B.b * x + B.d * y) := by ring
      _ = 0 := by rw [h1', h2']; ring
  exact hne (Prod.ext (dist_eq_zero.mp (by simpa only [hx0, abs_zero] using hdx))
    (dist_eq_zero.mp (by simpa only [hy0, abs_zero] using hdy)))

/-- Every unselected grid point stays at least half the mesh separation from
a zero with a distinguished nearest grid point. This covers nearest-mode
ties and exact zero modes (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem dist_ge_of_ne_nearestRgMomentum (T : RGTorusShape) {H : ℝ} (hH : 0 < H)
    (hshape : rgTorusShapeNorm T ≤ H) (θ : ℝ × ℝ) {p k l : FourierTorus}
    (hk : IsNearestRgMomentum T.basis θ p k) (hl : l ∈ rgMomentumGrid T.basis θ)
    (hne : k ≠ l) :
    Real.pi / (2 * (H * (T.scale : ℝ))) ≤ dist l p := by
  have hsep := rgMomentumGrid_dist_ge_of_ne T hH hshape θ hk.1 hl hne
  have htri := dist_triangle k p l
  rw [dist_comm p l] at htri
  have hk' := hk.2 l hl
  rw [mul_comm 2, ← div_div]
  linarith

private theorem rgPeriodBasis_inverse_entry_bounds (T : RGTorusShape) {H : ℝ}
    (hH : rgTorusShapeNorm T ≤ H) :
    |T.basis.i₁₁| ≤ H / (T.scale : ℝ) ∧ |T.basis.i₁₂| ≤ H / (T.scale : ℝ) ∧
    |T.basis.i₂₁| ≤ H / (T.scale : ℝ) ∧ |T.basis.i₂₂| ≤ H / (T.scale : ℝ) := by
  let N : ℝ := T.scale
  let a := N * T.basis.i₁₁
  let b := N * T.basis.i₁₂
  let c := N * T.basis.i₂₁
  let d := N * T.basis.i₂₂
  have hN : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hF : rgMatrixFrobenius a b c d ≤ H :=
    (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans hH
  have hentry {u : ℝ} (hu : u ^ 2 ≤ a^2 + b^2 + c^2 + d^2) :
      |u| ≤ rgMatrixFrobenius a b c d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hu
  have hscale (u : ℝ) (hu : |N * u| ≤ H) : |u| ≤ H / N := by
    rw [abs_mul, abs_of_pos hN] at hu
    exact (le_div_iff₀ hN).mpr (by rwa [mul_comm])
  exact ⟨hscale _ ((hentry (by linarith [sq_nonneg b, sq_nonneg c, sq_nonneg d])).trans hF),
    hscale _ ((hentry (by linarith [sq_nonneg a, sq_nonneg c, sq_nonneg d])).trans hF),
    hscale _ ((hentry (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg d])).trans hF),
    hscale _ ((hentry (by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c])).trans hF)⟩

/-- The shifted reciprocal grid covers the Fourier torus with radius
`2π H / N` when the shape norm is at most `H`. The proof rounds the two
coordinates of the target after applying the transposed period matrix
(Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem exists_rgMomentumGrid_dist_le (T : RGTorusShape) {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) (θ : ℝ × ℝ) (p : FourierTorus) :
    ∃ k ∈ rgMomentumGrid T.basis θ, dist k p ≤ (2 * Real.pi) * (H / (T.scale : ℝ)) := by
  obtain ⟨p₁, p₂⟩ := p
  obtain ⟨x⟩ := p₁
  obtain ⟨y⟩ := p₂
  let P := 2 * Real.pi
  let B := T.basis
  let u := (B.a : ℝ) * x + B.c * y
  let v := (B.b : ℝ) * x + B.d * y
  let i := round ((u - θ.1) / P)
  let j := round ((v - θ.2) / P)
  let e := P * (i : ℝ) + θ.1 - u
  let f := P * (j : ℝ) + θ.2 - v
  let L := H / (T.scale : ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  have hround (z t : ℝ) :
      |P * (round ((z - t) / P) : ℝ) + t - z| ≤ P / 2 := by
    rw [show P * (round ((z - t) / P) : ℝ) + t - z =
      P * ((round ((z - t) / P) : ℝ) - (z - t) / P) by field_simp [hP.ne']; ring,
      abs_mul, abs_of_pos hP, abs_sub_comm]
    simpa only [div_eq_mul_inv, one_div, one_mul] using
      mul_le_mul_of_nonneg_left (abs_sub_round ((z - t) / P)) hP.le
  have he : |e| ≤ P / 2 := hround u θ.1
  have hf : |f| ≤ P / 2 := hround v θ.2
  obtain ⟨ha, hb, hc, hd⟩ := rgPeriodBasis_inverse_entry_bounds T hshape
  have hL : 0 ≤ L := (abs_nonneg _).trans ha
  have hcomb {a b : ℝ} (ha : |a| ≤ L) (hb : |b| ≤ L) : |a*e + b*f| ≤ P * L := by
    calc
      _ ≤ |a| * |e| + |b| * |f| := by simpa only [abs_mul] using abs_add_le (a*e) (b*f)
      _ ≤ L * (P / 2) + L * (P / 2) :=
        add_le_add (mul_le_mul ha he (abs_nonneg _) hL) (mul_le_mul hb hf (abs_nonneg _) hL)
      _ = _ := by ring
  let k := rgMomentumPoint B θ (i, j)
  refine ⟨k, rgMomentumPoint_mem_rgMomentumGrid B θ (i,j), ?_⟩
  change max (dist k.1 (x : AddCircle P)) (dist k.2 (y : AddCircle P)) ≤ P * L
  apply max_le
  · have hx : (rgMomentumLift B θ (i,j)).1 - x = B.i₁₁ * e + B.i₂₁ * f := by
      dsimp [rgMomentumLift, e, f, u, v]
      calc
        _ = B.i₁₁ * e + B.i₂₁ * f +
            (B.a * B.i₁₁ + B.b * B.i₂₁ - 1) * x + (B.c * B.i₁₁ + B.d * B.i₂₁) * y := by
              dsimp [e, f, u, v]
              ring
        _ = _ := by rw [B.left₁₁, B.left₂₁]; ring
    rw [dist_eq_norm]
    change ‖((rgMomentumLift B θ (i,j)).1 : AddCircle P) - (x : AddCircle P)‖ ≤ _
    rw [← AddCircle.coe_sub, hx]
    exact QuotientAddGroup.norm_mk_le_norm.trans (by simpa only [Real.norm_eq_abs] using hcomb ha hc)
  · have hy : (rgMomentumLift B θ (i,j)).2 - y = B.i₁₂ * e + B.i₂₂ * f := by
      dsimp [rgMomentumLift, e, f, u, v]
      calc
        _ = B.i₁₂ * e + B.i₂₂ * f +
            (B.a * B.i₁₂ + B.b * B.i₂₂) * x + (B.c * B.i₁₂ + B.d * B.i₂₂ - 1) * y := by
              dsimp [e, f, u, v]
              ring
        _ = _ := by rw [B.left₁₂, B.left₂₂]; ring
    rw [dist_eq_norm]
    change ‖((rgMomentumLift B θ (i,j)).2 : AddCircle P) - (y : AddCircle P)‖ ≤ _
    rw [← AddCircle.coe_sub, hy]
    exact QuotientAddGroup.norm_mk_le_norm.trans (by simpa only [Real.norm_eq_abs] using hcomb hb hd)

/-- At scales where the covering radius is less than half the distance
between the two zeros, their selected momenta are distinct (Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem nearestRgMomentum_ne_of_separated_zeros (T : RGTorusShape) {H : ℝ}
    (hshape : rgTorusShapeNorm T ≤ H) (θ : ℝ × ℝ) {p₁ p₂ k₁ k₂ : FourierTorus}
    (hsep : 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) < dist p₁ p₂)
    (h₁ : IsNearestRgMomentum T.basis θ p₁ k₁) (h₂ : IsNearestRgMomentum T.basis θ p₂ k₂) :
    k₁ ≠ k₂ := by
  intro heq
  subst k₂
  obtain ⟨m₁, hm₁, hc₁⟩ := exists_rgMomentumGrid_dist_le T hshape θ p₁
  obtain ⟨m₂, hm₂, hc₂⟩ := exists_rgMomentumGrid_dist_le T hshape θ p₂
  have hnear₁ := (h₁.2 m₁ hm₁).trans hc₁
  have hnear₂ := (h₂.2 m₂ hm₂).trans hc₂
  have htri := dist_triangle p₁ k₁ p₂
  rw [dist_comm p₁ k₁] at htri
  linarith

/-- Exact grid zeros are necessarily selected by a nearest-point rule. After
deleting the modes nearest to the two zeros, the determinant is nonzero and
its logarithm is the sum used in the quadrature argument (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem deletedDeterminant_log_eq_sum_of_nearestRgMomentum (B : RGPeriodBasis)
    (θ : ℝ × ℝ) (D : FourierTorus → ℂ) {p₁ p₂ k₁ k₂ : FourierTorus}
    (hzero : ∀ p, D p = 0 → p = p₁ ∨ p = p₂)
    (h₁ : IsNearestRgMomentum B θ p₁ k₁) (h₂ : IsNearestRgMomentum B θ p₂ k₂) :
    deletedDeterminant B θ D k₁ k₂ ≠ 0 ∧
      Real.log ‖deletedDeterminant B θ D k₁ k₂‖ =
        ∑ p ∈ rgMomentumGrid B θ \ {k₁, k₂}, Real.log ‖D p‖ := by
  have hn : ∀ p ∈ rgMomentumGrid B θ \ {k₁, k₂}, D p ≠ 0 := by
    intro p hp hD
    obtain ⟨hpGrid, hpDel⟩ := Finset.mem_sdiff.mp hp
    rcases hzero p hD with hp₁ | hp₂ <;> subst p
    · have hd : dist k₁ p₁ = 0 := le_antisymm
        ((h₁.2 p₁ hpGrid).trans_eq (dist_self _)) dist_nonneg
      have heq := dist_eq_zero.mp hd
      exact hpDel (Finset.mem_insert.mpr (Or.inl heq.symm))
    · have hd : dist k₂ p₂ = 0 := le_antisymm
        ((h₂.2 p₂ hpGrid).trans_eq (dist_self _)) dist_nonneg
      exact hpDel (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (dist_eq_zero.mp hd).symm))
  constructor
  · exact Finset.prod_ne_zero_iff.mpr hn
  · rw [deletedDeterminant, norm_prod]
    exact Real.log_prod (fun p hp => norm_ne_zero_iff.mpr (hn p hp))

end TiltedIsing.Impl.Transfer
