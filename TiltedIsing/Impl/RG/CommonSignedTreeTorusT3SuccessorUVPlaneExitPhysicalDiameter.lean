-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOuterWeight
public import TiltedIsing.Impl.Lozenge.GeometryTorusCutCoordinates
import Mathlib.Tactic

/-! # The torus diameter bound from the shape norm

`UVPlaneTorusDiameterBound H (2 * H)`: on a torus whose shape norm is at most `H`, every coset of
the period lattice (in the Kasteleyn mode coordinates) has a lift of sup norm at most `2 * H * n`,
`n = T.scale`; hence the quotient diameter `finiteVolumeJetDiameter` of every tuple is at most
`2 * H * n`.

Proof. The first Frobenius term of `rgTorusShapeNorm T` bounds every entry of the period basis by
`H * n`. A point `y` of the plane is `s u + t v` with `u, v` the basis columns and `(s, t)` the
real coordinates given by the inverse; subtracting `⌊s⌋ u + ⌊t⌋ v` from `y` leaves
`{s} u + {t} v`, of sup norm at most `|u|∞ + |v|∞ ≤ 2 H n`. The Kasteleyn coordinates flip the
sign of the second entry and do not change sup norms.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Lozenge

/-- The shape norm is nonnegative. -/
theorem rgTorusShapeNorm_nonneg' (T : RGTorusShape) : 0 ≤ rgTorusShapeNorm T := by
  unfold rgTorusShapeNorm rgMatrixFrobenius
  positivity

/-- The first Frobenius term of the shape norm bounds every basis entry by `H * n`. -/
theorem rgTorus_basis_entry_le {T : RGTorusShape} {H : ℝ} (hT : rgTorusShapeNorm T ≤ H) :
    |(T.basis.a : ℝ)| ≤ H * (T.scale : ℝ) ∧ |(T.basis.b : ℝ)| ≤ H * (T.scale : ℝ) ∧
      |(T.basis.c : ℝ)| ≤ H * (T.scale : ℝ) ∧ |(T.basis.d : ℝ)| ≤ H * (T.scale : ℝ) := by
  have hn : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have h2 : 0 ≤ rgMatrixFrobenius (((T.scale : ℕ) : ℝ) * T.basis.i₁₁)
      (((T.scale : ℕ) : ℝ) * T.basis.i₁₂) (((T.scale : ℕ) : ℝ) * T.basis.i₂₁)
      (((T.scale : ℕ) : ℝ) * T.basis.i₂₂) := Real.sqrt_nonneg _
  have hs : rgMatrixFrobenius ((T.basis.a : ℝ) / ((T.scale : ℕ) : ℝ))
      ((T.basis.b : ℝ) / ((T.scale : ℕ) : ℝ)) ((T.basis.c : ℝ) / ((T.scale : ℕ) : ℝ))
      ((T.basis.d : ℝ) / ((T.scale : ℕ) : ℝ)) ≤ H := by
    unfold rgTorusShapeNorm at hT
    linarith
  obtain ⟨h₁, h₂, h₃, h₄⟩ := abs_le_rgMatrixFrobenius ((T.basis.a : ℝ) / ((T.scale : ℕ) : ℝ))
      ((T.basis.b : ℝ) / ((T.scale : ℕ) : ℝ)) ((T.basis.c : ℝ) / ((T.scale : ℕ) : ℝ))
      ((T.basis.d : ℝ) / ((T.scale : ℕ) : ℝ))
  have hentry (a : ℝ) (ha : |a / (T.scale : ℝ)| ≤ H) : |a| ≤ H * (T.scale : ℝ) := by
    rw [abs_div, abs_of_pos hn, div_le_iff₀ hn] at ha
    exact ha
  exact ⟨hentry _ (h₁.trans hs), hentry _ (h₂.trans hs), hentry _ (h₃.trans hs),
    hentry _ (h₄.trans hs)⟩

/-- Every coset of the period lattice in the Kasteleyn mode coordinates has a lift whose entries
are bounded by sums of the absolute values of the basis entries. -/
theorem torusFirstStepModePeriodLattice_exists_small_lift (T : RGTorusShape)
    (q : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) :
    ∃ x : ℤ × ℤ, (x : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) = q ∧
      |(x.1 : ℝ)| ≤ |(T.basis.a : ℝ)| + |(T.basis.b : ℝ)| ∧
        |(x.2 : ℝ)| ≤ |(T.basis.c : ℝ)| + |(T.basis.d : ℝ)| := by
  induction q using QuotientAddGroup.induction_on with
  | H x =>
    set B := T.basis with hB
    set y2 : ℝ := -(x.2 : ℝ) with hy2
    set s : ℝ := B.i₁₁ * (x.1 : ℝ) + B.i₁₂ * y2 with hs
    set t : ℝ := B.i₂₁ * (x.1 : ℝ) + B.i₂₂ * y2 with ht
    have e1 : (x.1 : ℝ) = s * B.a + t * B.b := by
      rw [hs, ht]
      linear_combination (-(x.1 : ℝ)) * B.left₁₁ + (-y2) * B.left₁₂
    have e2 : y2 = s * B.c + t * B.d := by
      rw [hs, ht]
      linear_combination (-(x.1 : ℝ)) * B.left₂₁ + (-y2) * B.left₂₂
    set m : ℤ := ⌊s⌋ with hm
    set k : ℤ := ⌊t⌋ with hk
    refine ⟨(x.1 - m * B.a - k * B.b, x.2 + m * B.c + k * B.d), ?_, ?_, ?_⟩
    · rw [QuotientAddGroup.eq]
      have h1 : (B.a, B.c) ∈ rgPeriodLattice B :=
        AddSubgroup.subset_closure ⟨0, by simp⟩
      have h2 : (B.b, B.d) ∈ rgPeriodLattice B :=
        AddSubgroup.subset_closure ⟨1, by simp⟩
      have h1' : (B.a, -B.c) ∈ torusFirstStepModePeriodLattice T :=
        ⟨(B.a, B.c), h1, by simp [torusFirstStepModeCoordinates]⟩
      have h2' : (B.b, -B.d) ∈ torusFirstStepModePeriodLattice T :=
        ⟨(B.b, B.d), h2, by simp [torusFirstStepModeCoordinates]⟩
      have := add_mem (zsmul_mem h1' m) (zsmul_mem h2' k)
      convert this using 1
      ext <;> simp <;> ring
    · have hf1 : 0 ≤ Int.fract s := Int.fract_nonneg s
      have hf1' : Int.fract s < 1 := Int.fract_lt_one s
      have hf2 : 0 ≤ Int.fract t := Int.fract_nonneg t
      have hf2' : Int.fract t < 1 := Int.fract_lt_one t
      have hval : (((x.1 - m * B.a - k * B.b : ℤ)) : ℝ) =
          Int.fract s * B.a + Int.fract t * B.b := by
        rw [Int.fract, Int.fract]
        push_cast
        rw [hm, hk]
        linear_combination e1
      rw [hval]
      calc |Int.fract s * (B.a : ℝ) + Int.fract t * (B.b : ℝ)|
          ≤ |Int.fract s * (B.a : ℝ)| + |Int.fract t * (B.b : ℝ)| := abs_add_le _ _
        _ = Int.fract s * |(B.a : ℝ)| + Int.fract t * |(B.b : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hf1, abs_of_nonneg hf2]
        _ ≤ 1 * |(B.a : ℝ)| + 1 * |(B.b : ℝ)| := by
          gcongr
        _ = _ := by ring
    · have hf1 : 0 ≤ Int.fract s := Int.fract_nonneg s
      have hf1' : Int.fract s < 1 := Int.fract_lt_one s
      have hf2 : 0 ≤ Int.fract t := Int.fract_nonneg t
      have hf2' : Int.fract t < 1 := Int.fract_lt_one t
      have hval : (((x.2 + m * B.c + k * B.d : ℤ)) : ℝ) =
          -(Int.fract s * B.c + Int.fract t * B.d) := by
        rw [Int.fract, Int.fract]
        push_cast
        rw [hm, hk]
        have : (x.2 : ℝ) = -y2 := by rw [hy2]; ring
        rw [this]
        linear_combination (-1 : ℝ) * e2
      rw [hval, abs_neg]
      calc |Int.fract s * (B.c : ℝ) + Int.fract t * (B.d : ℝ)|
          ≤ |Int.fract s * (B.c : ℝ)| + |Int.fract t * (B.d : ℝ)| := abs_add_le _ _
        _ = Int.fract s * |(B.c : ℝ)| + Int.fract t * |(B.d : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hf1, abs_of_nonneg hf2]
        _ ≤ 1 * |(B.c : ℝ)| + 1 * |(B.d : ℝ)| := by
          gcongr
        _ = _ := by ring

/-- **The torus diameter bound.** On every torus of shape norm at most `H`, the quotient diameter of
every tuple of the period quotient is at most `2 * H * T.scale`. -/
theorem uvPlaneTorusDiameterBound_two (H : ℝ) : UVPlaneTorusDiameterBound H (2 * H) := by
  intro T hT n x
  have hH : 0 ≤ H := (rgTorusShapeNorm_nonneg' T).trans hT
  obtain ⟨ha, hb, hc, hd⟩ := rgTorus_basis_entry_le hT
  have hn : (0 : ℝ) ≤ (T.scale : ℝ) := by positivity
  have hbound : 0 ≤ 2 * H * (T.scale : ℝ) := by positivity
  have hdist (p : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) :
      finiteVolumeJetDistance (torusFirstStepModePeriodLattice T) p ≤ 2 * H * (T.scale : ℝ) := by
    obtain ⟨z, hz, h1, h2⟩ := torusFirstStepModePeriodLattice_exists_small_lift T p
    rw [← hz]
    refine (finiteVolumeJetDistance_le_lift _ z).trans ?_
    unfold rgIntegerDisplacement
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · simp only
      linarith
    · simp only
      linarith
  have hsup : (Finset.univ.sup fun ij : Fin n × Fin n =>
      Real.toNNReal (finiteVolumeJetDistance (torusFirstStepModePeriodLattice T)
        (x ij.1 - x ij.2))) ≤ (2 * H * (T.scale : ℝ)).toNNReal := by
    apply Finset.sup_le
    intro ij _
    exact Real.toNNReal_le_toNNReal (hdist _)
  unfold finiteVolumeJetDiameter
  have := NNReal.coe_le_coe.mpr hsup
  rw [Real.coe_toNNReal _ hbound] at this
  calc _ ≤ 2 * H * (T.scale : ℝ) := this
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3
