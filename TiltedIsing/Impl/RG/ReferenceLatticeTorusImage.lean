-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTorusGreen
public import TiltedIsing.Impl.RG.ReferenceDensityTorusGreen

@[expose] public section

namespace TiltedIsing.Impl.RG

open Filter MeasureTheory
open scoped FourierTransform Topology

private theorem referenceLatticeSqrt_add_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hcross : 0 ≤ Real.sqrt a * Real.sqrt b :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    Real.sqrt (a + b) ≤ Real.sqrt ((Real.sqrt a + Real.sqrt b) ^ 2) := by
      apply Real.sqrt_le_sqrt
      nlinarith [sq_nonneg (Real.sqrt a + Real.sqrt b), hcross]
    _ = Real.sqrt a + Real.sqrt b := by
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-- An image series converges whenever its lattice displacements satisfy a positive
coercive bound. This is the analytic summability step for general period lattices. -/
theorem referenceLatticeShellImageSeries_summable_of_coercive
    (χ : ReferenceLatticeProfile) (h : ℤ) (chirality : Bool) (x : ℝ × ℝ)
    (v : ℤ × ℤ → ℝ × ℝ) (a : ℝ) (ha : 0 < a)
    (hgeom : ∀ n : ℤ × ℤ,
      a * momentumNorm ((n.1 : ℝ), (n.2 : ℝ)) ≤
        momentumNorm (x + v n) + momentumNorm x) :
    Summable (fun n : ℤ × ℤ => referenceDensityTorusImageSign n *
      shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
        (x + v n)) := by
  obtain ⟨C, c, hC, hc, hdec⟩ := referenceLatticeShellProfilePropagator_inverse_fourier_decay χ
  let s : ℝ := (2 : ℝ) ^ h
  let s' : ℝ := s * a
  have hs : 0 < s := by dsimp [s]; positivity
  have hs' : 0 < s' := by dsimp [s']; positivity
  let nr (n : ℤ × ℤ) : ℝ × ℝ := ((n.1 : ℝ), (n.2 : ℝ))
  have harg (n : ℤ × ℤ) :
      s' * momentumNorm (nr n) ≤
        s * momentumNorm (x + v n) + s * momentumNorm x := by
    dsimp [s']
    calc
      _ = s * (a * momentumNorm (nr n)) := by ring
      _ ≤ s * (momentumNorm (x + v n) + momentumNorm x) :=
        mul_le_mul_of_nonneg_left (hgeom n) hs.le
      _ = _ := by ring
  have hsqrt (n : ℤ × ℤ) :
      Real.sqrt (s' * momentumNorm (nr n)) ≤
        Real.sqrt (s * momentumNorm (x + v n)) +
          Real.sqrt (s * momentumNorm x) := by
    calc
      _ ≤ Real.sqrt (s * momentumNorm (x + v n) + s * momentumNorm x) :=
        Real.sqrt_le_sqrt (harg n)
      _ ≤ _ := referenceLatticeSqrt_add_le _ _
        (mul_nonneg hs.le (momentumNorm_nonneg _))
        (mul_nonneg hs.le (momentumNorm_nonneg _))
  let D : ℝ := C * s * Real.exp (c * Real.sqrt (s * momentumNorm x))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hmajor : Summable (fun n : ℤ × ℤ => D * Real.exp
      (-c * Real.sqrt (s' * momentumNorm (nr n)))) := by
    obtain ⟨K, hK, hsum⟩ := infrared_exp_sqrt_lattice_sum c s' hc hs'
    obtain ⟨hsum, _⟩ := hsum s' hs' le_rfl
    exact hsum.mul_left D
  have hdom (n : ℤ × ℤ) :
      ‖referenceDensityTorusImageSign n *
          shellInverseFourierInterpolation
            (referenceLatticeShellProfilePropagator χ h chirality) (x + v n)‖ ≤
        D * Real.exp (-c * Real.sqrt (s' * momentumNorm (nr n))) := by
    have hsign : ‖referenceDensityTorusImageSign n‖ = 1 := by
      by_cases hn : Even (n.1 + n.2) <;>
        simp [referenceDensityTorusImageSign, hn]
    have hp := hdec h chirality (x + v n)
    have hexp : Real.exp (-c * Real.sqrt (s * momentumNorm (x + v n))) ≤
        Real.exp (c * Real.sqrt (s * momentumNorm x)) *
          Real.exp (-c * Real.sqrt (s' * momentumNorm (nr n))) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hsqrt n]
    calc
      _ = ‖shellInverseFourierInterpolation
            (referenceLatticeShellProfilePropagator χ h chirality) (x + v n)‖ := by
              rw [norm_mul, hsign, one_mul]
      _ ≤ C * s * Real.exp (-c * Real.sqrt (s * momentumNorm (x + v n))) := by
              simpa [s] using hp
      _ ≤ C * s * (Real.exp (c * Real.sqrt (s * momentumNorm x)) *
            Real.exp (-c * Real.sqrt (s' * momentumNorm (nr n)))) :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by dsimp [D]; ring
  have hnormsum : Summable (fun n : ℤ × ℤ =>
      ‖referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation
          (referenceLatticeShellProfilePropagator χ h chirality) (x + v n)‖) :=
    hmajor.of_nonneg_of_le (fun _ => norm_nonneg _) hdom
  exact hnormsum.of_norm

/-- An invertible period matrix yields an absolutely convergent shell image series. -/
theorem referenceLatticeShellImageSeries_summable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    Summable (fun n : ℤ × ℤ => referenceDensityTorusImageSign n *
      shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
        (x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)))) := by
  let E := referenceLatticeEntrySum B⁻¹ + 1
  have hE : 0 < E := by
    dsimp [E, referenceLatticeEntrySum]
    positivity
  let K := Real.sqrt 2 * E * Real.sqrt 2
  have hK : 0 < K := by dsimp [K]; positivity
  apply referenceLatticeShellImageSeries_summable_of_coercive χ h chirality x
    (fun n => referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ))) K⁻¹ (inv_pos.mpr hK)
  intro n
  let u : ℝ × ℝ := ((n.1 : ℝ), (n.2 : ℝ))
  let v := referenceLatticeMatrixApply B u
  have hinv : referenceLatticeMatrixApply B⁻¹ v = u := by
    rw [show v = referenceLatticeMatrixApply B u from rfl,
      referenceLatticeMatrixApply_mul, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
      referenceLatticeMatrixApply_one]
  have hcoord := referenceLatticeMatrixApply_abs_le B⁻¹ v
  rw [hinv] at hcoord
  have hnorm : ‖u‖ ≤ E * momentumNorm v := by
    rw [Prod.norm_def]
    apply max_le
    · rw [Real.norm_eq_abs]
      exact hcoord.1.trans (by dsimp [E]; nlinarith [momentumNorm_nonneg v])
    · rw [Real.norm_eq_abs]
      exact hcoord.2.trans (by dsimp [E]; nlinarith [momentumNorm_nonneg v])
  have hu : momentumNorm u ≤ K * ‖v‖ := by
    calc
      _ ≤ Real.sqrt 2 * ‖u‖ := momentumNorm_le_sqrt_two_mul_productNorm u
      _ ≤ Real.sqrt 2 * (E * momentumNorm v) :=
        mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt 2 * (E * (Real.sqrt 2 * ‖v‖)) := by
        gcongr
        exact momentumNorm_le_sqrt_two_mul_productNorm v
      _ = _ := by dsimp [K]; ring
  have htriangle : ‖v‖ ≤ momentumNorm (x + v) + momentumNorm x := by
    have hv : v = (x + v) - x := by abel
    calc
      _ = ‖(x + v) - x‖ := congrArg norm hv
      _ ≤ ‖x + v‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (momentumProductNorm_le _) (momentumProductNorm_le _)
  exact le_trans ((inv_mul_le_iff₀ hK).2 (by simpa [mul_comm] using hu)) htriangle

/-- The reflected antiperiodic image periodization of a planar shell. -/
noncomputable def referenceLatticeTorusShellImageKernel
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ × ℤ, referenceDensityTorusImageSign n *
    shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
      (-x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)))

/-- The reflected image series converges absolutely. -/
theorem referenceLatticeShellImageSeries_reflected_summable
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    Summable (fun n : ℤ × ℤ => referenceDensityTorusImageSign n *
      shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
        (-x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)))) :=
  referenceLatticeShellImageSeries_summable χ B hB h chirality (-x)

/-- A shell below a vanishing cumulative cutoff has zero multiplier. -/
theorem referenceLatticeShellPropagator_zero_of_scaleCutoff_zero
    (χ : ReferenceLatticeProfile) (q : ℤ × ℤ → ℝ × ℝ) (h H : ℤ) (hh : h ≤ H)
    (chirality : Bool) (k : ℤ × ℤ)
    (hz : referenceLatticeScaleCutoff χ q H k = 0) :
    referenceLatticeShellPropagator χ q h chirality k = 0 := by
  have hmono : referenceLatticeScaleCutoff χ q h k ≤ referenceLatticeScaleCutoff χ q H k := by
    unfold referenceLatticeScaleCutoff
    apply χ.chi_antitone
    change momentumNorm ((2 : ℝ)^(-H) * (q k).1, (2 : ℝ)^(-H) * (q k).2) ≤
      momentumNorm ((2 : ℝ)^(-h) * (q k).1, (2 : ℝ)^(-h) * (q k).2)
    rw [momentumNorm_scale (q k) _ (by positivity), momentumNorm_scale (q k) _ (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (zpow_le_zpow_right₀ (by norm_num) (neg_le_neg hh)) (momentumNorm_nonneg (q k))
  have hnonneg (j : ℤ) : 0 ≤ referenceLatticeScaleCutoff χ q j k :=
    (χ.chi_mem_unitInterval _).1
  have hz' : referenceLatticeScaleCutoff χ q h k = 0 :=
    le_antisymm (hmono.trans_eq hz) (hnonneg h)
  have hsh := referenceLatticeShellCutoff_nonneg χ q h k
  rw [referenceLatticeShellCutoff, hz'] at hsh
  have hz'' : referenceLatticeScaleCutoff χ q (h - 1) k = 0 := by
    linarith [hnonneg (h - 1)]
  simp [referenceLatticeShellPropagator, referenceLatticeShellCutoff, hz', hz'']

/-- A shell at or below the ultraviolet cutoff vanishes outside the retained modes. -/
theorem referenceLatticeShellPropagator_zero_off_retained
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (N : ℕ)
    (h : ℤ) (hh : h ≤ N) (chirality : Bool) (k : ℤ × ℤ)
    (hk : k ∉ referenceLatticeRetainedModeSet χ B N) :
    referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B) h chirality k = 0 := by
  apply referenceLatticeShellPropagator_zero_of_scaleCutoff_zero χ _ h N hh
  have hz : referenceLatticeCutoffMultiplier χ B N k = 0 := by
    by_contra hn
    exact hk hn
  simpa [referenceLatticeScaleCutoff, referenceLatticeCutoffMultiplier,
    referenceDensityPhysicalCutoffScale, referenceDensityUVScale, zpow_neg, zpow_natCast] using hz

/-- Reversing the image index relates the reflected and unreflected conventions. -/
theorem referenceLatticeTorusShellImageKernel_eq_neg_unreflected
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    referenceLatticeTorusShellImageKernel χ B h chirality x =
      -∑' n : ℤ × ℤ, referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
          (x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ))) := by
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  let f (n : ℤ × ℤ) : ℂ := referenceDensityTorusImageSign n *
    shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
      (x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)))
  have hterm (n : ℤ × ℤ) :
      referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
          (-x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ))) = -f (e n) := by
    have he : e n = -n := by ext <;> simp [e]
    have harg : -x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)) =
        -(x + referenceLatticeMatrixApply B (((e n).1 : ℝ), ((e n).2 : ℝ))) := by
      rw [he]
      ext <;> simp [referenceLatticeMatrixApply] <;> ring
    rw [harg, shellInverseFourierInterpolation_odd_of_odd _
      (referenceLatticeShellProfilePropagator_odd χ h chirality)]
    have hs : referenceDensityTorusImageSign (e n) = referenceDensityTorusImageSign n := by
      rw [he, referenceDensityTorusImageSign_neg]
    dsimp [f]
    rw [hs]
    ring
  unfold referenceLatticeTorusShellImageKernel
  calc
    (∑' n : ℤ × ℤ, _) = ∑' n : ℤ × ℤ, -f (e n) := by
      apply tsum_congr; exact hterm
    _ = -(∑' n : ℤ × ℤ, f (e n)) := tsum_neg
    _ = -(∑' n : ℤ × ℤ, f n) := by rw [e.tsum_eq f]

/-- The honeycomb-profile image kernel on a square period lattice is the square kernel. -/
theorem referenceLatticeTorusShellImageKernel_smul_one_eq (L : ℝ) (hL : 0 < L)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) :
    referenceLatticeTorusShellImageKernel referenceLatticeHoneycombProfile
        (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) h chirality x =
      referenceDensityTorusShellImageKernel L hL h chirality x := by
  unfold referenceLatticeTorusShellImageKernel referenceDensityTorusShellImageKernel
  apply tsum_congr
  intro n
  have hmatrix : referenceLatticeMatrixApply (L • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      ((n.1 : ℝ), (n.2 : ℝ)) = (L * (n.1 : ℝ), L * (n.2 : ℝ)) := by
    ext <;> simp [referenceLatticeMatrixApply]
  rw [hmatrix]
  rfl

/-- Image signs multiply under lattice translation. -/
theorem referenceLattice_imageSign_add (n m : ℤ × ℤ) :
    referenceDensityTorusImageSign (n + m) =
      referenceDensityTorusImageSign n * referenceDensityTorusImageSign m := by
  simp only [referenceDensityTorusImageSign, Prod.fst_add, Prod.snd_add]
  have he : n.1 + m.1 + (n.2 + m.2) = (n.1 + n.2) + (m.1 + m.2) := by ring
  simp only [he, Int.even_add]
  split_ifs <;> simp_all

/-- Translating by a period multiplies the image kernel by its antiperiodic sign. -/
theorem referenceLatticeTorusShellImageKernel_add_period
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ℤ) (chirality : Bool) (x : ℝ × ℝ) (m : ℤ × ℤ) :
    referenceLatticeTorusShellImageKernel χ B h chirality
        (x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ))) =
      referenceDensityTorusImageSign m * referenceLatticeTorusShellImageKernel χ B h chirality x := by
  let f (n : ℤ × ℤ) : ℂ := referenceDensityTorusImageSign n *
    shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
      (-(x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ))) +
        referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)))
  change (∑' n, f n) = _
  rw [← (Equiv.addRight m).tsum_eq f]
  have ht (n : ℤ × ℤ) : f (n + m) = referenceDensityTorusImageSign m *
      (referenceDensityTorusImageSign n *
        shellInverseFourierInterpolation (referenceLatticeShellProfilePropagator χ h chirality)
          (-x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)))) := by
    have ha : -(x + referenceLatticeMatrixApply B ((m.1 : ℝ), (m.2 : ℝ))) +
        referenceLatticeMatrixApply B (((n + m).1 : ℝ), ((n + m).2 : ℝ)) =
        -x + referenceLatticeMatrixApply B ((n.1 : ℝ), (n.2 : ℝ)) := by
      ext <;> simp [referenceLatticeMatrixApply] <;> ring
    simp only [f, ha, referenceLattice_imageSign_add]
    ring
  change (∑' n : ℤ × ℤ, f (n + m)) = _
  simp_rw [ht, tsum_mul_left]
  rfl

/-- The antiperiodic image sign has unit norm. -/
theorem referenceLattice_imageSign_norm (m : ℤ × ℤ) :
    ‖referenceDensityTorusImageSign m‖ = 1 := by
  simp only [referenceDensityTorusImageSign]
  split_ifs <;> simp

/-- Every coordinate pair has an integer translate in the unit Euclidean ball. -/
theorem referenceLattice_centered_representative (u : ℝ × ℝ) :
    ∃ (v : ℝ × ℝ) (m : ℤ × ℤ),
      u = v + ((m.1 : ℝ), (m.2 : ℝ)) ∧ momentumNorm v ≤ 1 := by
  let m : ℤ × ℤ := (⌊u.1 + 1 / 2⌋, ⌊u.2 + 1 / 2⌋)
  let v : ℝ × ℝ := (u.1 - m.1, u.2 - m.2)
  have h₁ := Int.floor_le (u.1 + 1 / 2)
  have h₂ := Int.lt_floor_add_one (u.1 + 1 / 2)
  have h₃ := Int.floor_le (u.2 + 1 / 2)
  have h₄ := Int.lt_floor_add_one (u.2 + 1 / 2)
  have hv₁ : |v.1| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [v, m] at *
    constructor <;> linarith
  have hv₂ : |v.2| ≤ 1 / 2 := by
    apply abs_le.mpr
    dsimp [v, m] at *
    constructor <;> linarith
  refine ⟨v, m, ?_, ?_⟩
  · ext <;> simp [v] 
  · unfold momentumNorm
    apply (Real.sqrt_le_iff).2
    constructor <;> try norm_num
    have := sq_abs v.1
    have := sq_abs v.2
    nlinarith [sq_nonneg (|v.1| - 1 / 2), sq_nonneg (|v.2| - 1 / 2)]

end TiltedIsing.Impl.RG
