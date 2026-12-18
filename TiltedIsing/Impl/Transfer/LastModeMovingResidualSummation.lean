-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualNearCell
import TiltedIsing.Impl.Transfer.WitnessLastModeResidualGrid
import Mathlib.Tactic

/-! # Summing the actual residual errors on one stopped shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory

/-- On the actual matched shell, the directional Hessian estimate gives
the residual grid error in the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. The near and exterior terms
use the stopping bound and the physical reciprocal cell radius. The
constants here are for a fixed matching. -/
theorem LastModeMatchedDispersion.residualGrid_le_of_hessian
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {H b B : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hB : 0 ≤ B) :
    ∃ ε K N₀ : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ) (j : ℕ), b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell j →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (x : FourierTorus → ℝ × ℝ), (∀ k, rgFourierProjection (x k) = k) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f ν q := lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν q -
        lastModeGridSmoothLog M.infrared (z j) j q
      let g := lastModePeriodicLogResidual M.infrared (Z j) (z j) j
      (∀ (ν : Fin 2) (q v : ℝ × ℝ) (t : ℝ),
        let p := rgFourierProjection (M.infrared.shell.p ν)
        rgFourierProjection (q + t • v) ≠ p →
          ‖iteratedDeriv 2 (fun u : ℝ => g ν (rgFourierProjection (q + u • v))) t‖ ≤
            (B * |z j| * (Z j)⁻¹) * ‖v‖^2 / dist (rgFourierProjection (q + t • v)) p) →
      ‖(∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
        ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∑ ν : Fin 2, ∫ k, g ν k‖ ≤
      K * |z j| * (Z j)⁻¹ * infraredScale M.infrared.shell j := by
  let L := 2 * Real.pi * H
  let R := 2 * L
  let I := ‖M.infrared.A.symm.toContinuousLinearMap‖
  let C := 1 + 2 * I + L / b
  let d := min (Real.pi / (3 * H)) Real.pi
  let E := ((R + d) / d)^2 / b + 2 * ((2 + d / R) / d)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith [show 0 ≤ I from norm_nonneg _, div_nonneg hL.le hb.le]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨ea, hea, hfar⟩ := M.residualFarCell_le_of_hessian
  obtain ⟨eb, heb, hgrid⟩ := M.residualGrid_eq_neg_cellErrors_of_smallRatios
  obtain ⟨A, N₀, hA, hnear⟩ := M.residualNearCell_le_of_stopping hH.le hR.le hb
  let K := A + 2 * B * L^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  refine ⟨min ea (min eb (1 / 4)), 2 * K * C * E, N₀,
    lt_min hea (lt_min heb (by norm_num)), by dsimp [E]; positivity, ?_⟩
  intro T hshape hN hlarge y j hstop Z z hz x hx _ Γ τ f g hhess
  let s := infraredScale M.infrared.shell j
  let Q := C * s
  let γ := |z j| * (Z j)⁻¹
  let α := K * γ
  let N : ℝ := T.scale
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hγ : 0 ≤ γ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (M.bulk.referenceNormalization_pos j).le)
  have hα : 0 ≤ α := mul_nonneg hK hγ
  have hs : 0 ≤ s := div_nonneg M.infrared.shell.dStar.property.le (by positivity)
  have hstop' : b ≤ N * Q := hstop.trans (by
    change N * s ≤ N * (C * s)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs hC) hNpos.le)
  have houtside : 2 * I * s + L / N ≤ Q := by
    have h := (div_le_iff₀ hNpos).2 (show L ≤ (L / b * s) * N by
      calc
        L = (L / b) * b := by field_simp
        _ ≤ (L / b) * (N * s) := mul_le_mul_of_nonneg_left hstop (by positivity)
        _ = _ := by ring)
    dsimp only [Q, C]
    nlinarith
  have hza : ∀ k ≤ j, |z k| ≤ ea := fun k hk => (hz k hk).trans (min_le_left _ _)
  have hzb : ∀ k ≤ j, |z k| ≤ eb := fun k hk =>
    (hz k hk).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hzc : ∀ k ≤ j, |z k| ≤ 1 / 4 := fun k hk =>
    (hz k hk).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hf := hgrid T hshape hN y j hzb x hx
  change _ - _ = -(∑ ν : Fin 2, ∑ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis)
    (rgKasteleynModeShift T y), lastModeResidualCellError T M.infrared (Z j) (z j) j ν (x k)) at hf
  rw [hf, norm_neg]
  have hsum (ν : Fin 2) :
      ‖∑ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y),
        lastModeResidualCellError T M.infrared (Z j) (z j) j ν (x k)‖ ≤ α * Q * E := by
    let p := rgFourierProjection (M.infrared.shell.p ν)
    let err k := lastModeResidualCellError T M.infrared (Z j) (z j) j ν (x k)
    apply witnessLastMode_residualGrid_sum_le_of_cellErrors (rgKasteleynModeTorus T) hH
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hR
      (mul_nonneg hC₀ hs) hb hα hstop' (rgKasteleynModeShift T y) p err
    · intro k _ hk
      have hd : dist (rgFourierProjection (x k)) p ≤ R / N := by
        rw [hx, le_div_iff₀ hNpos, mul_comm]
        exact hk
      refine (hnear T hshape hN hlarge j hstop hzc ν (x k) hd).trans ?_
      apply div_le_div_of_nonneg_right _ hNpos.le
      simpa only [γ, mul_assoc] using
        mul_le_mul_of_nonneg_right (show A ≤ K from le_add_of_nonneg_right (by positivity)) hγ
    · intro k _ hk _
      have hd : 2 * (L / N) < dist (rgFourierProjection (x k)) p := by
        rw [hx, ← mul_div_assoc, div_lt_iff₀ hNpos, mul_comm (dist k p)]
        exact hk
      have h := hfar T hH.le hshape hN j hza ν (x k)
        (mul_nonneg hB hγ) hd (by simpa only [γ, mul_assoc] using hhess ν (x k))
      rw [hx] at h
      refine h.trans ?_
      have hp : 0 < dist k p := by
        rw [hx] at hd
        exact (by positivity : 0 ≤ 2 * (L / N)).trans_lt hd
      have hfactor : 2 * (B * γ) * (L / N)^2 / dist k p =
          (2 * B * L^2 * γ / N) * (N * dist k p)⁻¹ := by
        field_simp [hNpos.ne', hp.ne']
      rw [hfactor]
      apply mul_le_mul_of_nonneg_right
      · apply div_le_div_of_nonneg_right _ hNpos.le
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hγ
      · positivity
    · intro k _ _ hk
      apply lastMode_residualCellError_eq_zero_of_outside T hshape hN
      rw [hx]
      exact houtside.trans_lt (lt_of_mul_lt_mul_left hk hNpos.le)
  calc
    _ ≤ ∑ ν : Fin 2, ‖∑ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y), lastModeResidualCellError T M.infrared (Z j) (z j) j ν (x k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, α * Q * E := Finset.sum_le_sum fun ν _ => hsum ν
    _ = _ := by rw [Fin.sum_univ_two]; dsimp only [α, Q, γ, s]; ring

/-- The stopped prefix of residual grid errors is of order the common
ratio bound when the directional Hessian has the source majorant at each
shell. The inverse normalization loses at most a factor (4/3) per shell,
which is summable against the dyadic scales. -/
theorem LastModeMatchedDispersion.residualGrid_prefix_le_of_hessian
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) {H b B : ℝ}
    (hH : 0 < H) (hb : 0 < b) (hB : 0 ≤ B) :
    ∃ ε K N₀ : ℝ, 0 < ε ∧ 0 ≤ K ∧ ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) → N₀ ≤ (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ) (J : ℕ), b ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      let Z := M.bulk.referenceNormalization
      let z k := Z (k + 1) / Z k - 1
      (∀ k < J, |z k| ≤ η) →
      ∀ (x : FourierTorus → ℝ × ℝ), (∀ k, rgFourierProjection (x k) = k) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f j ν q := lastModeGridQuadraticLog M.infrared (Z j) (z j) j ν q -
        lastModeGridSmoothLog M.infrared (z j) j q
      let g j := lastModePeriodicLogResidual M.infrared (Z j) (z j) j
      (∀ (j : ℕ), j < J → ∀ (ν : Fin 2) (q v : ℝ × ℝ) (t : ℝ),
        let p := rgFourierProjection (M.infrared.shell.p ν)
        rgFourierProjection (q + t • v) ≠ p →
          ‖iteratedDeriv 2 (fun u : ℝ => g j ν (rgFourierProjection (q + u • v))) t‖ ≤
            (B * |z j| * (Z j)⁻¹) * ‖v‖^2 / dist (rgFourierProjection (q + t • v)) p) →
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
        f j a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
          ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) *
            ∑ j ∈ Finset.range J, ∑ ν : Fin 2, ∫ k, g j ν k‖ ≤ K * η := by
  obtain ⟨ε, K, N₀, hε, hK, hgrid⟩ := M.residualGrid_le_of_hessian hH hb hB
  let d := M.infrared.shell.dStar.1
  have hd : 0 < d := M.infrared.shell.dStar.property
  refine ⟨min ε (1 / 4), 3 * (K * d), N₀, lt_min hε (by norm_num), by positivity, ?_⟩
  intro T hshape hN hlarge y J hstop η hη hηε Z z hz x hx _ Γ τ f g hhess
  let s := infraredScale M.infrared.shell
  have hs (j : ℕ) : 0 ≤ s j := div_nonneg hd.le (by positivity)
  have hstop' (j : ℕ) (hj : j < J) : b ≤ (T.scale : ℝ) * s j := by
    apply hstop.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    exact div_le_div_of_nonneg_left hd.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj.le)
  have hpoint (j : ℕ) (hj : j < J) : (Z j)⁻¹ * s j ≤ d * (2 / 3 : ℝ)^j := by
    have hlo := M.referenceNormalization_lower_of_smallRatios j (fun k hk =>
      (hz k (hk.trans hj)).trans (hηε.trans (min_le_right _ _)))
    refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hlo) (hs j)).trans_eq ?_
    change ((3 / 4 : ℝ)^j)⁻¹ * (d / (2 : ℝ)^j) = _
    rw [div_eq_mul_inv d, ← inv_pow (3 / 4 : ℝ) j, ← inv_pow (2 : ℝ) j, mul_left_comm, ← mul_pow]
    norm_num
  have hgeo : (∑ j ∈ Finset.range J, (2 / 3 : ℝ)^j) ≤ 3 := by
    have he (n : ℕ) : (∑ j ∈ Finset.range n, (2 / 3 : ℝ)^j) = 3 * (1 - (2 / 3 : ℝ)^n) := by
      induction n with
      | zero => norm_num
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [he]
    linarith [show 0 ≤ (2 / 3 : ℝ)^J by positivity]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans
    ((Finset.sum_le_sum (g := fun j => (K * η * d) * (2 / 3 : ℝ)^j) fun j hj => ?_).trans ?_)
  · have hj' := Finset.mem_range.mp hj
    have hratio (k : ℕ) (hk : k ≤ j) : |z k| ≤ ε :=
      (hz k (hk.trans_lt hj')).trans (hηε.trans (min_le_left _ _))
    refine (hgrid T hshape hN hlarge y j (hstop' j hj') hratio x hx (hhess j hj')).trans ?_
    calc
      K * |z j| * (Z j)⁻¹ * s j = (K * |z j|) * ((Z j)⁻¹ * s j) := by ring
      _ ≤ (K * η) * (d * (2 / 3 : ℝ)^j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hz j hj') hK) (hpoint j hj')
          (mul_nonneg (inv_nonneg.mpr (M.bulk.referenceNormalization_pos j).le) (hs j)) (by positivity)
      _ = (K * η * d) * (2 / 3 : ℝ)^j := by ring
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.Transfer
