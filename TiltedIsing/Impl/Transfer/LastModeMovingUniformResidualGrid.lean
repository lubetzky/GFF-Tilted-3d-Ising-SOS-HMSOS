-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingResidualStoppedGrid
import TiltedIsing.Impl.Transfer.WitnessLastModeResidualGrid
import Mathlib.Tactic

/-! # Uniform centered-cell quadrature for the stopped Gaussian logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory

/-- Uniform quadrature error for the actual residual on one matched shell
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_residualGrid_le_of_chart
    (F : DressedDispersionSourceExactZeroFamily) {H b : ℝ}
    (hH : 0 < H) (hb : 0 < b) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv F.toSmall a →
      D.shell.D = physicalDressedDispersion (F.physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter (F.physicalSetup a) ∧
        D.shell.p 1 = physicalDispersionMinusCenter (F.physicalSetup a)) →
      D.shell.dStar.1 = F.s₀.1 → D.shell.chi = F.source.chart.chi →
      ∀ (Z : ℕ → ℝ), Z 0 = 1 → (∀ k, 0 < Z k) →
      ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ) (j : ℕ), b ≤ (T.scale : ℝ) * infraredScale D.shell j →
      let z k := Z (k + 1) / Z k - 1
      (∀ k ≤ j, |z k| ≤ ε) →
      ∀ (x : FourierTorus → ℝ × ℝ), (∀ k, rgFourierProjection (x k) = k) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f ν q := lastModeGridQuadraticLog D (Z j) (z j) j ν q -
        lastModeGridSmoothLog D (z j) j q
      let g := lastModePeriodicLogResidual D (Z j) (z j) j
      ‖(∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
        ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∑ ν : Fin 2, ∫ k, g ν k‖ ≤
      K * |z j| * (Z j)⁻¹ * infraredScale D.shell j := by
  let L := 2 * Real.pi * H
  let R := 2 * L
  let Ainv := 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹
  have hI : 0 ≤ Ainv :=
    mul_nonneg (by norm_num) (inv_nonneg.mpr (dressedSourceAdaptedLinearLowerConstant_pos F.toSmall).le)
  let C := 1 + 2 * Ainv + L / b
  let d := min (Real.pi / (3 * H)) Real.pi
  let E := ((R + d) / d)^2 / b + 2 * ((2 + d / R) / d)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  have hC : 1 ≤ C := by
    dsimp only [C]
    linarith [hI, div_nonneg hL.le hb.le]
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  obtain ⟨ea, hea, B, hBpos, hhess⟩ := lastMode_planarResidual_hessian_of_chart F
  obtain ⟨eb, heb, B₀, hB₀, hreg⟩ := lastMode_residual_regular_of_chart F
  have hB := hBpos.le
  let A := 2 * B₀ * (R + L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := A + 2 * B * L^2
  have hK : 0 ≤ K := add_nonneg hA (by positivity)
  refine ⟨min ea (min eb (1 / 4)), 2 * K * C * E,
    lt_min hea (lt_min heb (by norm_num)), by dsimp [E]; positivity, ?_⟩
  intro a D hCoord hSymbol hCenter hscale hchi Z hZ₀ hZ T hshape hN y j hstop z hz x hx _ Γ τ f g
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ Ainv := by
    rw [hCoord]
    exact dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall a
  have hregular := hreg a D hCoord hSymbol hCenter hscale Z hZ₀ hZ
  have hhessian := lastMode_periodicResidual_hessian_of_planar D Z hZ hB
    (hhess a D hCoord hSymbol hCenter hscale hchi Z hZ₀ hZ)
  let s := infraredScale D.shell j
  let Q := C * s
  let γ := |z j| * (Z j)⁻¹
  let α := K * γ
  let N : ℝ := T.scale
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hγ : 0 ≤ γ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hZ j).le)
  have hα : 0 ≤ α := mul_nonneg hK hγ
  have hs : 0 ≤ s := div_nonneg D.shell.dStar.property.le (by positivity)
  have hstop' : b ≤ N * Q := hstop.trans (by
    change N * s ≤ N * (C * s)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs hC) hNpos.le)
  have houtside : 2 * Ainv * s + L / N ≤ Q := by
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
  let G := rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
  have hf : (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
      ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∑ ν : Fin 2, ∫ k, g ν k =
      -(∑ ν : Fin 2, ∑ k ∈ G,
        lastModeResidualCellError T D (Z j) (z j) j ν (x k)) := by
    have hgrid := lastMode_flavourGrid_sum_eq_centeredReciprocalGrid T y D.shell.p f
    change (∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) =
      ∑ ν : Fin 2, ∑ k ∈ G, g ν k at hgrid
    rw [hgrid, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro ν _
    exact lastMode_residualGrid_sub_integral_eq_neg_cellErrors T hshape hN y D
      (Z j) (z j) j ν ((hregular j hzb ν).1) x hx
  rw [hf, norm_neg]
  have hsum (ν : Fin 2) :
      ‖∑ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y),
        lastModeResidualCellError T D (Z j) (z j) j ν (x k)‖ ≤ α * Q * E := by
    let p := rgFourierProjection (D.shell.p ν)
    let err k := lastModeResidualCellError T D (Z j) (z j) j ν (x k)
    obtain ⟨hcont, hdiff, hpt⟩ := hregular j hzb ν
    apply witnessLastMode_residualGrid_sum_le_of_cellErrors (rgKasteleynModeTorus T) hH
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hR
      (mul_nonneg hC₀ hs) hb hα hstop' (rgKasteleynModeShift T y) p err
    · intro k _ hk
      have hd : dist (rgFourierProjection (x k)) p ≤ R / N := by
        rw [hx, le_div_iff₀ hNpos, mul_comm]
        exact hk
      have hnear := lastMode_residualCellError_near_le_of_pointwise T D hshape
        hH.le hN (hZ j) hB₀.le j ν (x k) hd hpt
      refine hnear.trans ?_
      change 2 * B₀ * |z j| * (Z j)⁻¹ * ((R + L) / N) ≤ K * γ / N
      calc
        _ = (A * γ) / N := by dsimp only [A, γ]; ring
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hγ) hNpos.le
    · intro k _ hk _
      have hd : 2 * (L / N) < dist (rgFourierProjection (x k)) p := by
        rw [hx, ← mul_div_assoc, div_lt_iff₀ hNpos, mul_comm (dist k p)]
        exact hk
      have h := lastMode_residualFarCell_le_of_regular_and_hessian D (Z j) (z j) T hH.le hshape hN j ν (x k)
        (mul_nonneg hB hγ) hcont hdiff hd
        (by simpa only [γ, mul_assoc] using hhessian j hza ν (x k))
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
      have hrad : 2 * ‖D.A.symm.toContinuousLinearMap‖ * s ≤ 2 * Ainv * s :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hInv (by norm_num)) hs
      have hsumrad : 2 * ‖D.A.symm.toContinuousLinearMap‖ * s + L / N ≤
          2 * Ainv * s + L / N := add_le_add hrad le_rfl
      exact hsumrad.trans_lt (houtside.trans_lt (lt_of_mul_lt_mul_left hk hNpos.le))
  calc
    _ ≤ ∑ ν : Fin 2, ‖∑ k ∈ rgMomentumGrid (rgKasteleynModeBasis T.basis)
        (rgKasteleynModeShift T y), lastModeResidualCellError T D (Z j) (z j) j ν (x k)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _ : Fin 2, α * Q * E := Finset.sum_le_sum fun ν _ => hsum ν
    _ = _ := by rw [Fin.sum_univ_two]; dsimp only [α, Q, γ, s]; ring

/-- Uniform centered-cell estimate for the exact normalized prefix. -/
theorem lastMode_residualGrid_prefix_le_of_chart
    (F : DressedDispersionSourceExactZeroFamily) {H b : ℝ}
    (hH : 0 < H) (hb : 0 < b) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      (D : AdaptedInfraredCutoffData),
      D.A = dressedSourceAdaptedCoordinateEquiv F.toSmall a →
      D.shell.D = physicalDressedDispersion (F.physicalSetup a) →
      (D.shell.p 0 = physicalDispersionPlusCenter (F.physicalSetup a) ∧
        D.shell.p 1 = physicalDispersionMinusCenter (F.physicalSetup a)) →
      D.shell.dStar.1 = F.s₀.1 → D.shell.chi = F.source.chart.chi →
      ∀ (Z : ℕ → ℝ), Z 0 = 1 → (∀ k, 0 < Z k) →
      ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
      ∀ (y : Fin 3 → ℂ) (J : ℕ), b ≤ (T.scale : ℝ) * infraredScale D.shell J →
      ∀ η : ℝ, 0 ≤ η → η ≤ ε →
      let z k := Z (k + 1) / Z k - 1
      (∀ k < J, |z k| ≤ η) →
      ∀ (x : FourierTorus → ℝ × ℝ), (∀ k, rgFourierProjection (x k) = k) →
      let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
      let Γ := torusFirstStepModePeriodLattice T
      let τ := finiteVolumeBBFFlavorTwist D.shell.p
        (torusFirstStepOrientationCharacter y)⁻¹
      let f j ν q := lastModeGridQuadraticLog D (Z j) (z j) j ν q -
        lastModeGridSmoothLog D (z j) j q
      let g j := lastModePeriodicLogResidual D (Z j) (z j) j
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
        f j a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
          ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) *
            ∑ j ∈ Finset.range J, ∑ ν : Fin 2, ∫ k, g j ν k‖ ≤ K * η := by
  obtain ⟨ε, K, hε, hK, hgrid⟩ := lastMode_residualGrid_le_of_chart F hH hb
  let d := F.s₀.1
  have hd : 0 < d := F.s₀.property
  refine ⟨min ε (1 / 4), 3 * (K * d), lt_min hε (by norm_num), by positivity, ?_⟩
  intro a D hCoord hSymbol hCenter hscale hchi Z hZ₀ hZ T hshape hN y J hstop η hη hηε z hz x hx _ Γ τ f g
  have hgrid := hgrid a D hCoord hSymbol hCenter hscale hchi Z hZ₀ hZ
  let s := infraredScale D.shell
  have hs_eq (j : ℕ) : s j = d / (2 : ℝ)^j := by dsimp [s, infraredScale]; rw [hscale]
  have hs (j : ℕ) : 0 ≤ s j := by rw [hs_eq]; positivity
  have hstop' (j : ℕ) (hj : j < J) : b ≤ (T.scale : ℝ) * s j := by
    apply hstop.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    change s J ≤ s j
    rw [hs_eq, hs_eq]
    exact div_le_div_of_nonneg_left hd.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj.le)
  have hpoint (j : ℕ) (hj : j < J) : (Z j)⁻¹ * s j ≤ d * (2 / 3 : ℝ)^j := by
    have hlo := lastMode_referenceNormalization_lower_of_smallRatios Z hZ₀ hZ j (fun k hk =>
      (hz k (hk.trans hj)).trans (hηε.trans (min_le_right _ _)))
    refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hlo) (hs j)).trans_eq ?_
    rw [hs_eq]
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
    refine (hgrid T hshape hN y j (hstop' j hj') hratio x hx).trans ?_
    calc
      K * |z j| * (Z j)⁻¹ * s j = (K * |z j|) * ((Z j)⁻¹ * s j) := by ring
      _ ≤ (K * η) * (d * (2 / 3 : ℝ)^j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hz j hj') hK) (hpoint j hj')
          (mul_nonneg (inv_nonneg.mpr (hZ j).le) (hs j)) (by positivity)
      _ = (K * η * d) * (2 / 3 : ℝ)^j := by ring
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (by ring)

/-- Centered-cell estimate at one shell of the matched dispersion. -/
theorem lastMode_residualGrid_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H b : ℝ}
    (hH : 0 < H) (hb : 0 < b) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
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
      ‖(∑ a : FiniteVolumeBBFGrid Γ, f a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
        ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * ∑ ν : Fin 2, ∫ k, g ν k‖ ≤
      K * |z j| * (Z j)⁻¹ * infraredScale M.infrared.shell j := by
  obtain ⟨ε, K, hε, hK, h⟩ := lastMode_residualGrid_le_of_chart F hH hb
  refine ⟨ε, K, hε, hK, ?_⟩
  intro a β δ w Dk M hphys hchi
  have hs := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hphys)
  have hscale : M.infrared.shell.dStar.1 = F.s₀.1 := by
    change M.infrared.shell.dStar.1 = (F.physicalSetup a).s0.1
    simpa only [infraredScale, pow_zero, div_one] using hs
  have hch : M.infrared.shell.chi = F.source.chart.chi := by rw [hchi, hphys]; rfl
  have hZ₀ : M.bulk.referenceNormalization 0 = 1 := by
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  exact h a M.infrared (lastMode_matchedAdaptedCoordinateEquiv_eq F a M hphys)
    (M.infrared_symbol_eq.trans (congrArg physicalDressedDispersion hphys))
    ⟨M.center_eq.1.trans (M.plus_eq.trans (congrArg physicalDispersionPlusCenter hphys)),
      M.center_eq.2.trans (M.minus_eq.trans (congrArg physicalDispersionMinusCenter hphys))⟩
    hscale hch M.bulk.referenceNormalization hZ₀ M.bulk.referenceNormalization_pos

/-- Centered-cell estimate on the stopped prefix of the matched dispersion. -/
theorem lastMode_residualGrid_prefix_le_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) {H b : ℝ}
    (hH : 0 < H) (hb : 0 < b) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ (a : DressedSourceParameter F.s₀.1 F.bStar)
      {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
      (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup a →
      M.infrared.shell.chi = M.physical.chi →
      ∀ (T : RGTorusShape),
      rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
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
      ‖(∑ j ∈ Finset.range J, ∑ a : FiniteVolumeBBFGrid Γ,
        f j a.1 (finiteVolumeBBFGridMomentum Γ τ a)) -
          ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) *
            ∑ j ∈ Finset.range J, ∑ ν : Fin 2, ∫ k, g j ν k‖ ≤ K * η := by
  obtain ⟨ε, K, hε, hK, h⟩ := lastMode_residualGrid_prefix_le_of_chart F hH hb
  refine ⟨ε, K, hε, hK, ?_⟩
  intro a β δ w Dk M hphys hchi
  have hs := M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.1) hphys)
  have hscale : M.infrared.shell.dStar.1 = F.s₀.1 := by
    change M.infrared.shell.dStar.1 = (F.physicalSetup a).s0.1
    simpa only [infraredScale, pow_zero, div_one] using hs
  have hch : M.infrared.shell.chi = F.source.chart.chi := by rw [hchi, hphys]; rfl
  have hZ₀ : M.bulk.referenceNormalization 0 = 1 := by
    rw [M.bulk.referenceNormalization_eq_flow, M.bulk.flow.referenceNormalization_zero]
  exact h a M.infrared (lastMode_matchedAdaptedCoordinateEquiv_eq F a M hphys)
    (M.infrared_symbol_eq.trans (congrArg physicalDressedDispersion hphys))
    ⟨M.center_eq.1.trans (M.plus_eq.trans (congrArg physicalDispersionPlusCenter hphys)),
      M.center_eq.2.trans (M.minus_eq.trans (congrArg physicalDispersionMinusCenter hphys))⟩
    hscale hch M.bulk.referenceNormalization hZ₀ M.bulk.referenceNormalization_pos

end TiltedIsing.Impl.Transfer
