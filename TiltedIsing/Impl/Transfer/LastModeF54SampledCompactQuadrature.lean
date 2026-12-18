-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledSmoothQuadrature
public import TiltedIsing.Impl.Transfer.LastModeF54SampledResidualControls
import TiltedIsing.Impl.Transfer.WitnessLastModeResidualGrid
import TiltedIsing.Impl.Transfer.LastModeMovingResidualDensity
import Mathlib.Tactic

/-! # Common quadratic normalization along sampled charts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory

set_option backward.isDefEq.respectTransparency false in
/-- The centered-cell error at a single shell with a common chart inverse,
differential, Hessian and cutoff jets. -/
theorem lastMode_residualGrid_shell_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c A B : ℝ} (hI : 0 < I) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        A * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖)
    {U C R : ℝ} (hU : 0 < U) (hC : 0 < C) (hR : 0 < R)
    (hforward : ∀ i, ‖(chart i).A.toContinuousLinearMap‖ ≤ U)
    (hcutoff : ∀ i n x, ‖iteratedFDeriv ℝ n (fun x => ((chart i).shell.chi x : ℂ)) x‖ ≤
      C * R ^ n * (Nat.factorial n : ℝ)^2)
    {H b : ℝ} (hH : 0 < H) (hb : 0 < b) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ i,
      let D := chart i;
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
  let Rcell := 2 * L
  let Ainv := I
  let Lrad := 1 + 2 * Ainv + L / b
  let mesh := min (Real.pi / (3 * H)) Real.pi
  let E := ((Rcell + mesh) / mesh)^2 / b + 2 * ((2 + mesh / Rcell) / mesh)^2
  have hL : 0 < L := by dsimp [L]; positivity
  have hRcell : 0 < Rcell := by dsimp [Rcell]; positivity
  have hLrad : 1 ≤ Lrad := by
    dsimp only [Lrad]
    linarith [hI.le, div_nonneg hL.le hb.le]
  have hC₀ : 0 ≤ Lrad := zero_le_one.trans hLrad
  obtain ⟨ea, hea, B, hBpos, hhess⟩ :=
    lastMode_planarResidual_hessian_uniform_of_dispersionBounds chart d hI hc hA hB
      hinv hscale hdisp hU hC hR hforward hcutoff
  obtain ⟨eb, heb, B₀, hB₀, hreg⟩ :=
    lastMode_residual_regular_uniform_of_dispersionBounds chart d hI hc hA hB hinv hscale hdisp
  have hB := hBpos.le
  let A := 2 * B₀ * (Rcell + L)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let K := A + 2 * B * L^2
  have hK : 0 ≤ K := add_nonneg hA (by positivity)
  refine ⟨min ea (min eb (1 / 4)), 2 * K * Lrad * E,
    lt_min hea (lt_min heb (by norm_num)), by dsimp [E]; positivity, ?_⟩
  intro i D Z hZ₀ hZ T hshape hN y j hstop z hz x hx _ Γ τ f g
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ Ainv := hinv i
  have hregular := hreg i Z hZ₀ hZ
  have hhessian := lastMode_periodicResidual_hessian_of_planar D Z hZ hB (hhess i Z hZ₀ hZ)
  let s := infraredScale D.shell j
  let Q := Lrad * s
  let γ := |z j| * (Z j)⁻¹
  let α := K * γ
  let N : ℝ := T.scale
  have hNpos : 0 < N := by dsimp [N]; exact_mod_cast T.scale.pos
  have hγ : 0 ≤ γ := mul_nonneg (abs_nonneg _) (inv_nonneg.mpr (hZ j).le)
  have hα : 0 ≤ α := mul_nonneg hK hγ
  have hs : 0 ≤ s := div_nonneg D.shell.dStar.property.le (by positivity)
  have hstop' : b ≤ N * Q := hstop.trans (by
    change N * s ≤ N * (Lrad * s)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hs hLrad) hNpos.le)
  have houtside : 2 * Ainv * s + L / N ≤ Q := by
    have h := (div_le_iff₀ hNpos).2 (show L ≤ (L / b * s) * N by
      calc
        L = (L / b) * b := by field_simp
        _ ≤ (L / b) * (N * s) := mul_le_mul_of_nonneg_left hstop (by positivity)
        _ = _ := by ring)
    dsimp only [Q, Lrad]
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
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hshape) hRcell
      (mul_nonneg hC₀ hs) hb hα hstop' (rgKasteleynModeShift T y) p err
    · intro k _ hk
      have hd : dist (rgFourierProjection (x k)) p ≤ Rcell / N := by
        rw [hx, le_div_iff₀ hNpos, mul_comm]
        exact hk
      have hnear := lastMode_residualCellError_near_le_of_pointwise T D hshape
        hH.le hN (hZ j) hB₀.le j ν (x k) hd hpt
      refine hnear.trans ?_
      change 2 * B₀ * |z j| * (Z j)⁻¹ * ((Rcell + L) / N) ≤ K * γ / N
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

set_option backward.isDefEq.respectTransparency false in
/-- Sum the centered-cell errors up to the common geometric stop. -/
theorem lastMode_residualGrid_prefix_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c A B : ℝ} (hI : 0 < I) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        A * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖)
    {U C R : ℝ} (hU : 0 < U) (hC : 0 < C) (hR : 0 < R)
    (hforward : ∀ i, ‖(chart i).A.toContinuousLinearMap‖ ≤ U)
    (hcutoff : ∀ i n x, ‖iteratedFDeriv ℝ n (fun x => ((chart i).shell.chi x : ℂ)) x‖ ≤
      C * R ^ n * (Nat.factorial n : ℝ)^2)
    {H b : ℝ} (hH : 0 < H) (hb : 0 < b) :
    ∃ ε K : ℝ, 0 < ε ∧ 0 ≤ K ∧
      ∀ i,
      let D := chart i;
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
  obtain ⟨ε, K, hε, hK, hgrid⟩ :=
    lastMode_residualGrid_shell_uniform_of_dispersionBounds chart d hI hc hA hB
      hinv hscale hdisp hU hC hR hforward hcutoff hH hb
  have hd : 0 < d.val := d.property
  refine ⟨min ε (1 / 4), 3 * (K * d.val), lt_min hε (by norm_num), by positivity, ?_⟩
  intro i D Z hZ₀ hZ T hshape hN y J hstop η hη hηε z hz x hx _ Γ τ f g
  have hgrid := hgrid i Z hZ₀ hZ
  let s := infraredScale D.shell
  have hs_eq (j : ℕ) : s j = d.val / (2 : ℝ)^j := by dsimp [s, infraredScale]; rw [hscale i]
  have hs (j : ℕ) : 0 ≤ s j := by rw [hs_eq]; positivity
  have hstop' (j : ℕ) (hj : j < J) : b ≤ (T.scale : ℝ) * s j := by
    apply hstop.trans (mul_le_mul_of_nonneg_left _ (by positivity))
    change s J ≤ s j
    rw [hs_eq, hs_eq]
    exact div_le_div_of_nonneg_left hd.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj.le)
  have hpoint (j : ℕ) (hj : j < J) : (Z j)⁻¹ * s j ≤ d.val * (2 / 3 : ℝ)^j := by
    have hlo := lastMode_referenceNormalization_lower_of_smallRatios Z hZ₀ hZ j (fun k hk =>
      (hz k (hk.trans hj)).trans (hηε.trans (min_le_right _ _)))
    refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hlo) (hs j)).trans_eq ?_
    rw [hs_eq]
    rw [div_eq_mul_inv d.val, ← inv_pow (3 / 4 : ℝ) j, ← inv_pow (2 : ℝ) j, mul_left_comm, ← mul_pow]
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
    ((Finset.sum_le_sum (g := fun j => (K * η * d.val) * (2 / 3 : ℝ)^j) fun j hj => ?_).trans ?_)
  · have hj' := Finset.mem_range.mp hj
    have hratio (k : ℕ) (hk : k ≤ j) : |z k| ≤ ε :=
      (hz k (hk.trans_lt hj')).trans (hηε.trans (min_le_left _ _))
    refine (hgrid T hshape hN y j (hstop' j hj') hratio x hx).trans ?_
    calc
      K * |z j| * (Z j)⁻¹ * s j = (K * |z j|) * ((Z j)⁻¹ * s j) := by ring
      _ ≤ (K * η) * (d.val * (2 / 3 : ℝ)^j) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hz j hj') hK) (hpoint j hj')
          (mul_nonneg (inv_nonneg.mpr (hZ j).le) (hs j)) (by positivity)
      _ = (K * η * d.val) * (2 / 3 : ℝ)^j := by ring
  · rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hgeo (by positivity)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Include the omitted residual bulk tail in the sampled normalization. -/
theorem lastMode_sampledResidualGrid_bulkError_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c A B : ℝ} (hI : 0 < I) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        A * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖)
    {U C R : ℝ} (hU : 0 < U) (hC : 0 < C) (hR : 0 < R)
    (hforward : ∀ i, ‖(chart i).A.toContinuousLinearMap‖ ≤ U)
    (hcutoff : ∀ i n x, ‖iteratedFDeriv ℝ n (fun x => ((chart i).shell.chi x : ℂ)) x‖ ≤
      C * R ^ n * (Nat.factorial n : ℝ)^2)
    {H lo Vcap hi : ℝ} (hH : 0 < H) (hlo : 0 < lo) (hVcap : 0 ≤ Vcap) :
    ∃ ε K B : ℝ, 0 < ε ∧ 0 ≤ K ∧ 0 ≤ B ∧
    ∀ i,
    let D := chart i;
    ∀ (Hflow : SourceCriticalHistory) (η : ℝ), 0 ≤ η → η ≤ ε →
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    (∀ j, |R.z (j + 1)| ≤ η) →
    (∀ j ν k, ‖lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k‖ ≤
      B * |R.z (j + 1)| * (R.Z j)⁻¹ * dist k (rgFourierProjection (D.shell.p ν))) ∧
    ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
    (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
    ∀ (y : Fin 3 → ℂ) (J : ℕ),
    lo ≤ (T.scale : ℝ) * infraredScale D.shell (J + 1) →
    (T.scale : ℝ) * infraredScale D.shell (J + 1) ≤ hi →
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    let density j := ∑ ν : Fin 2, ∫ k, lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k
    ‖(∑ j ∈ Finset.range J, ∑ k : FiniteVolumeBBFGrid Γ,
      (lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) k.1
          (finiteVolumeBBFGridMomentum Γ τ k) -
        lastModeGridSmoothLog D (R.z (j + 1)) (j + 1) (finiteVolumeBBFGridMomentum Γ τ k))) -
      ((rgTorusVolume T : ℝ) / (2 * Real.pi)^2 : ℝ) * (∑' j, density j)‖ ≤ K * η := by
  obtain ⟨ε₁, K, hε₁, hK, hprefix⟩ :=
    lastMode_residualGrid_prefix_uniform_of_dispersionBounds chart d hI hc hA hB
      hinv hscale hdisp hU hC hR hforward hcutoff hH hlo
  obtain ⟨ε₂, hε₂, M, hM, hreg⟩ :=
    lastMode_residual_regular_uniform_of_dispersionBounds chart d hI hc hA hB hinv hscale hdisp
  let I₂ := 2 * I
  have hI₂ : 0 ≤ I₂ := by dsimp only [I₂]; positivity
  let G := 8 * M * I₂^3 * d.val * (4 / 3)
  have hG : 0 ≤ G := by
    have hs₀ := d.property.le
    dsimp only [G]
    positivity
  let error := Vcap * G / (2 * Real.pi)^2 * hi^2
  have herror : 0 ≤ error := by dsimp only [error]; positivity
  refine ⟨min ε₁ (min ε₂ (1 / 4)), K + error, M, lt_min hε₁ (lt_min hε₂ (by norm_num)),
    add_nonneg hK herror, hM.le, ?_⟩
  intro i D Hflow η hη hηε R hratio
  have hquarter : η ≤ 1 / 4 := hηε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hR (j : ℕ) : 0 < R.Z j := by
    induction j with
    | zero => rw [R.Z_zero]; norm_num
    | succ j ih =>
      rw [(R.step j).2]
      have hz := (abs_le.mp ((hratio j).trans hquarter)).1
      exact mul_pos ih (by linarith)
  let Z j := R.Z (j - 1)
  let z j := Z (j + 1) / Z j - 1
  have hZ₀ : Z 0 = 1 := R.Z_zero
  have hZ j : 0 < Z j := hR (j - 1)
  have hz₀ : z 0 = 0 := by
    change R.Z 0 / R.Z 0 - 1 = 0
    rw [div_self (hR 0).ne', sub_self]
  have hzSucc (j : ℕ) : z (j + 1) = R.z (j + 1) := by
    change R.Z (j + 1) / R.Z j - 1 = _
    rw [(R.step j).2, mul_comm, mul_div_cancel_right₀ _ (hR j).ne', add_sub_cancel_left]
  have hz (j : ℕ) : |z j| ≤ η := by
    cases j with
    | zero => rwa [hz₀, abs_zero]
    | succ j => rw [hzSucc]; exact hratio j
  have hInv₂ : 2 * ‖D.A.symm.toContinuousLinearMap‖ ≤ I₂ :=
    mul_le_mul_of_nonneg_left (hinv i) (by norm_num)
  have hpoint j ν k : ‖lastModePeriodicLogResidual D (Z j) (z j) j ν k‖ ≤
      M * |z j| * (Z j)⁻¹ * dist k (rgFourierProjection (D.shell.p ν)) :=
    (hreg i Z hZ₀ hZ j
      (fun l _ => (hz l).trans (hηε.trans ((min_le_right _ _).trans (min_le_left _ _)))) ν).2.2 k
  have hcut (j : ℕ) : Z (j + 1) = R.Z j := by rfl
  refine ⟨fun j ν k => ?_, ?_⟩
  · simpa only [hcut, hzSucc] using hpoint (j + 1) ν k
  intro T hshape hsize hvol y J hloStop hhiStop Γ τ _ density
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let density' j := ∑ ν : Fin 2, ∫ k, lastModePeriodicLogResidual D (Z j) (z j) j ν k
  let gridSum j := ∑ k : FiniteVolumeBBFGrid Γ,
    (lastModeGridQuadraticLog D (Z j) (z j) j k.1 (finiteVolumeBBFGridMomentum Γ τ k) -
    lastModeGridSmoothLog D (z j) j (finiteVolumeBBFGridMomentum Γ τ k))
  let pref := (rgTorusVolume T : ℝ) / (2 * Real.pi)^2
  have hpref : 0 ≤ pref := by dsimp only [pref]; positivity
  let x : FourierTorus → ℝ × ℝ := Function.surjInv rgFourierProjection_surjective
  have hx : ∀ k, rgFourierProjection (x k) = k :=
    Function.rightInverse_surjInv rgFourierProjection_surjective
  have hhead : ‖(∑ j ∈ Finset.range (J + 1), gridSum j) -
      (pref : ℂ) * ∑ j ∈ Finset.range (J + 1), density' j‖ ≤ K * η :=
    hprefix i Z hZ₀ hZ T hshape hsize y
      (J + 1) hloStop η hη (hηε.trans (min_le_left _ _)) (fun j _ => hz j) x hx
  obtain ⟨hbulk, htail⟩ := lastMode_residualGrid_bulkTail_le_of_pointwise D Z hZ₀ hZ
    hM.le hI₂ d.property.le hInv₂ (hscale i).le hη hquarter hz hpoint
  let s := infraredScale D.shell (J + 1)
  have hNs : 0 ≤ (T.scale : ℝ) * s :=
    mul_nonneg (by positivity) (div_nonneg D.shell.dStar.property.le (by positivity))
  have htail' : ‖(pref : ℂ) * (∑' l, density' ((J + 1) + l))‖ ≤ error * η := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpref]
    calc
      _ ≤ pref * (G * η * s^2) := mul_le_mul_of_nonneg_left (htail (J + 1)) hpref
      _ ≤ (Vcap * (T.scale : ℝ)^2 / (2 * Real.pi)^2) * (G * η * s^2) := by
        dsimp only [pref]
        gcongr
      _ = (Vcap * G / (2 * Real.pi)^2 * η) * ((T.scale : ℝ) * s)^2 := by ring
      _ ≤ error * η := by
        exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hNs hhiStop 2)
          (by positivity)).trans_eq (by dsimp only [error]; ring)
  have hsummable : Summable density' := hbulk.of_norm
  have hsplit : (∑ j ∈ Finset.range (J + 1), density' j) + (∑' l, density' ((J + 1) + l)) =
      ∑' j, density' j := by
    simpa only [add_comm (J + 1)] using hsummable.sum_add_tsum_nat_add (J + 1)
  have hfull : ‖(∑ j ∈ Finset.range (J + 1), gridSum j) -
      (pref : ℂ) * (∑' j, density' j)‖ ≤ (K + error) * η := by
    rw [← hsplit, mul_add, ← sub_sub]
    exact (norm_sub_le _ _).trans ((add_le_add hhead htail').trans_eq (by ring))
  have hd₀ : density' 0 = 0 := by
    simp [density', hz₀, lastModePeriodicLogResidual, lastModeGridQuadraticLog, lastModeGridSmoothLog]
  have hg₀ : gridSum 0 = 0 := by
    simp [gridSum, hz₀, lastModeGridQuadraticLog, lastModeGridSmoothLog]
  have hd : (∑' j, density' j) = ∑' j, density j := by
    symm
    simpa only [Finset.sum_range_one, hd₀, zero_add, density', density, hcut, hzSucc]
      using hsummable.sum_add_tsum_nat_add 1
  rw [Finset.sum_range_succ', hg₀, add_zero, hd] at hfull
  simpa only [gridSum, hzSucc, hcut] using hfull

set_option backward.isDefEq.respectTransparency false in
/-- Quadratic normalization with constants chosen before the weight,
sampled history, torus and character. The chart family may be indexed
by the compact weights and their moving parameters (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sampledQuadraticNormalization_uniform_of_dispersionBounds
    {ι : Type*} (chart : ι → AdaptedInfraredCutoffData) (d : {x : ℝ // 0 < x})
    {I c A B : ℝ} (hI : 0 < I) (hc : 0 < c) (hA : 0 < A) (hB : 0 < B)
    (hinv : ∀ i, ‖(chart i).A.symm.toContinuousLinearMap‖ ≤ I)
    (hscale : ∀ i, (chart i).shell.dStar.val = d.val)
    (hdisp : ∀ i ν q, let D := chart i;
      c * momentumNorm q ≤ ‖linearDispersion D.shell ν q‖ ∧
      ‖D.shell.differential ν‖ ≤ B ∧
      ‖iteratedFDeriv ℝ 2 D.shell.D q‖ ≤ A ∧
      ‖localDispersion D.shell ν q - linearDispersion D.shell ν q‖ ≤
        A * momentumNorm q ^ 2 ∧
      ∀ j, adaptedInfraredCutoff D j q ≠ 0 →
        c * momentumNorm q ≤ ‖localDispersion D.shell ν q‖)
    {U C Rcut : ℝ} (hU : 0 < U) (hC : 0 < C) (hR : 0 < Rcut)
    (hforward : ∀ i, ‖(chart i).A.toContinuousLinearMap‖ ≤ U)
    (hcutoff : ∀ i n x, ‖iteratedFDeriv ℝ n (fun x => ((chart i).shell.chi x : ℂ)) x‖ ≤
      C * Rcut ^ n * (Nat.factorial n : ℝ)^2)
    {H lo Vcap hi Q : ℝ} (hH : 0 < H) (hlo : 0 < lo) (hVcap : 0 ≤ Vcap) (hQ : 0 ≤ Q) :
    ∃ ε K₂ K : ℝ, 0 < ε ∧ 0 ≤ K₂ ∧ 0 ≤ K ∧
    ∀ i,
    let D := chart i;
    ∀ (Hflow : SourceCriticalHistory) (η : ℝ), 0 ≤ η → η ≤ ε →
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D Hflow.lambda)
    (∀ j, |R.z (j + 1)| ≤ η) →
    ‖lastMode_sampledQuadraticDensity D Hflow‖ ≤ K₂ * η ∧
    ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y),
    rgTorusShapeNorm T ≤ H → 2 * H < (T.scale : ℝ) →
    (rgTorusVolume T : ℝ) ≤ Vcap * (T.scale : ℝ)^2 →
    lo ≤ (T.scale : ℝ) * infraredScale D.shell (S.J + 1) →
    (T.scale : ℝ) * infraredScale D.shell (S.J + 1) ≤ hi →
    (∀ ν, D.shell.p ν = physicalDispersionPointCoordinates (sourceFastSetup S.family S.member) ν) →
    adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff (sourceFastSetup S.family S.member) →
    let q ν := physicalTorusChartDifference (S.momentum
      (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)
    (∀ ν, ‖q ν‖ ≤ Q / (T.scale : ℝ)) →
    (∀ j ≤ S.J + 1, ∀ ν, adaptedInfraredCutoff D j (q ν) = 1) →
    ∀ (ω : Fin S.discarded → Fin 2),
    let x i := physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (ω i))
    (∀ i, 0 < adaptedInfraredCutoff D 0 (x i)) →
    ‖(∑ j ∈ Finset.range S.J, ∑ i,
        lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1) (ω i) (x i)) +
      2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
      (rgTorusVolume T : ℂ) * lastMode_sampledQuadraticDensity D Hflow‖ ≤ K * η := by
  obtain ⟨ε, Kr, M, hε, hKr, hM, hres⟩ :=
    lastMode_sampledResidualGrid_bulkError_uniform_of_dispersionBounds chart d hI hc hA hB
      hinv hscale hdisp hU hC hR hforward hcutoff hH hlo hVcap
  obtain ⟨Ks, hKs, hsmooth⟩ := lastMode_sampledSmoothGrid_bulkError_of_chartBounds
    H Rcut C U I lo Vcap hi hH hR hC hU hI hlo hVcap
  let K₂ := (16 * (2 * I)^2 * d.val^2 + 8 * M * (2 * I)^3 * d.val^3) *
    (4 / 3) / (2 * Real.pi)^2
  have hK₂ : 0 ≤ K₂ := by
    have hscale := d.property.le
    dsimp only [K₂]
    positivity
  let Kd := 6 * M * (Q / lo) * d.val
  have hKd : 0 ≤ Kd := by
    have hscale := d.property.le
    dsimp only [Kd]
    positivity
  refine ⟨min ε (1 / 4), K₂, Ks + Kr + Kd, lt_min hε (by norm_num),
    hK₂, add_nonneg (add_nonneg hKs.le hKr) hKd, ?_⟩
  intro i D Hflow η hη hηε R hratio
  have hquarter : η ≤ 1 / 4 := hηε.trans (min_le_right _ _)
  have hInv : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := hinv i
  obtain ⟨hpoint, hgridR⟩ := hres i Hflow η hη
    (hηε.trans (min_le_left _ _)) hratio
  refine ⟨lastMode_sampledQuadraticDensity_le_of_pointwiseResidual (2 * I) d.val M
    (by positivity) d.property.le hM D Hflow η hη hquarter
    (mul_le_mul_of_nonneg_left hInv (by norm_num)) (hscale i).le hratio hpoint, ?_⟩
  intro T y S hshape hN hvol hloStop hhiStop hcenter hcut q hq hplateau ω x hactive
  have hgridS := hsmooth D (hforward i)
    hInv (hcutoff i) Hflow η hη (hquarter.trans (by norm_num)) hratio
    T hshape hN hvol y S.J hloStop hhiStop
  have hgridR' := hgridR T hshape hN hvol y S.J hloStop hhiStop
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist D.shell.p (torusFirstStepOrientationCharacter y)⁻¹
  let f j := lastModeGridQuadraticLog D (R.Z j) (R.z (j + 1)) (j + 1)
  let smooth j := lastModeGridSmoothLog D (R.z (j + 1)) (j + 1)
  let residual j ν t := f j ν t - smooth j t
  let grid j := ∑ k : FiniteVolumeBBFGrid Γ, f j k.1 (finiteVolumeBBFGridMomentum Γ τ k)
  let V : ℂ := rgTorusVolume T
  let pref := (rgTorusVolume T : ℝ) / (2 * Real.pi)^2
  let smoothDensity := ∑' j, ∑ ν : Fin 2, ∫ k : FourierTorus,
    smooth j (lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν)))
  let residualDensity := ∑' j, ∑ ν : Fin 2, ∫ k,
    lastModePeriodicLogResidual D (R.Z j) (R.z (j + 1)) (j + 1) ν k
  have hfull : ‖(∑ j ∈ Finset.range S.J, grid j) -
      V * lastMode_sampledQuadraticDensity D Hflow‖ ≤ (Ks + Kr) * η := by
    have hbulk : V * lastMode_sampledQuadraticDensity D Hflow =
        (pref : ℂ) * smoothDensity + (pref : ℂ) * residualDensity := by
      change V * ((smoothDensity + residualDensity) / (((2 * Real.pi)^2 : ℝ) : ℂ)) = _
      dsimp only [pref, V]
      push_cast
      ring
    rw [hbulk]
    dsimp only [grid, residual] at *
    have he : (∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
        f j k.1 (finiteVolumeBBFGridMomentum Γ τ k)) -
        ((pref : ℂ) * smoothDensity + (pref : ℂ) * residualDensity) =
        ((∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
          smooth j (finiteVolumeBBFGridMomentum Γ τ k)) - (pref : ℂ) * smoothDensity) +
        ((∑ j ∈ Finset.range S.J, ∑ k : FiniteVolumeBBFGrid Γ,
          (f j k.1 (finiteVolumeBBFGridMomentum Γ τ k) -
            smooth j (finiteVolumeBBFGridMomentum Γ τ k))) - (pref : ℂ) * residualDensity) := by
      simp only [Finset.sum_sub_distrib]
      abel
    rw [he]
    exact (norm_add_le _ _).trans ((add_le_add hgridS hgridR').trans_eq (add_mul Ks Kr η).symm)
  have hZlo (j : ℕ) : (3 / 4 : ℝ)^j ≤ R.Z j := by
    induction j with
    | zero => rw [R.Z_zero, pow_zero]
    | succ j ih =>
      rw [pow_succ, (R.step j).2]
      have hz := (abs_le.mp ((hratio j).trans hquarter)).1
      exact mul_le_mul ih (by linarith) (by norm_num) ((pow_nonneg (by norm_num) j).trans ih)
  have hs (j : ℕ) : 0 ≤ infraredScale D.shell j :=
    div_nonneg D.shell.dStar.property.le (by positivity)
  have hsel (j : ℕ) (hj : j < S.J) (ν : Fin 2) :
      ‖residual j ν (q ν)‖ ≤ M * η * (Q / lo) * d.val * (2 / 3 : ℝ)^j := by
    let k := S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))
    have hb := hpoint j ν (rgFourierProjection k)
    have hd := lastModeCenteredMomentum_norm_sub (rgFourierProjection k)
      (rgFourierProjection (D.shell.p ν))
    rw [lastModeCenteredMomentum_projection_sub] at hd
    rw [lastModePeriodicLogResidual, lastModeCenteredMomentum_projection_sub, ← hd] at hb
    change ‖residual j ν (q ν)‖ ≤ M * |R.z (j + 1)| * (R.Z j)⁻¹ * ‖q ν‖ at hb
    have hq' : ‖q ν‖ ≤ (Q / lo) * infraredScale D.shell j := by
      have hNs : lo ≤ (T.scale : ℝ) * infraredScale D.shell j :=
        hloStop.trans (mul_le_mul_of_nonneg_left
          (jetKernelOneStep_scale_antitone D.shell (by omega)) (by positivity))
      refine (hq ν).trans ((div_le_iff₀ (by positivity)).2 ?_)
      calc
        Q = (Q / lo) * lo := by field_simp
        _ ≤ (Q / lo) * ((T.scale : ℝ) * infraredScale D.shell j) :=
          mul_le_mul_of_nonneg_left hNs (div_nonneg hQ hlo.le)
        _ = _ := by ring
    have hpos : 0 < R.Z j := (pow_pos (by norm_num) j).trans_le (hZlo j)
    have hinvS : (R.Z j)⁻¹ * infraredScale D.shell j ≤ d.val * (2 / 3 : ℝ)^j := by
      refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (hZlo j)) (hs j)).trans_eq ?_
      rw [infraredScale, hscale, div_eq_mul_inv d.val, ← inv_pow (3 / 4 : ℝ) j,
        ← inv_pow (2 : ℝ) j, mul_left_comm, ← mul_pow]
      norm_num
    refine hb.trans ?_
    calc
      _ ≤ M * η * (R.Z j)⁻¹ * ((Q / lo) * infraredScale D.shell j) := by
        have := inv_nonneg.mpr hpos.le
        gcongr
        exact hratio j
      _ = (M * η * (Q / lo)) * ((R.Z j)⁻¹ * infraredScale D.shell j) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hinvS (by positivity)).trans_eq (by ring)
  have hdel (j : ℕ) (hj : j ∈ Finset.range S.J) :
      (∑ i, f j (ω i) (x i)) =
        grid j - 2 * Complex.log (1 + (R.z (j + 1) : ℂ)) - ∑ ν, residual j ν (q ν) := by
    have hz ν t (ht : adaptedInfraredCutoff D (j + 1) t = 0) : f j ν t = 0 := by
      dsimp only [f, lastModeGridQuadraticLog]
      split <;> simp [lastModeGridSmoothLog, ht]
    have h := S.sum_grid_eq_discarded_add_selected_of_chart D ω hcenter hcut hactive
      (hplateau 0 (Nat.zero_le _)) (j + 1) (f j) hz
    change grid j = (∑ i, f j (ω i) (x i)) + ∑ ν, f j ν (q ν) at h
    have htwo : (∑ ν, f j ν (q ν)) =
        2 * Complex.log (1 + (R.z (j + 1) : ℂ)) + ∑ ν, residual j ν (q ν) := by
      have hf (ν : Fin 2) : smooth j (q ν) = Complex.log (1 + (R.z (j + 1) : ℂ)) := by
        simp [smooth, lastModeGridSmoothLog, hplateau (j + 1) (Nat.succ_le_succ (Finset.mem_range.mp hj).le) ν]
      have he (ν : Fin 2) : f j ν (q ν) =
          Complex.log (1 + (R.z (j + 1) : ℂ)) + residual j ν (q ν) := by
        rw [← hf ν]
        dsimp only [residual]
        abel
      simp_rw [he, Finset.sum_add_distrib]
      congr 1
      rw [Fin.sum_univ_two, two_mul]
    rw [htwo] at h
    linear_combination -h
  have he :
      (∑ j ∈ Finset.range S.J, ∑ i, f j (ω i) (x i)) +
        2 * (∑ j ∈ Finset.range S.J, Complex.log (1 + (R.z (j + 1) : ℂ))) -
        V * lastMode_sampledQuadraticDensity D Hflow =
      ((∑ j ∈ Finset.range S.J, grid j) - V * lastMode_sampledQuadraticDensity D Hflow) -
        ∑ j ∈ Finset.range S.J, ∑ ν, residual j ν (q ν) := by
    rw [Finset.sum_congr rfl hdel]
    simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    abel
  have hgeom (n : ℕ) : (∑ j ∈ Finset.range n, (2 / 3 : ℝ)^j) ≤ 3 := by
    have heq (l : ℕ) : (∑ j ∈ Finset.range l, (2 / 3 : ℝ)^j) = 3 * (1 - (2 / 3 : ℝ)^l) := by
      induction l with
      | zero => norm_num
      | succ l ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
    rw [heq]
    linarith [show 0 ≤ (2 / 3 : ℝ)^n by positivity]
  let P := 2 * (M * η * (Q / lo) * d.val)
  have hsum : ‖∑ j ∈ Finset.range S.J, ∑ ν, residual j ν (q ν)‖ ≤ Kd * η := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
      (g := fun j => P * (2 / 3 : ℝ)^j) fun j hj => ?_).trans ?_)
    · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin 2 =>
          M * η * (Q / lo) * d.val * (2 / 3 : ℝ)^j)
        fun ν _ => hsel j (Finset.mem_range.mp hj) ν).trans_eq ?_)
      rw [Fin.sum_univ_two]
      dsimp only [P]
      ring
    · rw [← Finset.mul_sum]
      have hs₀ := d.property.le
      have hP : 0 ≤ P := by dsimp only [P]; positivity
      exact (mul_le_mul_of_nonneg_left (hgeom S.J) hP).trans_eq (by dsimp only [Kd, P]; ring)
  change ‖_ + _ - V * lastMode_sampledQuadraticDensity D Hflow‖ ≤ _
  rw [he]
  exact (norm_sub_le _ _).trans ((add_le_add hfull hsum).trans_eq (add_mul _ _ _).symm)

end TiltedIsing.Impl.Transfer
