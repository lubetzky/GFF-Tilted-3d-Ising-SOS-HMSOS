-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
public import TiltedIsing.Impl.Transfer.WitnessMovingFirstIntegration
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import TiltedIsing.Impl.Transfer.LastModeStoppedQuadratic
import TiltedIsing.Impl.Transfer.DeletedDeterminantCellGeometry
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
import TiltedIsing.Impl.RG.InfraredCovariance
import TiltedIsing.Impl.RG.InfraredTorusCharacterMomentum
import TiltedIsing.Impl.Transfer.WitnessLastModeWaveFunction
import TiltedIsing.Impl.Transfer.DeletedDeterminantUniformComparison
import TiltedIsing.Impl.RG.DressedDispersionSourceAdaptedFixedSpatial

/-! # Stopping scale for the two actual retained modes -/

public section

namespace TiltedIsing.Impl.Transfer

open Lozenge RG

private theorem lastMode_dyadicStop
    (D : AdaptedInfraredCutoffData) {N B : ℝ} (hN : 0 < N) (hB : 0 < B)
    (hstart : B ≤ N * infraredScale D.shell 0) :
    ∃ J, B ≤ N * infraredScale D.shell J ∧ N * infraredScale D.shell J < 2 * B := by
  classical
  let d : ℝ := D.shell.dStar
  have hd : 0 < d := D.shell.dStar.property
  have hex : ∃ j : ℕ, N * infraredScale D.shell j < B := by
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (div_pos hB (mul_pos hN hd))
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    refine ⟨j, ?_⟩
    calc
      N * infraredScale D.shell j = (2 : ℝ)⁻¹ ^ j * (N * d) := by
        simp only [infraredScale, d, inv_pow, div_eq_mul_inv]
        ring
      _ < B := (lt_div_iff₀ (mul_pos hN hd)).mp hj
  let m := Nat.find hex
  have hm : N * infraredScale D.shell m < B := Nat.find_spec hex
  cases h : m with
  | zero => exact False.elim ((not_lt_of_ge hstart) (h ▸ hm))
  | succ J =>
    have hJ : J < Nat.find hex := by change J < m; omega
    have hlow := le_of_not_gt (Nat.find_min hex hJ)
    rw [h, infraredScale_succ] at hm
    exact ⟨J, hlow, by linarith⟩

private theorem lastMode_stoppingPlateau
    (I : AdaptedInfraredCutoffData) {T : RGTorusShape} {y : Fin 3 → ℂ}
    (k : Fin 2 → FourierTorus) (q : Fin 2 → ℝ × ℝ)
    {H B : ℝ} (hB : 0 < B) (hT : rgTorusShapeNorm T ≤ H)
    (hchart : Real.sqrt 2 * ‖I.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B)
    (hstart : B ≤ (T.scale : ℝ) * infraredScale I.shell 0)
    (hnear : ∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (I.shell.p ω)) (k ω))
    (hq : ∀ ω, ‖q ω‖ = dist (k ω) (rgFourierProjection (I.shell.p ω))) :
    ∃ J, B ≤ (T.scale : ℝ) * infraredScale I.shell J ∧
      (T.scale : ℝ) * infraredScale I.shell J < 2 * B ∧
      ∀ j ≤ J, ∀ ω, adaptedInfraredCutoff I j (q ω) = 1 := by
  let N : ℝ := T.scale
  have hN : 0 < N := Nat.cast_pos.mpr T.scale.pos
  obtain ⟨J, hlow, hhigh⟩ := lastMode_dyadicStop I hN hB hstart
  refine ⟨J, hlow, hhigh, ?_⟩
  intro j hj ω
  let u := q ω
  let p := rgFourierProjection (I.shell.p ω)
  let θ := rgKasteleynModeShift T y
  let A := I.A.toContinuousLinearMap
  let s := infraredScale I.shell j
  have hs : 0 < s := div_pos I.shell.dStar.property (by positivity)
  have hshape : rgTorusShapeNorm (rgKasteleynModeTorus T) ≤ H :=
    (rgKasteleynModeTorus_shapeNorm T).trans_le hT
  obtain ⟨l, hl, hcover⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T) hshape θ p
  have hcover' : dist l p ≤ (2 * Real.pi) * (H / N) := hcover
  have hclose : ‖u‖ ≤ ((2 * Real.pi) * H) / N := by
    rw [show ‖u‖ = dist (k ω) p from hq ω]
    exact ((hnear ω).2 l hl).trans (by simpa only [mul_div_assoc] using hcover')
  have hA : momentumNorm (A u) ≤ B / N := by
    calc
      _ ≤ Real.sqrt 2 * ‖A u‖ := momentumNorm_le_sqrt_two_mul_productNorm _
      _ ≤ Real.sqrt 2 * (‖A‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left (A.le_opNorm u) (Real.sqrt_nonneg _)
      _ ≤ (Real.sqrt 2 * ‖A‖ * ((2 * Real.pi) * H)) / N := by
        rw [← mul_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hclose (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_right hchart hN.le
  have hscale : infraredScale I.shell J ≤ s :=
    jetKernelOneStep_scale_antitone I.shell hj
  have hstop : B ≤ s * N := by
    rw [mul_comm s N]
    exact hlow.trans (mul_le_mul_of_nonneg_left hscale hN.le)
  have hsmall : momentumNorm (A u) ≤ s := hA.trans ((div_le_iff₀ hN).mpr hstop)
  unfold adaptedInfraredCutoff
  apply I.shell.chi_one
  rw [map_smul]
  change momentumNorm (s⁻¹ • A u) ≤ 1
  rw [show s⁻¹ • A u = ((A u).1 / s, (A u).2 / s) by
    ext <;> simp [div_eq_mul_inv, mul_comm],
    momentumNorm_div _ _ hs, div_le_iff₀ hs, one_mul]
  exact hsmall

/-- The actual nearest-grid coordinates admit the stopping plateau in
`lem:finite-size-source-kernels` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The same `B` works
for every shape under the common covering and chart norm bounds. Only the
lower threshold on the outer scale depends on the chosen dispersion. -/
theorem LastModeMatchedDispersion.exists_stoppingScale_of_nearest
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    {H B : ℝ} (hB : 0 < B) (hT : rgTorusShapeNorm T ≤ H)
    (hchart : Real.sqrt 2 * ‖M.infrared.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B)
    (hstart : B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0)
    (hnear : ∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis)
      (rgKasteleynModeShift T y) (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω))
    (hq : ∀ ω, ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω))) :
    ∃ J, B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J ∧
      (T.scale : ℝ) * infraredScale M.infrared.shell J < 2 * B ∧
      ∀ j ≤ J, ∀ ω, adaptedInfraredCutoff M.infrared j (S.q ω) = 1 := by
  exact lastMode_stoppingPlateau M.infrared S.mode S.q hB hT hchart hstart hnear hq

/-- An adapted outer plateau reaches the full physical cutoff at the same
momentum modulo periods (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_one_le_physicalCutoff_of_plateau
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (hχ : M.infrared.shell.chi = M.physical.chi) (ω : Fin 2)
    (x q : ℝ × ℝ) (hx : rgFourierProjection x =
      rgFourierProjection (M.infrared.shell.p ω + q))
    (hsmall : ‖q‖ < Real.pi) (hq : adaptedInfraredCutoff M.infrared 0 q = 1) :
    1 ≤ physicalDispersionCutoff M.physical x := by
  have h₁ := congrArg Prod.fst hx
  have h₂ := congrArg Prod.snd hx
  change (x.1 : AddCircle (2 * Real.pi)) = (M.infrared.shell.p ω + q).1 at h₁
  change (x.2 : AddCircle (2 * Real.pi)) = (M.infrared.shell.p ω + q).2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  rw [zsmul_eq_mul] at hm hn
  have hperiod : x = M.infrared.shell.p ω + q +
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    apply Prod.ext
    · change x.1 = (M.infrared.shell.p ω + q).1 + 2 * Real.pi * (m : ℝ)
      linarith
    · change x.2 = (M.infrared.shell.p ω + q).2 + 2 * Real.pi * (n : ℝ)
      linarith
  rw [hperiod, physicalDispersionCutoff_periodic]
  have hcenter : M.infrared.shell.p ω = physicalDispersionPointCoordinates M.physical ω := by
    fin_cases ω
    · exact M.center_eq.1.trans M.plus_eq
    · exact M.center_eq.2.trans M.minus_eq
  have hq₁ : |q.1| < Real.pi := (le_max_left |q.1| |q.2|).trans_lt hsmall
  have hq₂ : |q.2| < Real.pi := (le_max_right |q.1| |q.2|).trans_lt hsmall
  have hd := physicalTorusChartDifference_add_interior_shell (M.infrared.shell.p ω) q
    (abs_lt.mp hq₁).1 (abs_lt.mp hq₁).2 (abs_lt.mp hq₂).1 (abs_lt.mp hq₂).2
  have hlocal : physicalDispersionAdaptedCutoff M.physical
      (physicalTorusChartDifference (M.infrared.shell.p ω + q)
        (physicalDispersionPointCoordinates M.physical ω)) = 1 := by
    rw [← hcenter, hd, ← M.outerCutoff_eq_physical_of_profile hχ, hq]
  have hnonneg (v : ℝ × ℝ) : 0 ≤ physicalDispersionAdaptedCutoff M.physical v := by
    rw [← M.outerCutoff_eq_physical_of_profile hχ]
    exact (infraredCutoff_value_bounds M.infrared.shell _).1
  let a (i : Fin 2) := physicalDispersionAdaptedCutoff M.physical
    (physicalTorusChartDifference (M.infrared.shell.p ω + q)
      (physicalDispersionPointCoordinates M.physical i))
  have ha (i : Fin 2) : 0 ≤ a i := hnonneg _
  have hp : a ω = 1 := hlocal
  change 1 ≤ a 0 + a 1
  rcases (show ω = 0 ∨ ω = 1 by fin_cases ω <;> simp) with h | h
  · rw [h] at hp
    rw [hp]
    linarith [ha 1]
  · rw [h] at hp
    rw [hp]
    linarith [ha 0]

/-- A shortest displacement strictly inside the Brillouin square is the
literal shifted flavour-grid momentum, with the inverse character required
by the Fourier convention of the moving convolution (§5.5.2 [`sec:finite-volume-sources`]). -/
theorem LastModeStoppedCoordinates.displacement_eq_flavourGridMomentum
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y)
    (p : Fin 2 → ℝ × ℝ) (ω : Fin 2)
    (hproj : rgFourierProjection (p ω + S.q ω) = S.mode ω)
    (hshort : ‖S.q ω‖ < Real.pi) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let η := (torusFirstStepCharacterModeIndex T).symm (S.selected ω).val
    S.q ω = finiteVolumeBBFGridMomentum Γ τ (ω, η⁻¹) := by
  intro Γ τ η
  let q := S.q ω
  let α := infraredShiftedCharacter Γ (τ ω) η⁻¹
  let x := infraredCharacterMomentum α
  have hp : rgFourierProjection (p ω + x) = S.mode ω :=
    S.flavourMomentum_eq_mode p ω
  have hadd (u : ℝ × ℝ) :
      rgFourierProjection (p ω + u) = rgFourierProjection (p ω) + rgFourierProjection u := by
    apply Prod.ext <;> simp [rgFourierProjection]
  have heq := hproj.trans hp.symm
  rw [hadd, hadd] at heq
  have h := add_left_cancel heq
  letI : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hi (v : ℝ) (hv : |v| < Real.pi) : v ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    ⟨(abs_lt.mp hv).1.le, by linarith [(abs_lt.mp hv).2]⟩
  have hx (v : ℂ) : -v.arg ∈ Set.Ico (-Real.pi) (-Real.pi + 2 * Real.pi) := by
    exact ⟨by linarith [Complex.arg_le_pi v], by linarith [Complex.neg_pi_lt_arg v]⟩
  change q = x
  apply Prod.ext
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (hi q.1 ((le_max_left |q.1| |q.2|).trans_lt hshort)) (hx (α (1, 0)))).mp
      (congrArg Prod.fst h)
  · exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
      (hi q.2 ((le_max_right |q.1| |q.2|).trans_lt hshort)) (hx (α (0, 1)))).mp
      (congrArg Prod.snd h)

/-- The size threshold in the nearest-mode construction can be fixed before
choosing a torus, twist, or matched dispersion. Its inputs are the shared
covering constant, a lower bound on the outer scale at fixed temperature,
and a lower bound on the separation of the dressed zeros (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_stoppingThreshold_of_uniformBounds
    {H B sMin sep : ℝ} (hs : 0 < sMin) (hsep : 0 < sep) :
    ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) →
      B ≤ (T.scale : ℝ) * sMin ∧
      (2 * Real.pi) * (H / (T.scale : ℝ)) < Real.pi ∧
      2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) < sep := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt
    (max (B / sMin) (max (2 * H) (2 * ((2 * Real.pi) * H) / sep)))
  refine ⟨N₀, fun T hT => ?_⟩
  have hlarge := hN₀.trans_le (show (N₀ : ℝ) ≤ (T.scale : ℝ) by exact_mod_cast hT)
  have hN : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hb := (le_max_left (B / sMin) _).trans_lt hlarge
  have hp := ((le_max_left (2 * H) _).trans (le_max_right (B / sMin) _)).trans_lt hlarge
  have hd := ((le_max_right (2 * H) _).trans (le_max_right (B / sMin) _)).trans_lt hlarge
  refine ⟨((div_lt_iff₀ hs).mp hb).le, ?_, ?_⟩
  · rw [← mul_div_assoc, div_lt_iff₀ hN]
    nlinarith [mul_lt_mul_of_pos_left hp Real.pi_pos]
  · rw [← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ hN]
    simpa only [mul_comm sep] using (div_lt_iff₀ hsep).mp hd

/-- The stopping threshold and plateau scale are uniform on the dressed
family. The matrix upper bound comes from its chart control, the separation
from its exact zero set, and the outer scale from the matched profile
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_stoppingBounds_of_matchedFamily
    (F : DressedDispersionSourceExactZeroFamily) (H : ℝ) (hH : 0 ≤ H) :
    ∃ B > 0, ∃ N₀ : ℕ,
      ∀ (z : DressedSourceParameter F.s₀.1 F.bStar)
        {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup z →
      ∀ (T : RGTorusShape), N₀ ≤ (T.scale : ℕ) →
        Real.sqrt 2 * ‖M.infrared.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B ∧
        B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0 ∧
        (2 * Real.pi) * (H / (T.scale : ℝ)) < Real.pi ∧
        2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
          dist (rgFourierProjection (M.infrared.shell.p 0))
            (rgFourierProjection (M.infrared.shell.p 1)) := by
  let K := 2 * (dressedSourceChartControl F.toSmall.source).matrixBound
  let B := max 1 (Real.sqrt 2 * K * ((2 * Real.pi) * H))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨sep, hsep, hcenters⟩ := rgDressedFourierDispersion_centers_separated F
  obtain ⟨N₀, hN₀⟩ := lastMode_stoppingThreshold_of_uniformBounds
    (H := H) (B := B) F.s₀.property hsep
  refine ⟨B, hB, N₀, ?_⟩
  intro z β w Dk δ M hP T hT
  let A := dressedSourceAdaptedCoordinateEquiv F.toSmall z
  have heq : M.infrared.A.toContinuousLinearMap = A.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro q
    have hlinear : physicalDispersionLinearPlus M.physical q =
        ((M.infrared.A q).1 : ℂ) + Complex.I * (M.infrared.A q).2 :=
      (congrFun M.linear_eq.1 q).symm.trans (M.infrared.linear_plus_coordinates q)
    have hA : A q = Complex.equivRealProd (physicalDispersionLinearPlus M.physical q) := by
      rw [hP]
      change dressedSourceAdaptedCoordinateMap F.toSmall z q = _
      simp [dressedSourceAdaptedCoordinateMap, physicalDispersionLinearPlusCLM_apply,
        DressedDispersionSourceExactZeroFamily.physicalSetup]
    have hpoint : M.infrared.A q = A q := by
      rw [hA, hlinear]
      apply Prod.ext <;> simp [Complex.equivRealProd, Complex.mul_re, Complex.mul_im]
    exact hpoint
  have hnorm : ‖M.infrared.A.toContinuousLinearMap‖ ≤ K := by
    rw [heq]
    exact F.toSmall.adaptedCoordinateEquiv_norm_le z
  have hscale : infraredScale M.infrared.shell 0 = F.s₀.val :=
    M.outer_scale_eq.trans (congrArg (fun P : PhysicalDispersionSetup => P.s0.val) hP)
  obtain ⟨hstart, hsmall, hclose⟩ := hN₀ T hT
  refine ⟨?_, by simpa only [hscale] using hstart, hsmall, ?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))
      (by positivity)).trans (le_max_right _ _)
  · rw [M.center_eq.1, M.center_eq.2, M.plus_eq, M.minus_eq, hP]
    exact hclose.trans_le (hcenters z)

/-- The two nearest modes lie in the slow carrier of the matched moving
convolution itself (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). The displacements are shortest
representatives and stay on the adapted plateau through the stopping scale. -/
theorem LastModeMatchedDispersion.exists_movingModeSelection
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (T : RGTorusShape) (y : Fin 3 → ℂ)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    {H B : ℝ} (hB : 0 < B) (hT : rgTorusShapeNorm T ≤ H)
    (hchart : Real.sqrt 2 * ‖M.infrared.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B)
    (hstart : B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0)
    (hsmall : (2 * Real.pi) * (H / (T.scale : ℝ)) < Real.pi)
    (hsep : 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
      dist (rgFourierProjection (M.infrared.shell.p 0))
        (rgFourierProjection (M.infrared.shell.p 1))) :
    ∃ (selected : Fin 2 → FirstStepConvolutionSlow (witnessMovingModeCutoff T y M.physical))
      (J : ℕ) (q : Fin 2 → ℝ × ℝ),
      let k ω := rgFourierProjection (torusFirstStepActualModeMomentum y
        ((torusFirstStepCharacterModeIndex T).symm (selected ω).val))
      Function.Injective selected ∧
      (∀ ω, 1 ≤ witnessMovingModeCutoff T y M.physical (selected ω).val) ∧
      (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgFourierProjection (M.infrared.shell.p ω)) (k ω)) ∧
      (∀ ω, rgFourierProjection (M.infrared.shell.p ω + q ω) = k ω) ∧
      (∀ ω, ‖q ω‖ = dist (k ω) (rgFourierProjection (M.infrared.shell.p ω))) ∧
      B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell J ∧
      (T.scale : ℝ) * infraredScale M.infrared.shell J < 2 * B ∧
      (∀ j ≤ J, ∀ ω, adaptedInfraredCutoff M.infrared j (q ω) = 1) := by
  classical
  let p := M.infrared.shell.p
  let θ := rgKasteleynModeShift T y
  choose k hk using fun ω => exists_isNearestRgMomentum (rgKasteleynModeBasis T.basis)
    θ (rgFourierProjection (p ω))
  choose q hq hnorm using fun ω =>
    exists_rgFourierProjection_norm_eq_dist (k ω) (rgFourierProjection (p ω))
  have hmomentum (ω : Fin 2) : rgFourierProjection (p ω + q ω) = k ω := by
    have hadd : rgFourierProjection (p ω + q ω) =
        rgFourierProjection (p ω) + rgFourierProjection (q ω) := by
      apply Prod.ext <;> simp [rgFourierProjection]
    rw [hadd, hq ω, add_sub_cancel]
  have hcover (ω : Fin 2) :
      dist (k ω) (rgFourierProjection (p ω)) ≤ (2 * Real.pi) * (H / (T.scale : ℝ)) := by
    obtain ⟨l, hl, hb⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hT) θ (rgFourierProjection (p ω))
    exact ((hk ω).2 l hl).trans hb
  have hne : k 0 ≠ k 1 := by
    intro he
    have ht := dist_triangle (rgFourierProjection (p 0)) (k 0) (rgFourierProjection (p 1))
    rw [dist_comm (rgFourierProjection (p 0)) (k 0), he] at ht
    have hzero := hcover 0
    rw [he] at hzero
    linarith [hcover 1]
  obtain ⟨J, hlo, hhi, hplateau⟩ :=
    lastMode_stoppingPlateau M.infrared k q hB hT hchart hstart hk hnorm
  have hselected (ω : Fin 2) :
      ∃ i : FirstStepConvolutionSlow (witnessMovingModeCutoff T y M.physical),
        rgFourierProjection (torusFirstStepActualModeMomentum y
          ((torusFirstStepCharacterModeIndex T).symm i.val)) = k ω ∧
        1 ≤ witnessMovingModeCutoff T y M.physical i.val := by
    obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T y (k ω) (hk ω).1
    have hp := lastMode_one_le_physicalCutoff_of_plateau M hχ ω _ (q ω)
      (hη.trans (hmomentum ω).symm)
      ((hnorm ω).trans_lt ((hcover ω).trans_lt hsmall)) (hplateau 0 (Nat.zero_le J) ω)
    have hmodeCutoff :
        1 ≤ witnessMovingModeCutoff T y M.physical (torusFirstStepCharacterModeIndex T η) := by
      simpa only [witnessMovingModeCutoff, Equiv.symm_apply_apply] using hp
    refine ⟨⟨torusFirstStepCharacterModeIndex T η, zero_lt_one.trans_le hmodeCutoff⟩,
      ?_, hmodeCutoff⟩
    simpa only [Equiv.symm_apply_apply, rgFourierProjection] using hη
  choose selected hmode hp using hselected
  have hinj : Function.Injective selected := by
    intro i j he
    have h := (hmode i).symm.trans ((congrArg (fun ix :
      FirstStepConvolutionSlow (witnessMovingModeCutoff T y M.physical) =>
        rgFourierProjection (torusFirstStepActualModeMomentum y
          ((torusFirstStepCharacterModeIndex T).symm ix.val))) he).trans (hmode j))
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  refine ⟨selected, J, q, hinj, hp, ?_, ?_, ?_, hlo, hhi, hplateau⟩
  · intro ω
    simpa only [hmode ω] using hk ω
  · intro ω
    simpa only [hmode ω] using hmomentum ω
  · intro ω
    simpa only [hmode ω] using hnorm ω

/-- Construct the stopping coordinates in the actual moving-convolution carrier
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). Both retained indices come from the
shifted grid and lie on the matched plateau through the stopping scale. -/
theorem LastModeMatchedDispersion.exists_stoppedCoordinates_of_matchedCutoff
    {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (cutoff : FirstIntegrationCutoff)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    (hcut : ∀ η, torusFirstStepActualModeCutoff (T := T) cutoff y η =
      physicalDispersionCutoff M.physical (torusFirstStepActualModeMomentum (T := T) y η))
    {H B : ℝ} (hB : 0 < B) (hT : rgTorusShapeNorm T ≤ H)
    (hchart : Real.sqrt 2 * ‖M.infrared.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B)
    (hstart : B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0)
    (hsmall : (2 * Real.pi) * (H / (T.scale : ℝ)) < Real.pi)
    (hsep : 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
      dist (rgFourierProjection (M.infrared.shell.p 0))
        (rgFourierProjection (M.infrared.shell.p 1))) :
    ∃ S : LastModeStoppedCoordinates T y,
      S.cutoff = cutoff ∧
      (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) ∧
      S.mode 0 ≠ S.mode 1 ∧
      (∀ ω, rgFourierProjection (M.infrared.shell.p ω + S.q ω) = S.mode ω ∧
        ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω))) ∧
      B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J ∧
      (T.scale : ℝ) * infraredScale M.infrared.shell S.J < 2 * B ∧
      (∀ j ≤ S.J, ∀ ω, adaptedInfraredCutoff M.infrared j (S.q ω) = 1) ∧
      S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J ∧
      (∀ ω,
        let Γ := torusFirstStepModePeriodLattice T
        let τ := finiteVolumeBBFFlavorTwist M.infrared.shell.p
          (torusFirstStepOrientationCharacter y)⁻¹
        let η := (torusFirstStepCharacterModeIndex T).symm (S.selected ω).val
        S.q ω = finiteVolumeBBFGridMomentum Γ τ (ω, η⁻¹)) ∧
      ∃ perm : Equiv.Perm (Fin (Fintype.card (TorusFirstTreesSlowModeIndex T S.cutoff y))),
        (∀ ω : Fin 2, perm (Fintype.equivFin _ (S.selected ω)) =
          Fin.cast S.card_eq.symm (Fin.natAdd S.integratedCount ω)) ∧
        ∀ i,
          S.transform (Grassmann.blackVector i) =
            (lastModeFourierNormalization T * S.scale) • Grassmann.blackVector (perm i) ∧
          S.transform (Grassmann.whiteVector i) =
            (S.scale / lastModeFourierNormalization T) • Grassmann.whiteVector (perm i) := by
  classical
  let p := M.infrared.shell.p
  let θ := rgKasteleynModeShift T y
  choose k hk using fun ω => exists_isNearestRgMomentum (rgKasteleynModeBasis T.basis)
    θ (rgFourierProjection (p ω))
  choose q hq hnorm using fun ω =>
    exists_rgFourierProjection_norm_eq_dist (k ω) (rgFourierProjection (p ω))
  have hmomentum (ω : Fin 2) : rgFourierProjection (p ω + q ω) = k ω := by
    have hadd : rgFourierProjection (p ω + q ω) =
        rgFourierProjection (p ω) + rgFourierProjection (q ω) := by
      apply Prod.ext <;> simp [rgFourierProjection]
    rw [hadd, hq ω, add_sub_cancel]
  have hcover (ω : Fin 2) :
      dist (k ω) (rgFourierProjection (p ω)) ≤ (2 * Real.pi) * (H / (T.scale : ℝ)) := by
    obtain ⟨l, hl, hb⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hT) θ (rgFourierProjection (p ω))
    exact ((hk ω).2 l hl).trans hb
  have hne : k 0 ≠ k 1 := by
    intro he
    have ht := dist_triangle (rgFourierProjection (p 0)) (k 0) (rgFourierProjection (p 1))
    rw [dist_comm (rgFourierProjection (p 0)) (k 0), he] at ht
    have hzero := hcover 0
    rw [he] at hzero
    linarith [hcover 1]
  obtain ⟨J, hlo, hhi, hplateau⟩ :=
    lastMode_stoppingPlateau M.infrared k q hB hT hchart hstart hk hnorm
  have hselected (ω : Fin 2) :
      ∃ i : TorusFirstTreesSlowModeIndex T cutoff y,
        rgFourierProjection (torusFirstStepActualModeMomentum y
          ((torusFirstStepCharacterModeIndex T).symm i.val)) = k ω := by
    obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T y (k ω) (hk ω).1
    let i := torusFirstStepCharacterModeIndex T η
    have hi : 0 < torusFirstStepActualModeCutoff cutoff y
        ((torusFirstStepCharacterModeIndex T).symm i) := by
      rw [show (torusFirstStepCharacterModeIndex T).symm i = η by simp [i], hcut]
      exact zero_lt_one.trans_le (lastMode_one_le_physicalCutoff_of_plateau M hχ ω _ (q ω)
        (hη.trans (hmomentum ω).symm)
        ((hnorm ω).trans_lt ((hcover ω).trans_lt hsmall)) (hplateau 0 (Nat.zero_le J) ω))
    exact ⟨⟨i, hi⟩, by simpa only [i, Equiv.symm_apply_apply, rgFourierProjection] using hη⟩
  choose selected hmode using hselected
  have hinj : Function.Injective selected := by
    intro i j he
    have h := (hmode i).symm.trans ((congrArg (fun ix : TorusFirstTreesSlowModeIndex T cutoff y =>
      rgFourierProjection (torusFirstStepActualModeMomentum y
        ((torusFirstStepCharacterModeIndex T).symm ix.val))) he).trans (hmode j))
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  let t : ℂ := (T.scale / M.bulk.referenceNormalization J : ℝ).sqrt
  have hsq : t ^ 2 = (T.scale : ℂ) / M.torusHistory.Z J := by
    simpa only [t, LastModeMatchedDispersion.torusHistory, Complex.ofReal_pow,
      Complex.ofReal_div, Complex.ofReal_natCast] using
      congrArg (fun r : ℝ => (r : ℂ)) (Real.sq_sqrt
        (div_nonneg (Nat.cast_nonneg _) (M.bulk.referenceNormalization_pos J).le :
          0 ≤ (T.scale : ℝ) / M.bulk.referenceNormalization J))
  have ht : t ≠ 0 := by
    intro ht
    rw [ht, zero_pow (by decide : (2 : ℕ) ≠ 0)] at hsq
    exact (div_ne_zero (by exact_mod_cast T.scale.pos.ne') (M.torusHistory.Z_ne_zero J)) hsq.symm
  obtain ⟨S, hC, hSel, hJ, hQ, hS, _, hperm⟩ :=
    exists_lastModeStoppedCoordinates_with_permutation T y cutoff selected hinj J q t ht
  have hK (ω : Fin 2) : S.mode ω = k ω := by
    unfold LastModeStoppedCoordinates.mode
    rw [hSel, hmode]
  refine ⟨S, hC, fun ω => ?_, ?_, fun ω => ?_, ?_, ?_, ?_, ?_, fun ω => ?_, hperm⟩
  · rw [hK]
    exact hk ω
  · simpa only [hK] using hne
  · rw [hQ, hK]
    exact ⟨hmomentum ω, hnorm ω⟩
  · rwa [hJ]
  · rwa [hJ]
  · simpa only [hJ, hQ] using hplateau
  · rwa [hS, hJ]
  · apply S.displacement_eq_flavourGridMomentum p ω
    · rw [hQ, hK]
      exact hmomentum ω
    · rw [hQ, hnorm]
      exact (hcover ω).trans_lt hsmall

/-- Uniform bare coefficients for the actual stopping coordinates in a fixed
matched dressed family (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The common stopping-scale lower
bound and the matched normalization ratios supply the inverse-normalization
estimate needed for the curvature term. The output includes the zero and
field-scale clauses of the matched-bulk-flow field. -/
theorem lastMode_matchedBulkFlow_of_stoppingBounds
    (F : DressedDispersionSourceExactZeroFamily) {H B : ℝ}
    (hH : 0 < H) (hB : 0 < B) :
    ∃ A : ℝ, 0 ≤ A ∧ ∃ N₀ : ℕ,
      ∀ (z : DressedSourceParameter F.s₀.1 F.bStar)
        {β : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
        (M : LastModeMatchedDispersion β w Dk δ), M.physical = F.physicalSetup z →
      ∀ {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeStoppedCoordinates T y),
        rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
        B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell S.J →
        (∀ j < S.J, ‖M.torusHistory.z (j + 1)‖ ≤ 1 / 4) →
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) →
        (∀ ω, rgFourierProjection (M.infrared.shell.p ω + S.q ω) = S.mode ω ∧
          ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω))) →
        S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J →
        (∀ k, Dk k = 0 ↔ k = rgFourierProjection M.bulk.pPlus ∨
          k = rgFourierProjection M.bulk.pMinus) ∧
        S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J ∧
        ‖lastModeBareCoefficient M.physical T.scale 0 (S.q 0) (M.torusHistory.Z S.J)‖ ≤ A ∧
        ‖lastModeBareCoefficient M.physical T.scale 1 (S.q 1) (M.torusHistory.Z S.J)‖ ≤ A := by
  let E := Real.sqrt ((Real.pi / 4) / B) + 1
  obtain ⟨_, A, _, hA, N₀, hquad⟩ :=
    witnessLastMode_dressedQuadraticBounds_of_waveFunction F H E (1 / 2) hH (by norm_num)
  refine ⟨A, hA, N₀, ?_⟩
  intro z β w Dk δ M hP T y S hT hN hlo hratio hnear hq hscale
  have hN₁ : (1 : ℝ) ≤ T.scale := by
    exact_mod_cast (Nat.succ_le_iff.mpr T.scale.pos)
  have hz := witnessLastMode_waveFunction_bound_of_ratio M.torusHistory S.J T.scale
    M.infrared.shell.dStar.val B hN₁ hB hlo hratio
  have hz' : ‖(M.torusHistory.Z S.J)⁻¹ - 1‖ ≤ E * (T.scale : ℝ) ^ (1 / 2 : ℝ) := by
    apply hz.trans
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (by positivity) _)
    have hd : M.infrared.shell.dStar.val ≤ Real.pi / 4 := by
      linarith [M.infrared.shell.chart_radius]
    exact add_le_add_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd hB.le)) 1
  have hplus := M.center_eq.1.trans (M.plus_eq.trans
    (congrArg physicalDispersionPlusCenter hP))
  have hminus := M.center_eq.2.trans (M.minus_eq.trans
    (congrArg physicalDispersionMinusCenter hP))
  refine ⟨?_, hscale, ?_, ?_⟩
  · intro k
    rw [congrFun M.symbol_eq k, M.plus_eq, M.minus_eq, hP]
    exact rgDressedFourierDispersion_zero_iff F z k
  · have h := hquad z T hT hN (rgKasteleynModeShift T y) (S.mode 0) true
      (by simpa only [hplus, ite_true] using hnear 0) (S.q 0)
      (by simpa only [hplus, ite_true] using (hq 0).1) (by simpa only [hplus, ite_true] using (hq 0).2)
      (M.torusHistory.Z S.J) hz'
    simp only [lastModeBareCoefficient, hP]
    simpa only [ite_true] using h.1
  · have h := hquad z T hT hN (rgKasteleynModeShift T y) (S.mode 1) false
      (by simpa only [hminus, Bool.false_eq_true, ite_false] using hnear 1) (S.q 1)
      (by simpa only [hminus, Bool.false_eq_true, ite_false] using (hq 1).1) (by simpa only [hminus, Bool.false_eq_true, ite_false] using (hq 1).2)
      (M.torusHistory.Z S.J) hz'
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [lastModeBareCoefficient, hP, ite_eq_right h10]
    simpa only [Bool.false_eq_true, ite_false] using h.1

end TiltedIsing.Impl.Transfer
