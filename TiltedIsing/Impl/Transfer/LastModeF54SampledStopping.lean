-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingStoppingOrder
public import TiltedIsing.Impl.Transfer.LastModeMovingVacuum
public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import all TiltedIsing.Impl.Transfer.LastModeSourceFormulaStopping
import TiltedIsing.Impl.Transfer.LastModeMovingGridMoment
import Mathlib.Tactic

/-! # Nearest-mode stop with the sampled reference normalization -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

private theorem sampledStop_physicalCutoff_of_plateau
    (D : AdaptedInfraredCutoffData) (physical : PhysicalDispersionSetup)
    (hCenter : ∀ ω, D.shell.p ω = physicalDispersionPointCoordinates physical ω)
    (hCutoff : adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff physical)
    (ω : Fin 2)
    (x q : ℝ × ℝ) (hx : rgFourierProjection x =
      rgFourierProjection (D.shell.p ω + q))
    (hsmall : ‖q‖ < Real.pi) (hq : adaptedInfraredCutoff D 0 q = 1) :
    1 ≤ physicalDispersionCutoff physical x := by
  have h₁ := congrArg Prod.fst hx
  have h₂ := congrArg Prod.snd hx
  change (x.1 : AddCircle (2 * Real.pi)) = (D.shell.p ω + q).1 at h₁
  change (x.2 : AddCircle (2 * Real.pi)) = (D.shell.p ω + q).2 at h₂
  rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h₁ h₂
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  rw [zsmul_eq_mul] at hm hn
  have hperiod : x = D.shell.p ω + q +
      (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ)) := by
    apply Prod.ext
    · change x.1 = (D.shell.p ω + q).1 + 2 * Real.pi * (m : ℝ)
      linarith
    · change x.2 = (D.shell.p ω + q).2 + 2 * Real.pi * (n : ℝ)
      linarith
  rw [hperiod, physicalDispersionCutoff_periodic]
  have hq₁ : |q.1| < Real.pi := (le_max_left |q.1| |q.2|).trans_lt hsmall
  have hq₂ : |q.2| < Real.pi := (le_max_right |q.1| |q.2|).trans_lt hsmall
  have hd := physicalTorusChartDifference_add_interior_shell (D.shell.p ω) q
    (abs_lt.mp hq₁).1 (abs_lt.mp hq₁).2 (abs_lt.mp hq₂).1 (abs_lt.mp hq₂).2
  have hlocal : physicalDispersionAdaptedCutoff physical
      (physicalTorusChartDifference (D.shell.p ω + q)
        (physicalDispersionPointCoordinates physical ω)) = 1 := by
    rw [← hCenter, hd, ← hCutoff, hq]
  have hnonneg (v : ℝ × ℝ) : 0 ≤ physicalDispersionAdaptedCutoff physical v := by
    rw [← hCutoff]
    exact (infraredCutoff_value_bounds D.shell _).1
  let a (i : Fin 2) := physicalDispersionAdaptedCutoff physical
    (physicalTorusChartDifference (D.shell.p ω + q)
      (physicalDispersionPointCoordinates physical i))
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

set_option backward.isDefEq.respectTransparency false in
/-- A common lower outer scale and zero separation fix the size threshold
before the sampled chart, torus or twist. The two actual slow modes are
nearest in the common grid and lie on the plateau through the positive
stop. The terminal field scale uses the sampled reference normalization
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_exists_sampledStop_of_uniformGeometry
    (H B sMin sep : ℝ) (hB : 0 < B) (hs : 0 < sMin) (hsep : 0 < sep) :
    ∃ N₀ : ℕ, ∀ (D : AdaptedInfraredCutoffData) (history : SourceCriticalHistory)
      (F : DressedDispersionSourceFastFamily)
      (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar),
      (∀ ω, D.shell.p ω = physicalDispersionPointCoordinates (sourceFastSetup F z) ω) →
      adaptedInfraredCutoff D 0 = physicalDispersionAdaptedCutoff (sourceFastSetup F z) →
      Real.sqrt 2 * ‖D.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B →
      sMin ≤ infraredScale D.shell 0 →
      sep ≤ dist (rgFourierProjection (D.shell.p 0)) (rgFourierProjection (D.shell.p 1)) →
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D history.lambda)
      (∀ j, 0 < R.Z j) →
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ H → N₀ ≤ T.scale →
      ∀ (y : Fin 3 → ℂ), ∃ S : LastModeMovingCoordinates T y,
        (⟨S.family, S.member⟩ : Σ F' : DressedDispersionSourceFastFamily,
          DressedSourceParameter F'.toSmall.s₀.1 F'.toSmall.bStar) = ⟨F, z⟩ ∧
        (∀ ω, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
          (S.order (Fin.natAdd S.discarded ω)).val = 1) ∧
        (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
          (rgFourierProjection (D.shell.p ω)) (S.mode ω)) ∧
        S.mode 0 ≠ S.mode 1 ∧
        (∀ ω, rgFourierProjection (D.shell.p ω + S.q ω) = S.mode ω ∧
          ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (D.shell.p ω))) ∧
        B ≤ (T.scale : ℝ) * infraredScale D.shell (S.J + 1) ∧
        (T.scale : ℝ) * infraredScale D.shell (S.J + 1) < 2 * B ∧
        (∀ j ≤ S.J + 1, ∀ ω, adaptedInfraredCutoff D j (S.q ω) = 1) ∧
        S.scale ^ 2 = (T.scale : ℂ) / R.Z S.J ∧
        S.scale = (Real.sqrt ((T.scale : ℝ) / R.Z S.J) : ℂ) ∧
        (∀ ν, ‖S.q ν‖ < Real.pi ∧
          S.q ν = physicalTorusChartDifference (S.momentum
            (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ν)))) (D.shell.p ν)) ∧
        ∃ η : Fin S.discarded → Fin 2, ∀ i, 0 < adaptedInfraredCutoff D 0
          (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p (η i))) := by
  classical
  obtain ⟨N₀, hThreshold⟩ := lastMode_stoppingThreshold_of_uniformBounds (H := H) (B := 2 * B) hs hsep
  refine ⟨N₀, ?_⟩
  intro D history F z hCenter hCutoff hchart hScale hSeparation R hZ T hT hSize y
  let p := D.shell.p
  have hN := hThreshold T hSize
  have hstart : 2 * B ≤ (T.scale : ℝ) * infraredScale D.shell 0 :=
    hN.1.trans (mul_le_mul_of_nonneg_left hScale (by positivity))
  have hsmall := hN.2.1
  have hsep := hN.2.2.trans_le hSeparation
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
    lastMode_stoppingPlateau D k q hB hT hchart ((by linarith : B ≤ 2 * B).trans hstart) hk hnorm
  have hselected (ω : Fin 2) :
      ∃ i : FirstStepConvolutionSlow (witnessMovingModeCutoff T y (sourceFastSetup F z)),
        rgFourierProjection (torusFirstStepActualModeMomentum y
          ((torusFirstStepCharacterModeIndex T).symm i.val)) = k ω ∧
        1 ≤ witnessMovingModeCutoff T y (sourceFastSetup F z) i.val := by
    obtain ⟨η, hη⟩ := witnessLastMode_exists_actualCharacter T y (k ω) (hk ω).1
    have hp := sampledStop_physicalCutoff_of_plateau D (sourceFastSetup F z) hCenter hCutoff ω _ (q ω)
      (hη.trans (hmomentum ω).symm)
      ((hnorm ω).trans_lt ((hcover ω).trans_lt hsmall)) (hplateau 0 (Nat.zero_le J) ω)
    have hmodeCutoff :
        1 ≤ witnessMovingModeCutoff T y (sourceFastSetup F z) (torusFirstStepCharacterModeIndex T η) := by
      simpa only [witnessMovingModeCutoff, Equiv.symm_apply_apply] using hp
    refine ⟨⟨torusFirstStepCharacterModeIndex T η, zero_lt_one.trans_le hmodeCutoff⟩,
      ?_, hmodeCutoff⟩
    simpa only [Equiv.symm_apply_apply, rgFourierProjection] using hη
  choose selected hmode hp using hselected
  have hinj : Function.Injective selected := by
    intro i j he
    have h := (hmode i).symm.trans ((congrArg (fun ix :
      FirstStepConvolutionSlow (witnessMovingModeCutoff T y (sourceFastSetup F z)) =>
        rgFourierProjection (torusFirstStepActualModeMomentum y
          ((torusFirstStepCharacterModeIndex T).symm ix.val))) he).trans (hmode j))
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  obtain ⟨m, order, horder⟩ := exists_lastModeMovingOrder selected hinj
  have hJ : J ≠ 0 := by
    rintro rfl
    exact (not_lt_of_ge hstart) hhi
  obtain ⟨Jstop, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ
  let t : ℂ := Real.sqrt ((T.scale : ℝ) / R.Z Jstop)
  have hNpos : 0 < (T.scale : ℝ) := Nat.cast_pos.mpr T.scale.pos
  have ht : t ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hNpos (hZ Jstop))).ne'
  let S : LastModeMovingCoordinates T y := ⟨F, z, m, order, Jstop, q, t, ht⟩
  have hmode' (ω : Fin 2) : S.mode ω = k ω := by
    simpa only [S, LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
      Equiv.symm_apply_apply, horder] using hmode ω
  refine ⟨S, rfl, ?_, ?_, ?_, ?_, hlo, hhi, hplateau, ?_, rfl, ?_, ?_⟩
  · intro ω
    change witnessMovingModeCutoff T y (sourceFastSetup F z) (order (Fin.natAdd m ω)).val = 1
    rw [horder]
    exact le_antisymm (witnessMovingCutoff_mem_Icc F z _).2 (hp ω)
  · intro ω
    rw [hmode' ω]
    exact hk ω
  · rw [hmode' 0, hmode' 1]
    exact hne
  · intro ω
    rw [hmode' ω]
    exact ⟨hmomentum ω, hnorm ω⟩
  · change (Real.sqrt ((T.scale : ℝ) / R.Z Jstop) : ℂ) ^ 2 = (T.scale : ℂ) / R.Z Jstop
    rw [← Complex.ofReal_pow, Real.sq_sqrt (div_nonneg hNpos.le (hZ Jstop).le),
      Complex.ofReal_div, Complex.ofReal_natCast]

  · intro ν
    have hshort : ‖S.q ν‖ < Real.pi :=
      (hnorm ν).trans_lt ((hcover ν).trans_lt hsmall)
    refine ⟨hshort, (S.selectedChartDifference_eq_of_short D.shell.p ν ?_ hshort).symm⟩
    rw [hmode' ν]
    exact hmomentum ν
  · have hd (i : Fin S.discarded) : ∃ ν, 0 < adaptedInfraredCutoff D 0
        (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p ν)) := by
      let v ν := adaptedInfraredCutoff D 0
        (physicalTorusChartDifference (S.discardedMomentum i) (D.shell.p ν))
      have hp : 0 < v 0 + v 1 := by
        dsimp only [v]
        rw [hCutoff, hCenter 0, hCenter 1]
        change 0 < physicalDispersionCutoff (sourceFastSetup F z) (S.discardedMomentum i)
        exact (S.order (Fin.castAdd 2 i)).property
      by_cases h : 0 < v 0
      · exact ⟨0, h⟩
      · exact ⟨1, by linarith [le_of_not_gt h]⟩
    choose η hη using hd
    exact ⟨η, hη⟩

end TiltedIsing.Impl.Transfer
