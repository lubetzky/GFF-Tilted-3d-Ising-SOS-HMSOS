-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormula
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import TiltedIsing.Impl.RG.DressedDispersionShellDerivation
import TiltedIsing.Impl.RG.JetKernelOneStepLowFunctions
import Mathlib.Tactic

/-! # Physical stopping coordinates after the bare matching shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- Choose the physical ordering and the cutoff through the successor
scale of the last causal absorption. The rescaling and the Berezin
Jacobian use the normalization (Z_J), while the two retained modes
lie on the plateau through cutoff (J+1) (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMatchedDispersion.exists_movingCausalStoppedReadout_of_setup
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ} {δ : ℝ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (T : RGTorusShape) (hTmem : T ∈ D.tori) (y : Fin 3 → ℂ) (hy : IsUnitTwist y)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hP : sourceFastSetup F z = M.physical)
    (hχ : M.infrared.shell.chi = M.physical.chi)
    {H B : ℝ} (hB : 0 < B) (hT : rgTorusShapeNorm T ≤ H)
    (hchart : Real.sqrt 2 * ‖M.infrared.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B)
    (hstart : 2 * B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0)
    (hsmall : (2 * Real.pi) * (H / (T.scale : ℝ)) < Real.pi)
    (hsep : 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
      dist (rgFourierProjection (M.infrared.shell.p 0))
        (rgFourierProjection (M.infrared.shell.p 1)))
    (E : Finset FirstSourceEdge) :
    ∃ S : LastModeMovingCoordinates T y,
      (⟨S.family, S.member⟩ :
        Σ f : DressedDispersionSourceFastFamily,
          DressedSourceParameter f.toSmall.s₀.1 f.toSmall.bStar) = ⟨F, z⟩ ∧
      sourceFastSetup S.family S.member = M.physical ∧
      (∀ ω, witnessMovingModeCutoff T y (sourceFastSetup S.family S.member)
        (S.order (Fin.natAdd S.discarded ω)).val = 1) ∧
      (∀ ω, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgFourierProjection (M.infrared.shell.p ω)) (S.mode ω)) ∧
      S.mode 0 ≠ S.mode 1 ∧
      (∀ ω, rgFourierProjection (M.infrared.shell.p ω + S.q ω) = S.mode ω ∧
        ‖S.q ω‖ = dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω)) ∧
        ‖S.q ω‖ < Real.pi ∧
        S.q ω = physicalTorusChartDifference (S.momentum
          (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ω)))) (M.infrared.shell.p ω)) ∧
      B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) ∧
      (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) < 2 * B ∧
      (∀ j ≤ S.J + 1, ∀ ω, adaptedInfraredCutoff M.infrared j (S.q ω) = 1) ∧
      S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J ∧
      berezin 2 (S.polynomial D β ξ hTmem w E 0) = rgBerezin D β hβ ξ hξ T hTmem w y hy.1 (fun _ => 0) := by
  have hchart' := hchart.trans (by linarith : B ≤ 2 * B)
  obtain ⟨m, J, q, order, t, ht, hp, hnear, hmode, hnorm, hlo, hhi, _, htZ, hread⟩ :=
    M.exists_movingStoppedReadout_of_setup D hβ hξ T hTmem y hy F z hP hχ (by positivity)
      hT hchart' hstart hsmall hsep
  let S : LastModeMovingCoordinates T y := ⟨F, z, m, order, J, q, t, ht⟩
  have hlo' : B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) := by
    change B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (J + 1)
    rw [infraredScale_succ, ← mul_div_assoc]
    linarith
  have hhi' : (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) < 2 * B := by
    change (T.scale : ℝ) * infraredScale M.infrared.shell (J + 1) < 2 * B
    rw [infraredScale_succ, ← mul_div_assoc]
    linarith
  have hclose (ω : Fin 2) : ‖q ω‖ ≤ (2 * Real.pi) * (H / (T.scale : ℝ)) := by
    obtain ⟨k, hk, hd⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
      ((rgKasteleynModeTorus_shapeNorm T).trans_le hT) (rgKasteleynModeShift T y)
      (rgFourierProjection (M.infrared.shell.p ω))
    rw [hnorm ω]
    exact ((hnear ω).2 k hk).trans hd
  have hnorm' (ω : Fin 2) : ‖S.q ω‖ =
      dist (S.mode ω) (rgFourierProjection (M.infrared.shell.p ω)) := by
    simpa only [S, LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
      Equiv.symm_apply_apply] using hnorm ω
  refine ⟨S, rfl, hP, hp, ?_, ?_, ?_, hlo', hhi', ?_, htZ, ?_⟩
  · intro ω
    simpa only [S, LastModeMovingCoordinates.mode, LastModeMovingCoordinates.momentum,
      Equiv.symm_apply_apply] using hnear ω
  · intro he
    let p := fun ω => rgFourierProjection (M.infrared.shell.p ω)
    have h := dist_triangle (p 0) (S.mode 0) (p 1)
    rw [dist_comm (p 0) (S.mode 0), ← hnorm' 0, he, ← hnorm' 1] at h
    change dist (p 0) (p 1) ≤ ‖q 0‖ + ‖q 1‖ at h
    have hz : 2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) < dist (p 0) (p 1) := hsep
    linarith [hclose 0, hclose 1]
  · intro ω
    let p := M.infrared.shell.p ω
    let k := S.momentum (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ω)))
    have hshort := (hclose ω).trans_lt hsmall
    have hmode' : rgFourierProjection (p + q ω) = rgFourierProjection k := by
      simpa only [S, k, p, LastModeMovingCoordinates.momentum, Equiv.symm_apply_apply] using hmode ω
    refine ⟨hmode', hnorm' ω, hshort, ?_⟩
    · have h1 : |(q ω).1| < Real.pi := (le_max_left _ _).trans_lt hshort
      have h2 : |(q ω).2| < Real.pi := (le_max_right _ _).trans_lt hshort
      have hq := physicalTorusChartDifference_add_interior_shell p (q ω)
        (abs_lt.mp h1).1 (abs_lt.mp h1).2 (abs_lt.mp h2).1 (abs_lt.mp h2).2
      change q ω = physicalTorusChartDifference k p
      rw [← hq, ← lastModeCenteredMomentum_projection_sub, ← lastModeCenteredMomentum_projection_sub, hmode']
  · intro j hj ω
    let A := M.infrared.A.toContinuousLinearMap
    let s := infraredScale M.infrared.shell j
    let N : ℝ := T.scale
    have hN : 0 < N := Nat.cast_pos.mpr T.scale.pos
    have hs : 0 < s := div_pos M.infrared.shell.dStar.property (by positivity)
    have hq : momentumNorm (A (q ω)) ≤ B / N := by
      calc
        _ ≤ Real.sqrt 2 * ‖A (q ω)‖ := momentumNorm_le_sqrt_two_mul_productNorm _
        _ ≤ Real.sqrt 2 * (‖A‖ * ((2 * Real.pi) * (H / N))) :=
          mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
            (mul_le_mul_of_nonneg_left (hclose ω) (norm_nonneg _))) (Real.sqrt_nonneg _)
        _ = (Real.sqrt 2 * ‖A‖ * ((2 * Real.pi) * H)) / N := by ring
        _ ≤ B / N := div_le_div_of_nonneg_right hchart hN.le
    have hNs : B ≤ N * s := hlo'.trans
      (mul_le_mul_of_nonneg_left (jetKernelOneStep_scale_antitone M.infrared.shell hj) hN.le)
    have hps : momentumNorm (A (q ω)) ≤ s := hq.trans ((div_le_iff₀ hN).mpr (by rwa [mul_comm]))
    change M.infrared.shell.chi (A (s⁻¹ • q ω)) = 1
    apply M.infrared.shell.chi_one
    rw [map_smul]
    change momentumNorm (s⁻¹ • A (q ω)) ≤ 1
    rw [show s⁻¹ • A (q ω) = ((A (q ω)).1 / s, (A (q ω)).2 / s) by
      ext <;> simp [div_eq_mul_inv, mul_comm],
      momentumNorm_div _ _ hs, div_le_iff₀ hs, one_mul]
    exact hps
  · have hsource : torusFirstStepProjectSources T E 0 = fun _ => 0 := by
      funext e
      unfold torusFirstStepProjectSources
      apply Finset.sum_eq_zero
      intro i _
      split <;> rfl
    unfold LastModeMovingCoordinates.polynomial LastModeMovingCoordinates.firstPolynomial
    rw [hsource]
    exact hread

end TiltedIsing.Impl.Transfer
