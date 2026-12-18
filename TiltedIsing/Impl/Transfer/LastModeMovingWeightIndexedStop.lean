-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingCausalStopping
import Mathlib.Tactic

/-! # Common stopping geometry for weight-indexed moving first integrations -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge

/-- At each selected matched member above the input temperature threshold,
a common upper bound on
the adapted chart, a positive lower outer scale, and a positive separation
of the two dressed centers give the same stopping constants for the entire
family. The chosen stop preserves the member's own fast setup and the actual
zero-source Berezin polynomial (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_selectedMemberStop_of_uniformGeometry
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ} {dBeta : ℝ → ℝ}
    (βmin : ℝ)
    (matched : ∀ (β : {β // β ∈ D.betaRange ∧ βmin ≤ β})
      (ξ : {ξ // ξ ∈ D.parameterRange}) (w : K),
      LastModeMatchedDispersion β.val w.val.toLiquidHoneycombWeights
        (Dsp β.val ξ.val w.val.toLiquidHoneycombWeights) (dBeta β.val))
    (F : {β // β ∈ D.betaRange ∧ βmin ≤ β} → {ξ // ξ ∈ D.parameterRange} →
      K → DressedDispersionSourceFastFamily)
    (A sMin sep : ℝ) (hsMin : 0 < sMin) (hsep : 0 < sep)
    (hgeom : ∀ (β : {β // β ∈ D.betaRange ∧ βmin ≤ β})
      (ξ : {ξ // ξ ∈ D.parameterRange}) (w : K),
      let M := matched β ξ w
      ‖M.infrared.A.toContinuousLinearMap‖ ≤ A ∧
      sMin ≤ infraredScale M.infrared.shell 0 ∧
      sep ≤ dist (rgFourierProjection (M.infrared.shell.p 0))
        (rgFourierProjection (M.infrared.shell.p 1))) :
    ∃ (B : ℝ) (N₀ : ℕ), 0 < B ∧
      ∀ (β : {β // β ∈ D.betaRange ∧ βmin ≤ β})
      (ξ : {ξ // ξ ∈ D.parameterRange}) (w : K),
        let M := matched β ξ w
        ∀ (z : DressedSourceParameter (F β ξ w).toSmall.s₀.1 (F β ξ w).toSmall.bStar),
          sourceFastSetup (F β ξ w) z = M.physical → M.infrared.shell.chi = M.physical.chi →
        ∀ (T : RGTorusShape) (hT : T ∈ D.tori), N₀ ≤ T.scale →
        ∀ (y : Fin 3 → ℂ) (hy : IsUnitTwist y) (E : Finset FirstSourceEdge),
        ∃ S : LastModeMovingCoordinates T y,
          (⟨S.family, S.member⟩ : Σ f : DressedDispersionSourceFastFamily,
            DressedSourceParameter f.toSmall.s₀.1 f.toSmall.bStar) = ⟨F β ξ w, z⟩ ∧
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
              (Fintype.equivFin _ (S.order (Fin.natAdd S.discarded ω))))
              (M.infrared.shell.p ω)) ∧
          B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) ∧
          (T.scale : ℝ) * infraredScale M.infrared.shell (S.J + 1) < 2 * B ∧
          (∀ j ≤ S.J + 1, ∀ ω, adaptedInfraredCutoff M.infrared j (S.q ω) = 1) ∧
          S.scale ^ 2 = (T.scale : ℂ) / M.torusHistory.Z S.J ∧
          berezin 2 (S.polynomial D β.val ξ.val hT w.val.toLiquidHoneycombWeights E 0) =
            rgBerezin D β.val β.property.1 ξ.val ξ.property T hT w.val.toLiquidHoneycombWeights y hy.1 (fun _ => 0) := by
  let H := D.shapeConstant
  let B := max 1 (Real.sqrt 2 * A * ((2 * Real.pi) * H))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := lastMode_stoppingThreshold_of_uniformBounds
    (H := H) (B := 2 * B) hsMin hsep
  refine ⟨B, N₀, hB, ?_⟩
  intro β ξ w M z hP hχ T hT hN y hy E
  obtain ⟨hA, hs, hc⟩ := hgeom β ξ w
  obtain ⟨hsize, hshort, hcenters⟩ := hN₀ T hN
  have hchart : Real.sqrt 2 * ‖M.infrared.A.toContinuousLinearMap‖ * ((2 * Real.pi) * H) ≤ B :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA (Real.sqrt_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) D.shapeConstant_pos.le)).trans (le_max_right _ _)
  have hstart : 2 * B ≤ (T.scale : ℝ) * infraredScale M.infrared.shell 0 :=
    hsize.trans (mul_le_mul_of_nonneg_left hs (by positivity))
  exact M.exists_movingCausalStoppedReadout_of_setup D β.property.1 ξ.property T hT y hy (F β ξ w) z hP hχ
    hB (D.bounded_shape T hT) hchart hstart hshort (hcenters.trans_le hc) E

end TiltedIsing.Impl.Transfer
