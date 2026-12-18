-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceQuadraticOutgoingCount
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
public import TiltedIsing.Impl.RG.SelectedCausalFlowCaps
import TiltedIsing.Impl.Reference.GMT17NativeCutoffGevrey
import TiltedIsing.Impl.RG.CoefficientRgMatchedCausalNormalization
import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCausalJetsUniform
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceCenteredShellUniform
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets

/-! # Centered source shell rows on the native C.3 cutoff -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 TiltedIsing.Impl.Reference.GMT17NativeShell

set_option backward.isDefEq.respectTransparency false in
/-- The native C.3 parent-row and displaced Gram bounds are uniform on the
 chart. The spatial and shell constants are chosen before the
moving member and the causal history. -/
theorem packet8NativeCenteredShell_uniform_of_supportBound (B : ℝ) (hB : 0 < B) :
    ∃ I M η cap : ℝ, 0 < I ∧ 0 < M ∧ 0 < η ∧ 0 < cap ∧
    ∀ κCap > (0 : ℝ), ∃ κ c₁ cΓ C : ℝ,
      0 < κ ∧ κ ≤ κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W B s b), s.val ≤ cap →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let D := physicalNativeShellChart (movingNativeChart (P.O i y))
        ‖D.A.symm.toContinuousLinearMap‖ ≤ I ∧ ‖D.A.toContinuousLinearMap‖ ≤ M ∧
        D.shell.dStar.val ≤ 1 ∧
        ∀ (z Z : ℕ → ℝ), z 0 = 0 → Z 0 = 1 →
          (∀ k, Z (k + 1) = Z k * (1 + z (k + 1))) →
          (∀ k, |z k| ≤ η) → ∀ j,
          let G := criticalCausalShells (criticalHalfCutoff D)
            (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false)
            z Z false j
          ‖jetAdaptedMomentumInverse D‖ * (4 * infraredScale D.shell j) < Real.pi ∧
          SourceRGShellBounds D j κ c₁ cΓ G ∧
          Nonempty (HmsosSampledCenteredSourceShell D j (sourceRGShellPairing D G)
            κ c₁ cΓ C (4 * I)) := by
  obtain ⟨I, M, S, _, _, E, Q, hI, hM, hS, _, _, hE, hQ, hOuter⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  let Index := {x : (w : LiquidHoneycombWeights) × (F : DressedDispersionSourceFastFamily) ×
      DressedSourceParameter F.s₀.val F.bStar × AdaptedInfraredCutoffData //
      x.2.1.source.chart = kasteleynFamilyChart x.1 ∧
      firstStepFamilyMovingSupportConstant x.2.1.source ≤ B ∧ x.2.1.s₀.val ≤ S ∧
      S2PhysicalChart x.2.1 x.2.2.1 x.2.2.2}
  let O (i : Index) := i.val.2.2.2
  let D (i : Index) := physicalNativeShellChart (movingNativeChart (O i))
  have hChart (i : Index) := hOuter i.val.1 i.val.2.1 i.property.1 i.property.2.1
    i.property.2.2.1 i.val.2.2.1 (O i) i.property.2.2.2
  have hScale (i : Index) : (D i).shell.dStar.val ≤ (O i).shell.dStar.val := by
    change (O i).shell.dStar.val / 2 ≤ (O i).shell.dStar.val
    linarith only [(O i).shell.dStar.property]
  have hDisp (i : Index) (n : ℕ) (q : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ (n + 2) (D i).shell.D q‖ ≤
        E * (Q / (D i).shell.dStar.val)^n * (Nat.factorial (n + 2) : ℝ)^2 := by
    refine ((hChart i).2.2.1 n q).trans ?_
    have hRatio := div_le_div_of_nonneg_left hQ.le (D i).shell.dStar.property (hScale i)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hQ.le (O i).shell.dStar.property.le) hRatio n) hE.le)
      (sq_nonneg _)
  obtain ⟨η, S', A, R, hη, hS', hA, hR, hJets⟩ :=
    causalShells_uniformJets_of_scaledDerivatives D unitProfile
      TiltedIsing.Impl.Reference.GMT17Native.unitProfile_gevrey (fun _ => rfl)
      hM hI hE hQ (fun i => (hChart i).2.1) (fun i => (hChart i).1) hDisp
  let cap := min S (min S' (min 1 (Real.pi / (16 * I))))
  have hCap : 0 < cap := lt_min hS (lt_min hS' (lt_min one_pos (by positivity [Real.pi_pos])))
  refine ⟨I, M, η, cap, hI, hM, hη, hCap, ?_⟩
  intro κCap hκCap
  obtain ⟨κ, c₁, cΓ, C, hκ, hκLe, hc₁, hcΓ, hC, hShell⟩ :=
    hmsosSampledCenteredSourceShell_uniform_of_jets hI hA hR hκCap
  refine ⟨κ, c₁, cΓ, C, hκ, hκLe, hc₁, hcΓ, hC, ?_⟩
  intro W s b P hs i y D'
  have hy := P.chart i y
  let ind : Index := ⟨⟨i.val, P.fast i, y, P.O i y⟩, rfl, (P.support_eq i).le,
    hs.trans (min_le_left _ _), hy⟩
  have hDScale : D'.shell.dStar.val ≤ s.val :=
    (hScale ind).trans_eq (congrArg Subtype.val hy.1)
  have hD₁ : D'.shell.dStar.val ≤ 1 :=
    hDScale.trans (hs.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hDS : D'.shell.dStar.val ≤ S' := hDScale.trans
    (hs.trans ((min_le_right ..).trans (min_le_left ..)))
  have hDπ : D'.shell.dStar.val ≤ Real.pi / (16 * I) :=
    hDScale.trans (hs.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  have hInv : ‖jetAdaptedMomentumInverse D'‖ ≤ 2 * I :=
    (jetAdaptedMomentumInverse_norm_le D').trans (mul_le_mul_of_nonneg_left (hChart ind).1 (by norm_num))
  refine ⟨(hChart ind).1, (hChart ind).2.1, hD₁, ?_⟩
  intro z Z hz hZ hStep hSmall j G
  have hGeom : ‖jetAdaptedMomentumInverse D'‖ * (4 * infraredScale D'.shell j) ≤ Real.pi / 2 := by
    calc
      _ ≤ (2 * I) * (4 * D'.shell.dStar.val) := mul_le_mul hInv
        (mul_le_mul_of_nonneg_left (infraredScale_le_dStar D'.shell j) (by norm_num))
        (mul_nonneg (by norm_num)
          (div_nonneg D'.shell.dStar.property.le (by positivity) : 0 ≤ infraredScale D'.shell j))
        (mul_nonneg (by norm_num) hI.le)
      _ ≤ _ := by
        have h := (le_div_iff₀ (by positivity : 0 < 16 * I)).mp hDπ
        linarith
  have hJ := hJets ind hDS z Z hz hZ hStep j (fun k _ => hSmall k)
  obtain ⟨shell⟩ := hShell D' j G (hChart ind).1 hD₁ (fun w => (hJ w).1)
    (fun w => (hJ w).2.1) (fun w => (hJ w).2.2)
  exact ⟨hGeom.trans_lt (half_lt_self Real.pi_pos),
    ⟨⟨fun w => (hJ w).2.1, ⟨shell.control⟩⟩, fun w n => (hJ w).1.of_le (by simp)⟩,
    ⟨shell⟩⟩

/-- A scale cap chosen before the stopped family gives centered estimates on
its actual normalized shells. The causal ratio enters the small regime
eventually with a temperature cutoff independent of the shell depth. -/
theorem packet8NativeCenteredShell_along_withScaleCap (support : P188.Pos) :
    ∃ I M cap : ℝ, 0 < I ∧ 0 < M ∧ 0 < cap ∧
    ∀ κCap > (0 : ℝ), ∃ κ c₁ cΓ C : ℝ,
      0 < κ ∧ κ ≤ κCap ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      ∀ {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
        (P : P188.Selection F W support), P.s.val ≤ cap →
        Packet8SelectedCausalFlowCapsAlong P →
        P188.Along P fun _ T =>
          ‖T.native.A.symm.toContinuousLinearMap‖ ≤ I ∧
          ‖T.native.A.toContinuousLinearMap‖ ≤ M ∧ T.native.shell.dStar.val ≤ 1 ∧
          ∀ j, ‖jetAdaptedMomentumInverse T.native‖ *
                (4 * infraredScale T.native.shell j) < Real.pi ∧
            SourceRGShellBounds T.native j κ c₁ cΓ (T.shells j) ∧
            Nonempty (HmsosSampledCenteredSourceShell T.native j
              (sourceRGShellPairing T.native (T.shells j)) κ c₁ cΓ C (4 * I)) := by
  obtain ⟨I, M, η, cap, hI, hM, hη, hCap, hUniform⟩ :=
    packet8NativeCenteredShell_uniform_of_supportBound support.val support.property
  refine ⟨I, M, cap, hI, hM, hCap, fun κCap hκCap => ?_⟩
  obtain ⟨κ, c₁, cΓ, C, hκ, hκLe, hc₁, hcΓ, hC, hShell⟩ := hUniform κCap hκCap
  refine ⟨κ, c₁, cΓ, C, hκ, hκLe, hc₁, hcΓ, hC, fun {F W} P hScale hFlow => ?_⟩
  obtain ⟨_, B, _, _, _, _, hB, _, _, _, _, _, hAlong⟩ := hFlow
  let d β := coefficientRgMovingScale P.B.val P.q.val β
  have hd : Tendsto d atTop (nhds 0) :=
    firstBulkRate_tendsto_zero P.B.val P.q.val P.q.property
  have hSmall : Tendsto (fun β => B * (d β) ^ 2) atTop (nhds 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hd.pow 2).const_mul B
  filter_upwards [hAlong, hSmall.eventually_le_const hη] with β hAt hβ
  intro h ξ i sites
  let T := P188.run P β h ξ i sites
  obtain ⟨_, hFlow, _⟩ := hAt h ξ i sites
  obtain ⟨_, _, O, _, hCausal, hBounds, hdO, hHistory, _⟩ := hFlow
  have hNorm := O.toProduction.hasCausalNormalization_of_flowIsCausal hCausal hBounds
  have hz (k : ℕ) : |T.normalization.z k| ≤ η := by
    cases k with
    | zero => rw [T.normalization.z_zero, abs_zero]; exact hη.le
    | succ k =>
      have hRatio := hNorm.ratio_eq_scalarJet k
      change _ = (criticalCausalNormalization
        (criticalCanonicalNormalizationJet T.native O.flow.history.lambda)).z (k + 1) at hRatio
      rw [← hHistory] at hRatio
      change _ = T.normalization.z (k + 1) at hRatio
      rw [← hRatio]
      exact ((hNorm.2.2 k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ O.toProduction.dBeta_pos.le hdO 2) hB.le)).trans hβ
  obtain ⟨hInv, hForward, hCut, hRows⟩ := hShell W P.s P.b P.P hScale i T.parameter
  exact ⟨hInv, hForward, hCut, hRows T.normalization.z T.normalization.Z
    T.normalization.z_zero T.normalization.Z_zero (fun k => (T.normalization.step k).2) hz⟩

end TiltedIsing.Impl.RG.Weak51
