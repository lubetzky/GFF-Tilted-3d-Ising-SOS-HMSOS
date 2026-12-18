-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceTerminalChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceCausalRatio
public import TiltedIsing.Impl.Transfer.WitnessGridChartBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Curvature
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import Mathlib.Tactic

/-! # The native terminal action from the last incoming chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeTerminalMemberRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

/-- A small balanced incoming chart on the full native active array gives
the terminal action and vacuum readouts on that same packet. The
covariance cap, active count and terminal norm conversion are uniform.
The projected chart equality is in incoming field units and includes
the last kinetic subtraction. -/
theorem physicalT3_nativeTerminalReadout_on_member_of_chart
    (support H lo hi : ℝ)
    (hsupport : 0 < support) (hH : 0 < H) (hlo : 0 < lo) (hhi : 0 ≤ hi) :
    ∃ cap e₀ η C : ℝ, 0 < cap ∧ 0 < e₀ ∧ 0 < η ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let O := P.O i y
        let A := movingNativeChart O
        ∀ (V : JetKernel A.shell.p)
          (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
        PhysicalT3ReferenceHistory A V u →
        ∀ e : ℝ, 0 ≤ e → e ≤ e₀ →
        (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
        ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
          {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
          {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
          (frame : LastModeMovingCoordinates T G.twist) (r : ℝ)
          (selected : Fin 2 → Fin G.modes) (J : ℕ),
        PhysicalT3TerminalGeometry G A u selected J lo hi → rgTorusShapeNorm T ≤ H →
        2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
          dist (rgFourierProjection (A.shell.p 0)) (rgFourierProjection (A.shell.p 1)) →
        let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites
          (∅ : Finset CoefficientRgEdge) 0
        let Y := physicalT3RegularMoment G A u UV J
        let μ := grassmannScalarPart G.modes Y
        let K := Matrix.diagonal fun i => -KernelChart.z (u J).1 *
          linearDispersion A.shell (G.grid i).1 (physicalT3NativeMomentum G A i)
        let D := physicalNativeShellChart A
        let proj := ExteriorAlgebra.map (G.projection D J)
        μ ≠ 0 →
        ∀ (κ ρ : ℝ), 0 ≤ κ → 1 ≤ ρ →
        ∀ (U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)),
        WitnessGridChartBalanced U → ‖U‖ ≤ η →
        proj (finiteVolumeConnectedInteraction (μ⁻¹ • Y) + bilinearForm G.modes K) =
          proj (G.read D κ ρ J U) →
        let W₀ := physicalT3NativeStoppedPolynomial G A u J selected UV
        let aug := grassmannScalarPart 2 W₀
        let bare w := (T.scale : ℂ) *
          (physicalT3TerminalDenominator G A J (u J).1 (selected w) / (1 + KernelChart.z (u J).1))
        let order k := physicalT3NativeTerminalVacuumOrder G A u J selected UV k
        let ℓ := ∑' k, order k
        aug ≠ 0 ∧ Summable (fun k => ‖order k‖) ∧ aug = μ * Complex.exp ℓ ∧ ‖ℓ‖ ≤ C * ‖U‖ ∧
          ∃ up um v : ℂ, aug⁻¹ • W₀ = NormedSpace.exp
            ((bare 0 + up) • pair 0 0 + (bare 1 + um) • pair 1 1 + v • (pair 0 0 * pair 1 1)) ∧
            ‖up‖ + ‖um‖ + ‖v‖ ≤ C * ‖U‖ := by
  classical
  obtain ⟨capRatio, e₀, C₀, hcapRatio, he₀, _, hRatio⟩ :=
    physicalT3_nativeReferenceRatio_le_of_quarticBound support hsupport
  obtain ⟨capCurv, hcapCurv, hCurv⟩ := physicalT2_remainingCurvature_of_member support hsupport
  obtain ⟨I, _, capJet, _, _, _, _, hI, _, hcapJet, _, _, _, _, hJets⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound support hsupport
  let c := I⁻¹
  have hc : 0 < c := inv_pos.mpr hI
  let B := (10 * H) / (c * Real.pi)
  obtain ⟨n, hCount⟩ := physicalT3_nativeTerminalActive_card_le hH hhi hI.le
  obtain ⟨M, hM, hPrepared⟩ := physicalT3_nativeTerminalPrepared_le_of_chart n H lo hi I hlo
  obtain ⟨τ, L, hτ, hL, hReadout⟩ := physicalT3_nativeTerminalReadout_of_prepared n B (by positivity)
  let η := τ / max 1 M
  have hMax : 0 < max 1 M := one_pos.trans_le (le_max_left _ _)
  refine ⟨min capRatio (min capCurv capJet), e₀, η, L * max 1 M,
    lt_min hcapRatio (lt_min hcapCurv hcapJet), he₀, div_pos hτ hMax, mul_pos hL hMax, ?_⟩
  intro W s b P hs i y O A V u hHistory e he he₀' hQuartic F β hβ ξ hξ T hT G frame r selected J
    hGeo hShape hSep UV Y μ K D proj hμ κ ρ hκ hρ U hBalanced hU hProj W₀ aug bare order ℓ
  let z j := KernelChart.z (u j).1
  have hz (j : ℕ) : ‖z j‖ ≤ 1 / 4 :=
    ((hRatio W s b P (hs.trans (min_le_left _ _)) i y V u hHistory e he he₀' hQuartic j).2.trans
      (by norm_num)).le
  obtain ⟨hInv, _, _, _⟩ := hJets i.val (P.fast i) rfl (P.support_eq i).le
    (hs.trans ((min_le_right _ _).trans (min_le_right _ _))) y O (P.chart i y)
  have hInv' : ‖A.A.symm.toContinuousLinearMap‖ ≤ I := hInv
  have hLin (w : Fin 2) (q : ℝ × ℝ) : c * ‖q‖ ≤ ‖linearDispersion A.shell w q‖ := by
    have hh := A.A.symm.toContinuousLinearMap.le_opNorm (A.A q)
    change ‖A.A.symm (A.A q)‖ ≤ ‖A.A.symm.toContinuousLinearMap‖ * ‖A.A q‖ at hh
    rw [A.A.symm_apply_apply] at hh
    rw [adaptedLinearDispersion_norm]
    have h := hh.trans (mul_le_mul hInv' (momentumProductNorm_le _) (norm_nonneg _) hI.le)
    unfold c
    rwa [inv_mul_eq_div, div_le_iff₀ hI, mul_comm]
  have hNear := hGeo.2.2.2.1
  have hSelected : Function.Injective selected := by
    intro v w h
    simpa only [hNear.1] using congrArg (fun j => (G.grid j).1) h
  have hCard := hCount G A J hShape hInv' hGeo.2.2.1
  obtain ⟨m, E, hm, hE, hCovSupport, hSupport⟩ :=
    physicalT3_nativeTerminalActive_embedding G A J (u J).1 selected hSelected
      hGeo.2.2.2.2.1 hCard
  have hCurv' (j : Fin G.modes) (_ : j ∉ Finset.univ.image selected)
      (hχ : nativeAdaptedInfraredCutoff A J (physicalT3NativeMomentum G A j) ≠ 0) :
      ‖(localDispersion A.shell (G.grid j).1 (physicalT3NativeMomentum G A j) -
          linearDispersion A.shell (G.grid j).1 (physicalT3NativeMomentum G A j)) /
        criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) (J-1)‖ ≤
        (1/2) * ‖linearDispersion A.shell (G.grid j).1 (physicalT3NativeMomentum G A j)‖ := by
    have hj : (J-1)+1 = J := by have := hGeo.1; omega
    have hZ := hHistory.scalar_normalization J (J-1) (Nat.sub_le ..)
    rw [hZ]
    have h := hCurv W s b P (hs.trans ((min_le_right _ _).trans (min_le_left _ _)))
      i y z hz (J-1) (G.grid j).1 (physicalT3NativeMomentum G A j)
    dsimp only at h
    rw [hj] at h
    have hNonneg := norm_nonneg
      (linearDispersion A.shell (G.grid j).1 (physicalT3NativeMomentum G A j))
    exact (h hχ).trans (by linarith only [hNonneg])
  have hCov := physicalT3_nativeTerminalCovariance_le_of_curvature G A J (u J).1 selected
    hH hc hShape hNear (hz J) hLin hCurv'
  let subproj := finiteVolumeActiveModeProjection (Finset.univ.image E)
  have hSub : (Finset.univ.image E) ⊆ coefficientRgRetainedCutoffModes D J
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist D) ∘ G.grid) := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSupport a⟩
  have hRead := congrArg (ExteriorAlgebra.map subproj) hProj
  have hComp : subproj.comp (G.projection D J) = subproj :=
    finiteVolumeActiveModeProjection_comp _ _ hSub
  simp only [proj, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hComp] at hRead
  have hNorm := hPrepared G A u J UV E hm hShape hInv' (hz J)
    hSupport hGeo.2.1 hGeo.2.2.1 κ ρ hκ hρ U hBalanced hRead
  let normV := ‖physicalT3NativeTerminalPrepared G A u J UV E‖
  have hn : normV ≤ max 1 M * ‖U‖ :=
    hNorm.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  have hnτ : normV ≤ τ := by
    apply hn.trans
    rw [mul_comm]
    exact (le_div_iff₀ hMax).mp hU
  obtain ⟨hAug, hSum, hVac, hSmall, up, um, v, hAct, hCost⟩ :=
    hReadout m hm hβ hξ hT G frame O (P.cut i) r u J selected lo hi H E hGeo hShape hSep
      hE hCovSupport (fun j => hCov (E (Fin.castAdd 2 j))) hμ hnτ
  have hbound : L * normV ≤ (L * max 1 M) * ‖U‖ :=
    (mul_le_mul_of_nonneg_left hn hL.le).trans_eq (by ring)
  exact ⟨hAug, hSum, hVac, hSmall.trans hbound, up, um, v, hAct, hCost.trans hbound⟩

end

end TiltedIsing.Impl.RG.Packet3
