-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderGeometric
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorUniformWindow
import TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorPrefixBudget
import all TiltedIsing.Impl.Reference.GMT17PureLocalTaylorOrderedPrefix
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorAnchoredReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSamplerResidual
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # Finite-volume estimates after central inversion

The volume comparison only needs errors for the two slopes and the
quartic. In the construction by thermodynamic limits, the exact zero
quadratic value also removes its fixed-order convergence obligation.
These are internal reductions for, GMT20 Appendix B.
-/

public section

open Filter Topology
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

/-- On the dyadic volume window the signed prefix estimate and the vacuum
conclusion need uniform finite-to-limit control only for the slopes and
quartic. -/
theorem taylorActualPlanarDefect_limitGrid_finiteSize_le_of_uniformSlopeQuarticDefects
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ b ρ D a M₀ η : ℝ, 0 < b ∧ 1 ≤ ρ ∧ 0 ≤ D ∧ 0 < a ∧ 0 < M₀ ∧ 0 < η ∧
      ∀ (t L : ℝ) (J : ℕ), |t| ≤ a → ∀ {M : ℝ}, M₀ ≤ M → M*(2 : ℝ)^J ≤ L →
        (∀ j ≤ J, ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
        (∀ j < J,
          let V := P.pureLocalPotential c0 t j
          let d := localValuesDifference (finiteLocalValues c0 L (V L)) (limitLocalValues c0 V)
          (∀ w, ‖d.grad w‖ ≤ η) ∧ ‖d.quartic‖ ≤ η) →
        (∀ j < J, scalarPart (P.pureLocalStepArgument c0 t j L) ≠ 0) ∧
        ∀ j ≤ J, let N := limitGridSize c0 L
          ∀ g, taylorJetDiameterPhysicalActivity L N j b ρ
            (P.taylorActualNormalizedPrefix c0 t L N j - P.taylorNormalizedPlanarPrefix c0 t L N j) g ≤
            ENNReal.ofReal ((D/M^2)*(L/N)^2) := by
  obtain ⟨b,ρ,D,a,M₀,η,hb,hρ,hD,ha,hM₀,hη,hwin⟩ :=
    P.taylorActualPlanarDefect_limitGrid_finiteSize_le_of_uniformLocalValueDefects c0 hc
  refine ⟨b,ρ,D,a,M₀,η,hb,hρ,hD,ha,hM₀,hη,?_⟩
  intro t L J ht M hM hL hz herr
  have hL' : 0 < L := (mul_pos (hM₀.trans_le hM) (by positivity)).trans_le hL
  refine hwin t L J ht hM hL hz (fun j hj => ⟨fun w => ?_,herr j hj⟩)
  change (2 : ℝ)^j * ‖(finiteLocalValues c0 L (P.pureLocalPotential c0 t j L)).nu w -
    (limitLocalValues c0 (P.pureLocalPotential c0 t j)).nu w‖ ≤ η
  rw [P.pureLocalPotential_localValueDefect_nu_eq_zero hc t j hL' w, norm_zero, mul_zero]
  exact hη.le

private theorem taylorActualAnchoredValue_tendsto_zero_of_inversion
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ a → ∀ k : ℕ,
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ w, Tendsto (fun L => (P.taylorActualAnchoredShellReadout c0 t L
        (limitGridSize c0 L) k).nu w) atTop (𝓝 0) := by
  obtain ⟨_,_,aS,_,_,haS,hS⟩ := P.taylorActualPrefix_shell_le_of_earlierLocalLimits c0 hc
  obtain ⟨κmax,hκmax,hrep⟩ := P.taylorActualRawPrefix_represents_of_earlierLocalLimits c0 hc
  let κ := κmax/2
  have hκ : κ ∈ Set.Ioc 0 κmax := ⟨half_pos hκmax,(half_lt_self hκmax).le⟩
  obtain ⟨ρ,hρ,hrep⟩ := hrep κ hκ
  obtain ⟨ε,D,hε,hD,hrep⟩ := hrep ρ le_rfl
  let a := min aS (ε/2)
  have ha : 0 < a := lt_min haS (half_pos hε)
  have haε : a < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨a,ha,?_⟩
  intro t ht k hlim w
  let B (L : ℝ) := 24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) *
    (D*a^2) * (2 * Real.pi * (2 : ℝ)^(k+1) / L)
  have hsmall : Tendsto B atTop (𝓝 0) := by
    simpa only [B, div_eq_mul_inv, mul_zero] using
      ((tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).const_mul
        (2 * Real.pi * (2 : ℝ)^(k+1))).const_mul
        (24 * Fintype.card (Bool × (ℤˣ × TaylorJetOrder)) * (D*a^2))
  refine squeeze_zero_norm' ?_ hsmall
  filter_upwards [hS t (ht.trans (min_le_left _ _)) k hlim,
    hrep a ⟨ha,haε⟩ t ht (k+1) (fun j hj => hlim j (Nat.le_of_lt_succ hj)),
    eventually_ge_atTop ((2*Real.pi/c0)*(2 : ℝ)^(k+1)),
    eventually_ge_atTop (2*Real.pi*(2 : ℝ)^(k+1))] with L hS hrep hsize hsize'
  let N := limitGridSize c0 L
  let I := P.taylorActualRawPrefix c0 t L N (k+1)
  have hL : 0 < L := (by positivity : 0 < 2*Real.pi*(2 : ℝ)^(k+1)).trans_le hsize'
  obtain ⟨_,_,hI,_,_,hbound⟩ := hrep.2 (k+1) le_rfl
  have he := finiteLocalValues_sub_anchored_eq_of_projected_split c0 hc hL (k+1) hsize _ _ _ hS.1
  have hv := congrArg (fun r : LocalValues => r.nu w) he
  change (finiteLocalValues c0 L (P.pureLocalPotential c0 t (k+1) L)).nu w -
    (P.taylorActualAnchoredShellReadout c0 t L N k).nu w =
    (finiteLocalValues c0 L (taylorJetReadout c0 L N I)).nu w at hv
  rw [P.pureLocalPotential_finiteLocalValues_nu_eq_zero hc t (k+1) hL w,zero_sub] at hv
  have hb := (finiteLocalValues_taylorIrrelevant_le_of_activity c0 hL (limitGridSize_pos c0 L)
    (k+1) hsize' hκ.1.le hρ (δ := D*a^2) (by positivity) I
    (orderedTaylorPrefixAtVolume_activity I hbound) (fun S h => (hI S h).2.2)).1 w
  calc
    _ = ‖-(P.taylorActualAnchoredShellReadout c0 t L N k).nu w‖ := (norm_neg _).symm
    _ = ‖(finiteLocalValues c0 L (taylorJetReadout c0 L N I)).nu w‖ := congrArg norm hv
    _ ≤ _ := hb

/-- Fixed-order convergence of the slope and quartic tests
suffices for the finite-volume construction. Central inversion and
irrelevant readout decay supply the complete actual value limit. -/
theorem pureLocalConstruction_of_positiveScale_fixedSlopeQuarticOrderLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hlimit : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ, 0 < k →
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ i, (∀ w, i ≠ LocalValuesComponent.value w) → ∀ n, ∃ v, Tendsto
        (fun L => P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i (n+1))
        atTop (𝓝 v)) :
    P.PureLocalConstruction c0 := by
  obtain ⟨a₁,ha₁,hmass⟩ := P.taylorCorrectionFreeMixedOrderMassFinite_of_smallRatios c0 hc
  obtain ⟨a₂,ha₂,hgeom⟩ := P.taylorCorrectionFreeAnchoredOrder_geometric_of_smallRatios c0 hc
  obtain ⟨a₃,ha₃,hrep⟩ := P.taylorCorrectionFreeAnchoredReadout_eq_tsum_of_orderMass c0 hc
  obtain ⟨a₄,ha₄,hzero⟩ := P.taylorActualAnchoredValue_tendsto_zero_of_inversion c0 hc
  obtain ⟨a₅,ha₅,hclose⟩ :=
    P.taylorActualAnchored_sub_correctionFree_tendsto_zero_of_earlierLocalLimits c0 hc
  let a := min a₀ (min a₁ (min a₂ (min a₃ (min a₄ a₅))))
  refine P.pureLocalConstruction_of_positiveScale_anchoredLimits c0 hc
    (show 0 < a from lt_min ha₀ (lt_min ha₁ (lt_min ha₂ (lt_min ha₃ (lt_min ha₄ ha₅))))) ?_
  intro t ht k hk hprior
  have ht₀ : |t| < a₀ := ht.trans_le (min_le_left _ _)
  have hta := ht.trans_le (min_le_right a₀ _)
  have ht₁ := hta.trans_le (min_le_left _ _)
  have hta := hta.trans_le (min_le_right a₁ _)
  have ht₂ := hta.trans_le (min_le_left _ _)
  have hta := hta.trans_le (min_le_right a₂ _)
  have ht₃ := hta.trans_le (min_le_left _ _)
  have hta := hta.trans_le (min_le_right a₃ _)
  have ht₄ := hta.trans_le (min_le_left _ _)
  have ht₅ := hta.trans_le (min_le_right _ _)
  have hz j (hj : j ≤ k) := (hprior j hj).2
  obtain ⟨K,_,hG⟩ := hgeom t ht₂ k hz
  let G L := P.taylorCorrectionFreeAnchoredShellReadout c0 t L (limitGridSize c0 L) k
  have hcomp (i : LocalValuesComponent) (hi : ∀ w, i ≠ .value w) :
      ∃ v, Tendsto (fun L => i.get (G L)) atTop (𝓝 v) := by
    refine tendsto_of_tsum_termwise (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num) ?_
      (hG.mono fun _ h n => h i n) (fun n => ?_)
    · filter_upwards [eventually_limitGridSize_admissible hc k] with L hL
      exact hrep t ht₃.le k hL.2.1 hL.2.2.1 hL.2.2.2.1 hz
        (hmass t ht₁ k hL.2.1 hL.2.2.1 hL.2.2.2.1 hz) i
    · cases n with
      | zero =>
        refine ⟨i.get ⟨0,0,(t : ℂ)⟩,tendsto_const_nhds.congr' ?_⟩
        filter_upwards [eventually_gt_atTop (0 : ℝ),
          eventually_ge_atTop ((2*Real.pi/c0)*(2 : ℝ)^(k+1))] with L hL hcorner
        exact (P.taylorCorrectionFreeAnchoredOrder_zero c0 t hc hL (limitGridSize_pos c0 L)
          k hcorner (limitGridSize_modes c0 L) i).symm
      | succ n => exact hlimit t ht₀ k hk hprior i hi n
  choose v₁ hv₁ using fun w : ℤˣ => hcomp (.firstSlope w) (fun _ => by simp)
  choose v₂ hv₂ using fun w : ℤˣ => hcomp (.secondSlope w) (fun _ => by simp)
  obtain ⟨v₄,hv₄⟩ := hcomp .quartic (fun _ => by simp)
  obtain ⟨_,hg',h4'⟩ := hclose t ht₅.le k hprior
  refine ⟨⟨0,fun w => (v₁ w,v₂ w),v₄⟩,hzero t ht₄.le k hprior,fun w => ?_,?_⟩
  · have hg : Tendsto (fun L => (G L).grad w) atTop (𝓝 (v₁ w,v₂ w)) :=
      (hv₁ w).prodMk_nhds (hv₂ w)
    simpa only [G,sub_add_cancel,zero_add] using (hg' w).add hg
  · simpa only [G,LocalValuesComponent.get,sub_add_cancel,zero_add] using h4'.add hv₄

/-- Centered untrimmed tests can be used for the fixed-order limit in
the construction. Their vanishing sampler error leaves the same limiting
jets for the anchored branch. -/
theorem pureLocalConstruction_of_positiveScale_fixedShellOrderLimits
    (P : GMT20Parameters) (c0 : ℝ) (hc : 0 < c0) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hlimit : ∀ t : ℝ, |t| < a₀ → ∀ k : ℕ, 0 < k →
      (∀ j ≤ k, LocalValuesConverge c0 (P.pureLocalPotential c0 t j) ∧
        ‖P.pureLocalScalarRatio c0 t j‖ ≤ 1/96) →
      ∀ i, (∀ w, i ≠ LocalValuesComponent.value w) → ∀ n, ∃ v, Tendsto
        (fun L => P.taylorCorrectionFreeShellOrder c0 t L (limitGridSize c0 L) k i (n+1))
        atTop (𝓝 v)) :
    P.PureLocalConstruction c0 := by
  obtain ⟨a,hapos,herror⟩ := P.taylorCorrectionFreeOrder_geometric_and_samplerError_of_smallRatios c0 hc
  refine P.pureLocalConstruction_of_positiveScale_fixedSlopeQuarticOrderLimits c0 hc
    (lt_min ha₀ hapos) ?_
  intro t ht k hk hprior i hi n
  obtain ⟨v,hv⟩ := hlimit t (ht.trans_le (min_le_left _ _)) k hk hprior i hi n
  obtain ⟨K,_,hK⟩ := herror t (ht.trans_le (min_le_right _ _)) k
    (fun j hj => (hprior j hj).2)
  let raw L := P.taylorCorrectionFreeShellOrder c0 t L (limitGridSize c0 L) k i (n+1)
  let anchored L := P.taylorCorrectionFreeAnchoredOrder c0 t L (limitGridSize c0 L) k i (n+1)
  have hsmall : Tendsto (fun L => raw L - anchored L) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (hK.mono fun L h => (h i (n+1)).2) ?_
    simpa only [div_eq_mul_inv,mul_zero] using
      (((tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).const_mul
        ((2 : ℝ)^k)).const_mul (K*(1/2 : ℝ)^(n+1)))
  refine ⟨v,?_⟩
  simpa only [sub_zero, sub_sub_cancel, anchored] using (show Tendsto raw atTop (𝓝 v) from hv).sub hsmall

end TiltedIsing.Impl.Reference.GMT20Parameters
