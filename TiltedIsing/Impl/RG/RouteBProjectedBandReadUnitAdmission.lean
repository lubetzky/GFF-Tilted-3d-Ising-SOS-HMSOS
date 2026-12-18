-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedBandReadCountedOn
public import TiltedIsing.Impl.RG.DensityShortLagStoppedUnitAdmission
public import TiltedIsing.Impl.RG.DensityShortLagPreselectionUnitDegree
public import TiltedIsing.Impl.RG.RouteBEndpointRate
import TiltedIsing.Impl.RG.RouteBProjectedPrefixAdmission
import TiltedIsing.Impl.RG.RouteBReferenceUnscaledTwoSourceMass
import TiltedIsing.Impl.RG.RouteBUniformItem5SelectedCost
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5InputReserveMonotonicity
import all TiltedIsing.Impl.RG.HeightCovarianceStoppedOn

/-! # The projected band read from finite unit admission -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun Filter
open TiltedIsing.Impl.Reference.Packet7R1
open scoped ENNReal Topology

private theorem scale_withoutLocalMass {D : KernelChart} (X : Item5PrescribedExpansion D)
    (t : ℂ) : (X.routeBScale t).withoutLocalMass = X.withoutLocalMass.routeBScale t := by
  have h : (fun j e v u => if v = u then t * X.source j e v u else 0) =
      (fun j e v u => t * (if v = u then X.source j e v u else 0)) := by
    funext j e v u
    by_cases hv : v = u <;> simp [hv]
  unfold Item5PrescribedExpansion.withoutLocalMass Item5PrescribedExpansion.routeBScale
  rw [h]

/-- The all-depth source-free admission supplies the ordinary part of
each counted prefix at the same finite-unit prices. The two-source
bound is transported back to the unscaled physical and projected runs. -/
theorem packet8RouteBProjectedBandReadOn_of_unitShellPrices
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hCorrected : Packet8AtomicCorrectedOn P) (hShell : Packet9SelectedNativeSourceShellByEdgeSetOn P)
    (C : JetFlowConstants) (hDensity : P.hRun.selection.CorrectedDensityEnvelope C)
    (hCaps : Packet8SelectedCausalFlowCapsAlong P.hRun.selection)
    {B M K cPlanar Cp : ℝ}
    (hM : 0 < M) (hPlanar : 0 < cPlanar) (hCp : 0 < Cp)
    (hDegree : 50 * Real.sqrt cPlanar ≤ C.ρ)
    (hGram : cPlanar ≤ C.cΓ)
    (hFlow : P188.Along P.hRun.selection (fun _ T =>
      T.IsMatched ∧ Packet8SelectedCausalFlowCaps T C B M K cPlanar Cp))
    (hDisc : P188.Along P.hRun.selection (fun _ T => Packet8SelectedRunningDisc T C))
    {r : ℝ} (hr : r ≤ Real.pi) (hBand : r ≤ P.hRun.selection.s.val / P.hRun.support.val) :
    let sp := P.hRun.support
    let u := packet8RouteBEndpointRate sp
    let q : P188.Pos := ⟨C.κ, C.κ_pos⟩
    let i : P188.Pos := ⟨C.c₁, C.c₁_pos⟩
    let g : P188.Pos := ⟨C.cΓ, C.cΓ_pos⟩
    let p := packet8RouteBItem5PricesAt sp u q i g
    let b := packet8ShortLagPreselectionUnitDegree sp u q i g
    (hUnitDegree : b ≤ C.ρ) →
    (Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let X := packet8NativeRunYPhysical T
      T.IsMatched ∧ ∀ j,
        (physicalKernelChart (movingNativeChart T.outer) false).item5ShellControl
          j (X.oldPair j) p.2.2.val p.1.val p.2.1.val 1 ∧
        SourceRGShellBounds T.native j p.2.2.val (p.1.val / 2) (p.2.1.val / 2)
          (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j)) →
    Packet8AtomicEventuallyOn P fun A _ =>
      ∀ ell : ℝ, 0 < ell → Packet8RouteBProjectedBandReadAt A.trajectory ell r := by
  intro sp u q i g p b hUnitDegree hShellPrices
  let H := packet8RouteBItem5CostAndFiniteUnitAt_withDegree_of_uniformUnitJet
    p.1.property p.2.1.property p.2.2.property one_pos one_pos zero_le_one one_pos
    (show 0 ≤ 16 * sp.val by positivity [sp.property])
  let k := H.choose
  let kVac := H.choose_spec.choose
  let bHalf := H.choose_spec.choose_spec.choose_spec.choose
  obtain ⟨δ, B₀, C₀, hδ, _, hbHalf, _, _, hkVac, _, _, _, _, _, hVac, hProduce⟩ :=
    H.choose_spec.choose_spec.choose_spec.choose_spec
  have hb : b = 2 * bHalf := rfl
  have hbPos : 0 < b := by rw [hb]; positivity
  have hκ₀ : p.2.2.val ≤ C.κ / 96 := min_le_left _ _
  have hRate : 12 * p.2.2.val ≤ C.κ / 8 := by linarith only [hκ₀]
  have hGramPrice : C.cΓ ≤ p.2.1.val := by
    change C.cΓ ≤ 2 * max C.cΓ _
    exact (le_max_left _ _).trans
      (le_mul_of_one_le_left (C.cΓ_pos.le.trans (le_max_left _ _)) (by norm_num))
  have hVacPlanar : 8 * Real.sqrt cPlanar ≤ bHalf / 2 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hGram.trans hGramPrice)) (by norm_num)).trans hVac
  have hShellPrices' : Packet8AtomicEventuallyOn P fun A _ =>
      let T := A.trajectory
      let X := packet8NativeRunYPhysical T
      T.IsMatched ∧ ∀ j,
        (physicalKernelChart (movingNativeChart T.outer) false).item5ShellControl
          j (X.oldPair j) p.2.2.val (2 * (p.1.val / 2)) (2 * (p.2.1.val / 2)) 1 ∧
        SourceRGShellBounds T.native j p.2.2.val (p.1.val / 2) (p.2.1.val / 2)
          (criticalComplexShells T.native (fun t => (T.normalization.z t : ℂ)) true j) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
    exact hShellPrices
  have hOrd := packet8_shortLagPhysicalAndLinearUnitAdmission_on_stoppedSelection
    P hDensity hCaps p.2.2.property.le hbPos.le hRate hUnitDegree hδ hShellPrices'
  obtain ⟨hDegreeAtScale, a, K₀, σ, hσ, ha, hGerm⟩ := hDensity
  obtain ⟨βg, hg⟩ := along_stopped P.hRun hGerm
  obtain ⟨βf, hf⟩ := along_stopped P.hRun hFlow
  have hGeometry : P188.Along P.hRun.selection (fun _ T =>
      (∑ wa : Fin 2 × Fin 2, ‖(physicalKernelChart (movingNativeChart T.outer) false).unitJet
        wa.1 wa.2‖) ≤ 16 * sp.val ∧ infraredScale T.native.shell 0 = P.hRun.selection.s.val / 2) := by
    apply Eventually.of_forall
    intro β hβ ξ j sites
    let T := P188.run P.hRun.selection β hβ ξ j sites
    exact ⟨packet8RouteB_unitJetSum_le_of_member P.hRun.selection.P j T.parameter,
      T.nativeScale_zero_eq⟩
  obtain ⟨βu, hu⟩ := along_stopped P.hRun hGeometry
  apply packet8RouteBProjectedBandReadOn_of_countedPredecessors P hCorrected hShell C
    hM hPlanar hCp hDegree hFlow hDisc hr hBand hkVac hVacPlanar
  filter_upwards [hOrd, eventually_ge_atTop βg, eventually_ge_atTop βf, eventually_ge_atTop βu]
    with β₀ hOrdAt hβg hβf hβu
  intro hbase β hβ hbβ x y hx T X j W hW
  obtain ⟨hUnit, hsEq⟩ := hu β₀ hβu β hβ hbβ x y hx
  obtain ⟨hT, hAt⟩ := hf β₀ hβf β hβ hbβ x y hx
  have hCorr := hg β₀ hβg β hβ hbβ x y hx
  obtain ⟨hCost, _, _, hMass⟩ := hProduce _ hUnit
  have hk : 0 < k := hCost.1
  have hkκ₀ : k ≤ p.2.2.val := hCost.2.1
  have hOrdj := (hOrdAt hbase β hβ hbβ x y hx j).1
  simp only [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at hOrdj
  have hOrdj' := Item5PrescribedExpansion.admissible_of_le_weights hk.le hkκ₀ hbPos.le le_rfl hOrdj
  have hSpatial : 12 * k * Real.sqrt (infraredScale T.native.shell 0) ≤ a.val := by
    rw [hsEq]
    exact (mul_le_mul_of_nonneg_right
      (by linarith only [hkκ₀, hRate] : 12 * k ≤ C.κ / 8) (Real.sqrt_nonneg _)).trans ha
  have hWeight : b * Real.sqrt (infraredScale T.native.shell 0) ≤ 1 := by
    rw [hsEq]
    exact (mul_le_mul_of_nonneg_right hUnitDegree (Real.sqrt_nonneg _)).trans hDegreeAtScale
  obtain ⟨t, ht, hScaled⟩ := packet8RouteBProjected_scaledPrefix_of_ordinaryAdmission
    _ j hCorr hσ hk.le hbPos (hAt.2.1 0) hSpatial hWeight hOrdj'
  have hInv : ‖(1 + (X.history j).2)⁻¹‖ ≤ 2 := by
    have hRatio : (X.history j).2 = (T.normalization.z j : ℂ) := T.nativeState_ratio_eq hT j
    rw [hRatio]
    have hTri := norm_sub_norm_le (1 : ℂ) (-(T.normalization.z j : ℂ))
    rw [norm_one, norm_neg, Complex.norm_real, Real.norm_eq_abs, sub_neg_eq_add] at hTri
    have hLower : (1 / 2 : ℝ) ≤ ‖1 + (T.normalization.z j : ℂ)‖ := by
      linarith only [hTri, hAt.2.2.1 j]
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hLower)]
    linarith only [hLower]
  have hBoth : (W.routeBScale t).Admissible k b 1 1 1 1 p.1.val p.2.1.val 1 δ 0 j ∧
      (W.history j).2 = (X.history j).2 := by
    rcases (show W = X ∨ W = X.withoutLocalMass by
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hW) with rfl | rfl
    · exact ⟨hScaled, rfl⟩
    · exact ⟨scale_withoutLocalMass X t ▸
        Item5PrescribedExpansion.withoutLocalMass_admissible_of_admissible hScaled, rfl⟩
  have hInvW : ‖(1 + ((W.routeBScale t).history j).2)⁻¹‖ ≤ 2 := by
    change ‖(1 + (W.history j).2)⁻¹‖ ≤ 2
    rw [hBoth.2]
    exact hInv
  have hScaledW := hBoth.1
  rw [hb] at hScaledW
  obtain ⟨L, hL, hEnv⟩ := hMass (W.routeBScale t) hδ.le le_rfl hScaledW hInvW
  exact ⟨_, ENNReal.mul_lt_top enorm_lt_top hL, W.twoSourcePrepared_env_of_routeBScale j ht hEnv⟩

end TiltedIsing.Impl.RG.Weak51
