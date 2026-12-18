-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorRestartMemory
import TiltedIsing.Impl.RG.JetKernelTreeLocalZeroTerms
import TiltedIsing.Impl.RG.JetKernelLocalSupport
import Mathlib.Tactic

/-! # The positive-shell physical comparison is a canonical prefix -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG

private theorem canonicalIntegration_zero [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (g : ℕ → JetKernelOneStepPairingData p) (k : ℕ) :
    (jetKernelCanonicalIntegration g).integration k (JetKernel.zero p) = JetKernel.zero p := by
  have hBranch (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (n : ℕ) (a : Fin n → JetLeg)
      (x : Fin n → ℤ × ℤ) :
      (JetKernel.oneStepColorContraction (g k) (r + 2) d (fun _ => JetKernel.zero p)).value n a x = 0 :=
    JetKernel.oneStepColorContraction_value_zero_of_input_zero (g k) d _
      (0 : Fin (r + 2)) (fun _ _ _ => rfl) n a x
  apply JetKernel.ext_value
  funext n a x
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, JetKernel.add,
    JetKernel.tsum, JetKernel.smul, hBranch, jetKernelTreeCanonicalSelf_zero]
  simp only [JetKernel.zero, mul_zero, tsum_zero, add_zero]

private theorem zero_trim [JetSamplingKernel] (D : InfraredShellData) (p : Fin 2 → ℝ × ℝ) (k : ℕ) :
    (JetKernel.zero p).trim D k = JetKernel.zero p :=
  (JetKernel.zero p).trim_eq_zero_of_onsite_quadratic_zeroJets
    (fun _ _ _ _ => rfl) (fun _ _ _ h => absurd rfl h) D k

private theorem canonicalReferenceRaw_zero_of_top_zero
    (D : AdaptedInfraredCutoffData) (t z : ℕ → ℝ) (ht : t 0 = 0) :
    criticalCanonicalReferenceUnrescaled D t z 0 = JetKernel.zero D.shell.p := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let g := criticalCanonicalReferencePairing D z
  let G := jetKernelCanonicalIntegration g
  let H := criticalCanonicalReadoutHistory t z 0
  let Z := JetKernel.zero D.shell.p
  have hx : G.flowInput D.shell H Z 0 = Z := by
    change (JetKernel.localize _ (infraredScale D.shell 0) (H.localCoefficients 0)).add
      ((JetKernel.zero D.shell.p).trim D.shell 0) = Z
    rw [zero_trim]
    have hl : H.localCoefficients 0 = ⟨0, 0, 0⟩ := by
      simp [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, ht]
    rw [hl]
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite, Z, JetKernel.zero]
  change G.integration 0 (G.flowInput D.shell H Z 0) = Z
  rw [hx]
  exact canonicalIntegration_zero g 0

/-- Erasing just the matching-shell quartic in the physical prefix
gives exactly the positive-shell restart with zero seed. Every positive
prescribed ratio and quartic stays at its original index, so results for
canonical prefixes apply to the zero-seed comparison (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedFixedRatioTaylorZeroSeedV2_eq_canonical_eraseTop
    (D : AdaptedInfraredCutoffData) (u z : ℕ → ℝ) (j : ℕ) :
    let Δ := |D.A.toLinearEquiv.toLinearMap.det|
    let u₀ := Function.update u 0 0
    printedFixedRatioTaylorZeroSeedV2 D u z j =
      criticalCanonicalReferenceUnrescaled D (fun k => Δ * u₀ k) z (1 + j) := by
  intro Δ u₀
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let t (k : ℕ) := Δ * u k
  let t₀ (k : ℕ) := Δ * u₀ k
  let Z := JetKernel.zero D.shell.p
  have ht₀ : t₀ 0 = 0 := by simp [t₀, u₀]
  have hK : ((criticalCanonicalReferenceUnrescaled D t₀ z 0).normalize (1 + (z 1 : ℂ))).trim
      D.shell 1 = Z := by
    rw [canonicalReferenceRaw_zero_of_top_zero D t₀ z ht₀]
    have hn : Z.normalize (1 + (z 1 : ℂ)) = Z := by
      apply JetKernel.ext_value
      funext n a x
      simp [Z, JetKernel.normalize, JetKernel.zero]
    rw [show JetKernel.zero D.shell.p = Z from rfl, hn]
    exact zero_trim D.shell _ _
  let G := jetKernelCanonicalIntegration (fun i => criticalCanonicalReferencePairing D z (1 + i))
  let E := jetPropagatorMarkShiftShell D.shell 1
  let H (l : ℕ → ℝ) := jetPropagatorMarkShiftHistory (criticalCanonicalReadoutHistory l z (1 + j)) 1
  have hH : H t₀ = H t := by
    have hl : (H t₀).localCoefficients = (H t).localCoefficients := by
      funext k
      have hh : t₀ (1 + k) = t (1 + k) := by
        simp [t₀, t, u₀, Function.update_of_ne (show 1 + k ≠ 0 by omega)]
      simp [H, jetPropagatorMarkShiftHistory, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, hh]
    have hn : (H t₀).normalization = (H t).normalization := rfl
    exact congrArg₂ JetKernelPrescribedHistory.mk hl hn
  have hrestart := printedFixedRatioTaylorRestartV2_raw D u₀ z j
  change _ = G.integration j ((JetKernel.localize _ (infraredScale E j) ((H t₀).localCoefficients j)).add
      (jetFlowFromWithSampling G E (H t₀)
        (((criticalCanonicalReferenceUnrescaled D t₀ z 0).normalize (1 + (z 1 : ℂ))).trim D.shell 1) j))
    at hrestart
  rw [hK, hH] at hrestart
  exact hrestart.symm

end TiltedIsing.Impl.Reference.GMT17Printed
