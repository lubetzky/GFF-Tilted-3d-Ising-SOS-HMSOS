-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledExteriorHistory
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryComparison
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryStepBudget
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Propagation of the sampled initial low-form comparison -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

private theorem sampledSourceFreeInput_eq_local_add_trim
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (U : JetKernel D.shell.p) (j : ℕ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    sourceRGSampledSourceFreeInput D g A U j =
      (JetKernel.localize D.shell.p (infraredScale D.shell j) (A.localCoefficients j)).add
        ((coefficientRgSampledIntegratedKernel D g A U j).trim D.shell j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  cases j with
  | zero => rfl
  | succ k =>
    exact congrArg (fun R => (JetKernel.localize D.shell.p (infraredScale D.shell (k + 1))
      (A.localCoefficients (k + 1))).add R)
      ((sourceRGIntegration D g).irrelevantFlow_succ D.shell A U k)

private theorem finiteAt_of_local_add
    {p : Fin 2 → ℝ × ℝ} {κ ρ s : ℝ} (hs : 0 ≤ s) (K : JetKernel p)
    (a : JetLocalCoefficients)
    (h : ((JetKernel.localize p s a).add K).FiniteAt κ ρ s) : K.FiniteAt κ ρ s := by
  have hsub := h.add ((JetKernel.localize_finiteAt p κ ρ s a).smul (-1)) hs
  convert hsub using 1
  apply JetKernel.ext_value
  funext n b x
  change _ = (JetKernel.localize p s a).value n b x + K.value n b x +
    -1 * (JetKernel.localize p s a).value n b x
  ring

/-- Two sampled representatives of the same initial low form give the same
low forms throughout a prescribed history, under the normal-summation
bounds for their actual sampled inputs. The comparison uses only a single
seed identity and the bulk Wick congruence at each step (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgSampledIntegratedKernel_lowEquivalent_of_initial
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (U V : JetKernel D.shell.p)
    {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hInitial : U.LowEquivalent (jetEnlargedSamplingRadius D 0) V)
    (hFinite : ∀ j, let s := infraredScale D.shell j
      (coefficientRgSampledIntegratedKernel D g A U j).FiniteAt κ ρ s ∧
      (coefficientRgSampledIntegratedKernel D g A V j).FiniteAt κ ρ s)
    (hShell : ∀ j, SourceRGShellBounds D j κ c₁ cΓ (g j))
    (hInput : ∀ j, let s := infraredScale D.shell j
      ∃ x : ℝ, 0 ≤ x ∧ c₁ / cΓ * x ≤ 1 ∧
        (sourceRGSampledSourceFreeInput D g A U j).normAt κ ρ s ≤ ENNReal.ofReal x ∧
        (sourceRGSampledSourceFreeInput D g A V j).normAt κ ρ s ≤ ENNReal.ofReal x) :
    ∀ j, (coefficientRgSampledIntegratedKernel D g A U j).LowEquivalent
      (jetEnlargedSamplingRadius D j) (coefficientRgSampledIntegratedKernel D g A V j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  intro j
  induction j with
  | zero => exact hInitial
  | succ j ih =>
    obtain ⟨x, hx, hsmall, hnU, hnV⟩ := hInput j
    obtain ⟨hU, hV⟩ := hFinite j
    let s := infraredScale D.shell j
    let Uj := coefficientRgSampledIntegratedKernel D g A U j
    let Vj := coefficientRgSampledIntegratedKernel D g A V j
    let L := JetKernel.localize D.shell.p s (A.localCoefficients j)
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    have hIU := sampledSourceFreeInput_eq_local_add_trim D g A U j
    have hIV := sampledSourceFreeInput_eq_local_add_trim D g A V j
    have htrimU : (Uj.trim D.shell j).FiniteAt κ ρ s :=
      finiteAt_of_local_add hs.le _ _ (hIU ▸ hnU.trans_lt ENNReal.ofReal_lt_top)
    have htrimV : (Vj.trim D.shell j).FiniteAt κ ρ s :=
      finiteAt_of_local_add hs.le _ _ (hIV ▸ hnV.trans_lt ENNReal.ofReal_lt_top)
    have hTrim :=
      (sourceRGRemainder_lowEquivalent_sampledTrim D j hκ hρ hU hU
        (JetKernel.LowEquivalent.refl _ _)).symm.trans
        (sourceRGRemainder_lowEquivalent_sampledTrim D j hκ hρ hU hV ih)
    have hLF : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt _ _ _ _ _
    have hCong := (JetKernel.LowEquivalent.refl (jetEnlargedSamplingRadius D j) L).add_of_finiteAt
      hTrim hLF hLF htrimU htrimV hκ.le hρ hs
    have hInputCompare : (sourceRGSampledSourceFreeInput D g A U j).LowEquivalent
        (jetEnlargedSamplingRadius D j) (sourceRGSampledSourceFreeInput D g A V j) := by
      rw [hIU, hIV]
      exact hCong
    rw [coefficientRgSampledIntegratedKernel_succ, coefficientRgSampledIntegratedKernel_succ]
    exact sourceRGGaussianStep_normalize_lowEquivalent_of_shellBounds D g j hρ (hShell j)
      hreserve (A.normalization j) hInputCompare hx hsmall hnU hnV

/-- The normal-summation budget for one sampled input supplies finiteness
of the untrimmed output. In the comparison at a prescribed small history,
only scale-zero finiteness needs to be obtained directly from the seed. -/
theorem coefficientRgSampledIntegratedKernel_finiteAt_succ_of_inputBound
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells)
    (A : JetKernelPrescribedHistory) (U : JetKernel D.shell.p) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hρ : 0 < ρ)
    (hShell : SourceRGShellBounds D j κ c₁ cΓ (g j))
    (hζ : ‖A.normalization j - 1‖ ≤ 1 / 96)
    (hreserve : (2 * ‖A.normalization j‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hInput : (sourceRGSampledSourceFreeInput D g A U j).normAt κ ρ
      (infraredScale D.shell j) ≤ ENNReal.ofReal x) :
    (coefficientRgSampledIntegratedKernel D g A U (j + 1)).FiniteAt κ ρ
      (infraredScale D.shell (j + 1)) := by
  obtain ⟨⟨_, ⟨control⟩⟩, _⟩ := hShell
  rw [coefficientRgSampledIntegratedKernel_succ]
  exact (sourceRGGaussianStep_normalize_normAt_le_of_shellControl D g j hρ control
    (A.normalization j) hζ hreserve _ hx hsmall hInput).trans_lt ENNReal.ofReal_lt_top

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

private noncomputable def sampledExteriorComparisonChart (D : AdaptedInfraredCutoffData) (j : ℕ) :
    RenormalizedQuasiparticleInteraction where
  lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
    fun _ _ _ => by simp⟩
  balanced := fun _ _ _ _ => rfl
  fermiPoint := D.shell.p
  radius := jetEnlargedSamplingRadius D j
  radius_pos := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
  separated := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact (hab rfl).elim
    · exact jetEnlargedSamplingRadius_separated D j
    · rw [momentumTorusDistance_comm]
      exact jetEnlargedSamplingRadius_separated D j
    · exact (hab rfl).elim

/-- A single initial bulk symbol identity gives the history comparison
when the two representatives at that history have the sampled shell and
input bounds. Successor comparisons use the bulk recursion at the given
history (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosI103SampledExteriorHistoryComparisonAt_of_initialSymbols
    (D : AdaptedInfraredCutoffData) (U V : JetKernel D.shell.p)
    (H : SourceCriticalHistory) {κ ρ c₁ cΓ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hInitial : U.SymbolEquivalent (jetEnlargedSamplingRadius D 0) V) :
    let Dh := criticalHalfCutoff D
    let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
    let A := criticalOuterHistory (sourceCriticalPrescribedHistory H (fun j => 1 + (R.z (j + 1) : ℂ)))
    let g := criticalCausalShells Dh
      (criticalMatchingShell Dh (adaptedInfraredCutoff D 0) false) R.z R.Z false
    (∀ j, let s := infraredScale D.shell j
      (coefficientRgSampledIntegratedKernel D g A U j).FiniteAt κ ρ s ∧
      (coefficientRgSampledIntegratedKernel D g A V j).FiniteAt κ ρ s) →
    (∀ j, SourceRGShellBounds D j κ c₁ cΓ (g j)) →
    (∀ j, let s := infraredScale D.shell j
      ∃ x : ℝ, 0 ≤ x ∧ c₁ / cΓ * x ≤ 1 ∧
        (sourceRGSampledSourceFreeInput D g A U j).normAt κ ρ s ≤ ENNReal.ofReal x ∧
        (sourceRGSampledSourceFreeInput D g A V j).normAt κ ρ s ≤ ENNReal.ofReal x) →
    HmsosI103SampledExteriorHistoryComparisonAt D U V H := by
  intro Dh R A g hFinite hShell hInput
  have hs (j : ℕ) : 0 < infraredScale D.shell j :=
    div_pos D.shell.dStar.property (by positivity)
  have hr (j : ℕ) := jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j
  have hlow := hInitial.lowEquivalent_of_finiteAt (hr 0).1
    (by linarith [(hr 0).2, Real.pi_pos]) (hFinite 0).1 (hFinite 0).2 hκ.le hρ (hs 0)
  have hAgree := coefficientRgSampledIntegratedKernel_lowEquivalent_of_initial D g A U V
    hκ hρ hreserve hlow hFinite hShell hInput
  apply hmsosI103SampledExteriorHistoryComparisonAt_of_symbols D U V H (hr 0).1 hInitial
  intro j
  let k := j + 1
  let W := sampledExteriorComparisonChart D k
  have hsmall : W.radius < Real.pi / 2 := by
    change jetEnlargedSamplingRadius D k < Real.pi / 2
    linarith [(hr k).2]
  exact ⟨W.radius, W.radius_pos,
    (hAgree k).symbolEquivalent_of_finiteAt W hsmall (hFinite k).1 (hFinite k).2 hκ.le hρ (hs k)⟩

end TiltedIsing.Impl.Transfer
