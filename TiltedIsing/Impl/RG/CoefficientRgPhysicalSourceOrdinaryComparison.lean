-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinarySampling
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryFinite
public import TiltedIsing.Impl.RG.CoefficientRgSourceAction
public import TiltedIsing.Impl.RG.CoefficientRgSampledRecursion
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import Mathlib.Tactic

/-! # Ordinary integration on the same low forms at every matched scale -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff ENNReal

/-- The same smooth shell acts on either representative of the incoming
low forms. The enlarged circle covers its support including the boundary.
The outgoing forms use the next circle and the same field normalization
(§5.4.1 [`sec:infrared-scales`]). -/
theorem sourceRGGaussianStep_normalize_lowEquivalent_of_shellBounds
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ x : ℝ} (hρ : 0 < ρ)
    (S : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (ζ : ℂ) {K L : JetKernel D.shell.p}
    (hKL : K.LowEquivalent (jetEnlargedSamplingRadius D j) L)
    (hx : 0 ≤ x) (hsmall : c₁ / cΓ * x ≤ 1)
    (hK : K.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x)
    (hL : L.normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x) :
    ((sourceRGGaussianStep D shells j K).normalize ζ).LowEquivalent
      (jetEnlargedSamplingRadius D (j + 1)) ((sourceRGGaussianStep D shells j L).normalize ζ) := by
  obtain ⟨⟨hsupp, ⟨G⟩⟩, hsm⟩ := S
  let g := fun k => sourceRGShellPairing D (shells k)
  have hs : 0 < infraredScale D.shell j :=
    div_pos D.shell.dStar.property (by positivity)
  have hchart := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).2
  have hπ : jetEnlargedSamplingRadius D j < Real.pi := by linarith [Real.pi_pos]
  have hstep : jetEnlargedSamplingRadius D (j + 1) ≤ jetEnlargedSamplingRadius D j := by
    unfold jetEnlargedSamplingRadius
    rw [infraredScale_succ]
    gcongr
    linarith
  have hF (w : Fin 2) : ContDiff ℝ ∞ (shells j w) := contDiff_infty.mpr (hsm w)
  have hsupport (w : Fin 2) (q : ℂ) (hq : shells j w (q.re, q.im) ≠ 0) :
      ‖q‖ ≤ jetEnlargedSamplingRadius D j :=
    (jetShell_adaptedAnnulus_le_lowRadius D le_rfl q (hsupp w hq)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact (jetWickCanonicalIntegration_lowEquivalent j g hπ hstep (shells j) hF hsupport
    rfl hρ G hreserve K L hKL x hx hsmall hK hL).normalize ζ

/-- On the enlarged circle the sampled trim and the raw Taylor
remainder agree whenever their finite integrated inputs do. This is the
equality needed before the next shell is integrated. -/
theorem sourceRGRemainder_lowEquivalent_sampledTrim
    (D : AdaptedInfraredCutoffData) (j : ℕ) {U V : JetKernel D.shell.p}
    {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hU : U.FiniteAt κ ρ (infraredScale D.shell j))
    (hV : V.FiniteAt κ ρ (infraredScale D.shell j))
    (he : U.LowEquivalent (jetEnlargedSamplingRadius D j) V) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    (sourceRGRemainder (infraredScale D.shell j) U).LowEquivalent
      (jetEnlargedSamplingRadius D j) (V.trim D.shell j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let R := jetEnlargedSamplingRadius D j
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  let W : RenormalizedQuasiparticleInteraction :=
    { lattice := ⟨fun _ _ _ => 0, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => by simp,
        fun _ _ _ => by simp⟩
      balanced := fun _ _ _ _ => rfl
      fermiPoint := D.shell.p
      radius := R
      radius_pos := (jetEnlargedSamplingRadius_valid_of_adaptedCutoff D j).1
      separated := by
        intro a b hab
        fin_cases a <;> fin_cases b
        · exact (hab rfl).elim
        · exact jetEnlargedSamplingRadius_separated D j
        · rw [momentumTorusDistance_comm]
          exact jetEnlargedSamplingRadius_separated D j
        · exact (hab rfl).elim }
  have h := criticalF54_sampled_trim_represents_raw_remainder D j W hκ hρ hs le_rfl he hU hV
  dsimp only
  intro n φ hφ
  exact (h n φ hφ).symm

/-- Inputs to the comparison along the physical matched history. The
finiteness fields concern the integrated kernels before subtraction.
The normal summation field concerns the actual inputs to the next Wick
step, both at the same chart scale (Theorem 5.17 [`thm:conditional-renormalized-trees`]). -/
structure CoefficientRgOrdinaryComparisonInputsAt
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow : ℝ}
    (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow)
    (κ ρ c₁ cΓ : ℝ) (J : ℕ) : Prop where
  finite : ∀ j ≤ J,
    let s := infraredScale D.shell j
    (sourceRGIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction j).FiniteAt κ ρ s ∧
    (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction j).FiniteAt κ ρ s
  shells : ∀ j < J, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j)
  normalSummation : ∀ j < J,
    let s := infraredScale D.shell j
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    ∃ x : ℝ, 0 ≤ x ∧ c₁ / cΓ * x ≤ 1 ∧
      (sourceRGLiteralSourceFreeInput D O.normalizedShells O.prescribedHistory
        O.initialInteraction j).normAt κ ρ s ≤ ENNReal.ofReal x ∧
      ((sourceRGIntegration D O.normalizedShells).flowInput D.shell O.prescribedHistory
        O.initialInteraction j).normAt κ ρ s ≤ ENNReal.ofReal x

/-- Compare the actual matched ordinary recursion with its sampled
representatives up to a finite scale, keeping the action comparison
on the complete enlarged circle at each step. -/
theorem matchedBulkFlow_ordinaryComparison_of_inputs
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ c₁ cΓ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    (hκ : 0 < κ) (hρ : 0 < ρ)
    (hreserve : (2 * ‖(1 : ℂ)‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    {J : ℕ} (h : CoefficientRgOrdinaryComparisonInputsAt O κ ρ c₁ cΓ J) :
    ∀ j ≤ J,
      (sourceRGIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j).LowEquivalent (jetEnlargedSamplingRadius D j)
      (coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
        O.initialInteraction j) := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D O.normalizedShells
  intro j
  induction j with
  | zero =>
    intro _ n φ _
    rfl
  | succ j ih =>
    intro hj
    have hj' : j < J := Nat.lt_of_succ_le hj
    let s := infraredScale D.shell j
    let U := sourceRGIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction j
    let V := coefficientRgSampledIntegratedKernel D O.normalizedShells O.prescribedHistory
      O.initialInteraction j
    let L := JetKernel.localize D.shell.p s (O.prescribedHistory.localCoefficients j)
    have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    obtain ⟨hU, hV⟩ := h.finite j hj'.le
    obtain ⟨x, hx, hsmall, hraw, hsampled⟩ := h.normalSummation j hj'
    have htrim : V.trim D.shell j =
        G.irrelevantFlow D.shell O.prescribedHistory O.initialInteraction j := by
      cases j with
      | zero => rfl
      | succ k => exact (G.irrelevantFlow_succ D.shell O.prescribedHistory
          O.initialInteraction k).symm
    have hsampled' : (L.add (V.trim D.shell j)).normAt κ ρ s ≤ ENNReal.ofReal x := by
      rw [htrim]
      exact hsampled
    have hLF : L.FiniteAt κ ρ s := JetKernel.localize_finiteAt D.shell.p κ ρ s _
    have htrimF : (V.trim D.shell j).FiniteAt κ ρ s := by
      have hsum : (L.add (V.trim D.shell j)).FiniteAt κ ρ s :=
        hsampled'.trans_lt ENNReal.ofReal_lt_top
      have hsub := hsum.add (hLF.smul (-1)) hs.le
      convert hsub using 1
      apply JetKernel.ext_value
      funext n a y
      change _ = (L.value n a y + (V.trim D.shell j).value n a y) + -1 * L.value n a y
      ring
    have he := sourceRGRemainder_lowEquivalent_sampledTrim D j hκ hρ hU hV (ih hj'.le)
    have hin := JetKernel.LowEquivalent.add_of_finiteAt (fun _ _ _ => rfl) he hLF hLF
      (sourceRGRemainder_finiteAt_of_finiteAt hs hU) htrimF hκ.le hρ hs
    have hin' :
        (sourceRGLiteralSourceFreeInput D O.normalizedShells O.prescribedHistory
          O.initialInteraction j).LowEquivalent (jetEnlargedSamplingRadius D j)
        (G.flowInput D.shell O.prescribedHistory O.initialInteraction j) := by
      change (L.add (sourceRGRemainder s U)).LowEquivalent _
        (L.add (G.irrelevantFlow D.shell O.prescribedHistory O.initialInteraction j))
      rw [← htrim]
      exact hin
    rw [sourceRGLiteralIntegratedKernel_succ]
    exact sourceRGGaussianStep_normalize_lowEquivalent_of_shellBounds D O.normalizedShells
      j hρ (h.shells j hj') hreserve _ hin' hx hsmall hraw hsampled

/-- Recover the integrated finiteness field from the initial endpoint
and the one-step convergence budgets along the same matched history. -/
theorem coefficientRgOrdinaryComparisonInputs_of_normalSummation
    {D : AdaptedInfraredCutoffData} {κFlow ρFlow κ ρ c₁ cΓ : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow}
    {J : ℕ} (hρ : 0 < ρ)
    (hinit : O.initialInteraction.FiniteAt κ ρ (infraredScale D.shell 0))
    (hShell : ∀ j < J, SourceRGShellBounds D j κ c₁ cΓ (O.normalizedShells j))
    (hζ : ∀ j < J, ‖O.prescribedHistory.normalization j - 1‖ ≤ 1 / 96)
    (hreserve : ∀ j < J,
      (2 * ‖O.prescribedHistory.normalization j‖) ^ (-(1 / 2 : ℝ)) +
        4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hSum : ∀ j < J,
      let s := infraredScale D.shell j
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      ∃ x : ℝ, 0 ≤ x ∧ c₁ / cΓ * x ≤ 1 ∧
        (sourceRGLiteralSourceFreeInput D O.normalizedShells O.prescribedHistory
          O.initialInteraction j).normAt κ ρ s ≤ ENNReal.ofReal x ∧
        ((sourceRGIntegration D O.normalizedShells).flowInput D.shell O.prescribedHistory
          O.initialInteraction j).normAt κ ρ s ≤ ENNReal.ofReal x) :
    CoefficientRgOrdinaryComparisonInputsAt O κ ρ c₁ cΓ J := by
  refine ⟨?_, hShell, hSum⟩
  intro j hj
  cases j with
  | zero => exact ⟨hinit, hinit⟩
  | succ k =>
    have hk : k < J := Nat.lt_of_succ_le hj
    obtain ⟨G⟩ := (hShell k hk).1.2
    obtain ⟨x, hx, hsmall, hraw, hsampled⟩ := hSum k hk
    have hFin (K : JetKernel D.shell.p)
        (hK : K.normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal x) :=
      sourceRGGaussianStep_normalize_finiteAt_of_shellControl D O.normalizedShells k
        hρ G _ (hζ k hk) (hreserve k hk) K hx hsmall hK
    exact ⟨hFin _ hraw, hFin _ hsampled⟩

/-! ## Statement

The matched output fixes the dispersion, initial kernel, normalized
shells and field ratios in both recursive definitions. The induction
uses the exact trim comparison after each shell. Finiteness is
available from the initial endpoint and the norm budgets of the two
incoming interactions. These are proof inputs for the ordinary branch
of the physical marked recursion, not premises of a source result.
-/

end TiltedIsing.Impl.RG
