-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeSourceFormulaBase
public import TiltedIsing.Impl.RG.CoefficientRgMatchedCompensation
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletReflectedFast
import TiltedIsing.Impl.RG.DressedDispersionFixedSpatialSource
import TiltedIsing.Impl.RG.InfraredCutoffReality
import TiltedIsing.Impl.RG.InfraredExternalCutoffProfile
import TiltedIsing.Impl.RG.MovingFirstIntegrationCovarianceReality
import TiltedIsing.Impl.RG.MovingFirstIntegrationCumulantReality
import TiltedIsing.Impl.RG.CriticalFlowPhysicalLocalKernelReality
import Mathlib.Tactic

/-! # Physical reality of the actual matched initial interaction -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Dimers MeasureTheory
open scoped ComplexConjugate

private theorem periodicExternalInverse_real (w : LiquidHoneycombWeights)
    (d : ℝ) (x : HexCoord) :
    conj (normalizedFourierInverse (firstStepFamilyPeriodicExternal w firstParametersProfile.toFun d) x) =
      normalizedFourierInverse (firstStepFamilyPeriodicExternal w firstParametersProfile.toFun d) x := by
  classical
  let f := firstIntegrationExternalCutoffSymbol w firstParametersProfile.toFun d
  have hboundary (t : ℝ) : ∀ᵐ k ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), k.1 ≠ t ∧ k.2 ≠ t := by
    have hsingle : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ t := by simp [ae_iff]
    have hfst : ∀ᵐ k ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), k.1 ≠ t := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton t).preimage measurable_fst).compl).mpr
      filter_upwards [hsingle] with u hu
      exact Filter.Eventually.of_forall fun _ => hu
    have hsnd : ∀ᵐ k ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), k.2 ≠ t := by
      apply (Measure.ae_prod_iff_ae_ae ((measurableSet_singleton t).preimage measurable_snd).compl).mpr
      exact Filter.Eventually.of_forall fun _ => hsingle
    exact hfst.and hsnd
  have he : normalizedFourierInverse (firstStepFamilyPeriodicExternal w firstParametersProfile.toFun d) x =
      normalizedFourierInverse f x := by
    unfold normalizedFourierInverse
    congr 1
    apply integral_congr_ae
    filter_upwards [hboundary (-Real.pi), hboundary Real.pi] with k hlo hhi
    by_cases hk : k ∈ momentumSquare
    · have h₁ : -Real.pi ≤ k.1 ∧ k.1 ≤ Real.pi := hk.1
      have h₂ : -Real.pi ≤ k.2 ∧ k.2 ≤ Real.pi := hk.2
      have hc : physicalTorusChartDifference k 0 = k := by
        simpa only [zero_add] using physicalTorusChartDifference_add_interior_source 0 k
          (lt_of_le_of_ne h₁.1 hlo.1.symm) (lt_of_le_of_ne h₁.2 hhi.1)
          (lt_of_le_of_ne h₂.1 hlo.2.symm) (lt_of_le_of_ne h₂.2 hhi.2)
      simp [hk, f, firstStepFamilyPeriodicExternal, hc]
    · simp [hk]
  rw [he]
  apply firstIntegrationNormalizedInverse_real
  intro k
  apply firstIntegrationExternalCutoffSymbol_conj
  intro q
  simp [firstParametersProfile, infraredExternalCutoffProfile_even]

/-- The initial interaction of a matched flow is physically real when
read from its own moving first integration with the fixed external profile.
Exchange of the Fermi points conjugates the Fermi phase, and the
compensating jet has the paired masses and slopes of the same physical
chart (§5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem lastMode_compensatedSeed_physicalReal_of_kernels
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    (p : Fin 2 → ℝ × ℝ) (hpaired : p 1 = -p 0)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (hfast : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (hext : ∀ k, D.externalMultiplier member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (a c r : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' →
      2 * r.val < momentumTorusDistance (p ω) (p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites member) a c ≠ ⊤) :
    let W := movingFirstStepPhysicalInteraction Q L T D member sites a c r p hp hK
    (coefficientRgCompensatedInitialInteraction W.toJetKernel F.s₀.val z.val).PhysicalReal := by
  intro W
  let K := movingFirstStepSignedKernel Q D L T 1 sites member
  have hKreal (S : Finset FieldOccurrence) : conj (K S) = K S := by
    apply movingFirstStepSignedKernel_real_of_kernels
    · intro x
      rw [hfast]
      exact lastMode_movingFastSpatialMatrixElement_conj F z x
    · intro x
      rw [D.external_fourier, funext hext]
      exact periodicExternalInverse_real D.weights (2 * C.scale) x
  have hcoeff {n : ℕ} (u : Fin n → FieldOccurrence) :
      conj (initialEndpoint_orderedSupport K u) = initialEndpoint_orderedSupport K u := by
    by_cases hu : Function.Injective u
    · obtain ⟨σ, hσ⟩ := initialEndpoint_orderingSign_isSign u hu
      rw [initialEndpoint_orderedSupport, map_mul, hσ, map_intCast, hKreal]
    · rw [initialEndpoint_orderedSupport_repeated K u hu, map_zero]
  have hmoment (i : Fin 4) :
      infraredSignedMomentum (criticalQuarticExchange i)
        (p (infraredLabelFlavor (criticalQuarticExchange i))) =
      -infraredSignedMomentum i (p (infraredLabelFlavor i)) := by
    fin_cases i
    · change p 1 = -p 0
      exact hpaired
    · change -p 1 = -(-p 0)
      rw [hpaired]
    · change p 0 = -p 1
      rw [hpaired, neg_neg]
    · change -p 0 = -(-p 1)
      rw [hpaired, neg_neg]
  have hphase {n : ℕ} (α : Fin n → Fin 4) (x : Fin n → HexCoord) :
      infraredFermiPhase p (criticalQuarticExchange ∘ α) x = conj (infraredFermiPhase p α x) := by
    have hsum :
        (∑ i, sourceMomentumDot
          (infraredSignedMomentum ((criticalQuarticExchange ∘ α) i)
            (p (infraredLabelFlavor ((criticalQuarticExchange ∘ α) i))))
          (rgIntegerDisplacement (x i))) =
        -(∑ i, sourceMomentumDot (infraredSignedMomentum (α i) (p (infraredLabelFlavor (α i))))
          (rgIntegerDisplacement (x i))) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp [Function.comp_apply, hmoment, sourceMomentumDot, neg_add_rev, add_comm]
    unfold infraredFermiPhase
    simp only [← Complex.ofReal_sum]
    rw [hsum, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  have hcolor (i : Fin 4) :
      initialEndpoint_originalColor (criticalQuarticExchange i) = initialEndpoint_originalColor i := by
    fin_cases i <;> rfl
  have hV : W.toJetKernel.PhysicalReal := by
    intro n α x
    simp only [RenormalizedQuasiparticleInteraction.toJetKernel, Function.comp_apply]
    have hj (i : Fin n) : (criticalJetLegExchange (α i)).2 = (α i).2 := rfl
    simp only [hj]
    split_ifs
    · change initialEndpoint_orderedSupport K
          (initialEndpoint_originalTuple (criticalQuarticExchange ∘ fun i => (α i).1)
            (fun i => -x i)) * infraredFermiPhase p (criticalQuarticExchange ∘ fun i => (α i).1) x =
        conj (initialEndpoint_orderedSupport K
          (initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)) *
          infraredFermiPhase p (fun i => (α i).1) x)
      rw [map_mul, hcoeff, hphase]
      have htuple :
          initialEndpoint_originalTuple (criticalQuarticExchange ∘ fun i => (α i).1)
              (fun i => -x i) =
            initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i) := by
        funext i
        simp [initialEndpoint_originalTuple, hcolor]
      rw [htuple]
    · simp
  have hcomp : CriticalLocalCoefficientsReal (coefficientRgCompensatingJet z.val) := by
    refine ⟨?_, ?_, by simp [coefficientRgCompensatingJet]⟩
    · intro ω
      fin_cases ω <;> simp [criticalFermiExchange, coefficientRgCompensatingJet]
    · intro ω i
      fin_cases ω <;> simp [criticalFermiExchange, coefficientRgCompensatingJet]
  have hJ := JetKernel.localize_physicalReal W.fermiPoint F.s₀.val (coefficientRgCompensatingJet z.val) hcomp
  intro n α x
  simp only [coefficientRgCompensatedInitialInteraction, JetKernel.add, map_add, hV n α x, hJ n α x]

/-- The initial interaction of a matched flow is physically real when
read from its own moving first integration with the fixed external profile.
Exchange of the Fermi points conjugates the Fermi phase, and the
compensating jet has the paired masses and slopes of the same physical
chart (§5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]; the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem LastModeMatchedDispersion.initialInteraction_physicalReal_of_compensatedTie
    [LinearOrder FieldOccurrence] {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ}
    {β δ : ℝ} {hβ : β ∈ A.betaRange} {ξ : Ξ} {hξ : ξ ∈ A.parameterRange}
    {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ)
    (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching)
    {ι : Type*} {C : FirstStepFamilyConstants}
    (D : FirstStepFamilyData ι C) (member : ι) (sites : ℕ ≃ HexCoord)
    (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar)
    (hfast : ∀ x, D.covariance.kernel member x = dressedSourceFastSpatialMatrixElement F z x)
    (hext : ∀ k, D.externalMultiplier member k =
      firstStepFamilyPeriodicExternal D.weights firstParametersProfile.toFun (2 * C.scale) k)
    (a c r : {x : ℝ // 0 < x})
    (hp : ∀ ω ω', ω ≠ ω' →
      2 * r.val < momentumTorusDistance (M.infrared.shell.p ω) (M.infrared.shell.p ω'))
    (hK : anchoredKernelNorm (movingFirstStepSignedKernel Q D L T 1 sites member) a c ≠ ⊤)
    (htie : M.bulk.InitialFromCompensated
      (movingFirstStepPhysicalInteraction Q L T D member sites a c r
        M.infrared.shell.p hp hK).toJetKernel F.s₀.val z.val) :
    M.bulk.initialInteraction.PhysicalReal := by
  have hpaired : M.infrared.shell.p 1 = -M.infrared.shell.p 0 := by
    rw [M.center_eq.1, M.center_eq.2]
    exact M.bulk.pairedFermiPoints
  change M.bulk.initialInteraction = _ at htie
  rw [htie]
  exact lastMode_compensatedSeed_physicalReal_of_kernels M.infrared.shell.p hpaired Q L T D
    member sites F z hfast hext a c r hp hK

end TiltedIsing.Impl.Transfer
