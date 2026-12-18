-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledPrefactor
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledTerminalSummability
import Mathlib.Tactic

/-! # Retained source factorization from the finite sampled prefix -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped FirstSourceGaussianBanach

/-- Terminal moments of the compensated physical ultraviolet seed on the
source-independent sampled prefix (the proof of Lemma 5.27 [`lem:moving-first-integration`]; Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def hmsosCanonicalSampledPhysicalTerminalMoments
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ)
    (T : RGTorusShape) (hT : T ∈ F.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (P : PhysicalDispersionSetup) {m : ℕ}
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) m) :
    HmsosCanonicalSampledTerminalMoments T (Fintype.card (hmsosStoppedSlow T y P)) m :=
  let L (A : RGTorusEdgeOrbit T → ℂ) := ∑' r, hmsosSampledSourceUVOrder F β ξ T hT w y P A r
  let v A := grassmannScalarPart _ (L A)
  G.terminalMoments v (fun A => L A - v A • 1 + bilinearForm _ (hmsosSampledSourceCompensation T y P))

set_option backward.isDefEq.respectTransparency false in
/-- Analytic and frame inputs for the finite sourced factorization. The
prefix acts in one frame at all amplitudes. The terminal covariance has
uniformly bounded support and entries in its integrated variables. The
smallness condition is on the terminal action formed by that same prefix,
including the amplitude zero on the empty support (Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
structure HmsosCanonicalSampledRetainedPrefixInputs
    (F : RGAdmissible (ℝ × ℝ)) (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    {k m n : ℕ} (h : Fintype.card (hmsosStoppedSlow T y P) = k + 2)
    (f : GeneratorSpace (k + 2) ≃ₗ[ℂ] GeneratorSpace (k + 2))
    (G : HmsosCanonicalSampledSourcePrefix (Fintype.card (hmsosStoppedSlow T y P)) m)
    (e : Fin n ↪ Fin m) (g : Fin m → ℂ) (b : ℕ) (B η : ℝ)
    (Ncan : Finset CoefficientRgEdge → ℕ) (radius : Finset CoefficientRgEdge → ℝ) : Prop where
  sourcePrefix : HmsosCanonicalSampledSourcePrefixInputs F β ξ T hT w y P h f G Ncan radius
  activeCount : n ≤ b
  diagonal : G.covariance = Matrix.diagonal g
  inactive : ∀ i ∉ Set.range e, g i = 0
  covarianceBound : ∀ a, ‖g (e a)‖ ≤ B
  terminalSmall : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
    ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
      ‖(hmsosCanonicalSampledPhysicalTerminalMoments F β ξ T hT w y P G).activeInteraction e
        (torusFirstStepProjectSources T E A)‖ ≤ η

set_option backward.isDefEq.respectTransparency false in
/-- The exact zero-source and retained-source clauses on the finite sampled
prefix, in the same final field units as the prefactor bound. `G.J` counts
the bare annulus, so `G.J - 1` is the stop in the causal normalization.
The threshold is fixed before the physical parameters, torus, twist or
support. Both statements integrate the actual unnormalized polynomial
and apply at singular twists (Proposition 5.37 [`prop:last-mode-source-formula`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem hmsosCanonicalRetainedIdentity_of_sampledPrefix_and_activeBound
    (b : ℕ) (B : ℝ) (hB : 0 ≤ B) :
    ∃ η : ℝ, 0 < η ∧
      ∀ (F : RGAdmissible (ℝ × ℝ)) {β : ℝ} (hβ : β ∈ F.betaRange)
        {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) (w : LiquidHoneycombWeights)
        (T : RGTorusShape) (hT : T ∈ F.tori) (y : Fin 3 → ℂ) (hy : y 0 = 1)
        (_hyunit : ∀ i, ‖y i‖ = 1) (L : DressedDispersionSourceFastFamily)
        (z : DressedSourceParameter L.toSmall.s₀.1 L.toSmall.bStar)
        (_hw : (sourceFastSetup L z).mu = kasteleynSymbol w)
        {k m n : ℕ} (h : Fintype.card (hmsosStoppedSlow T y (sourceFastSetup L z)) = k + 2)
        (f : GeneratorSpace (k + 2) ≃ₗ[ℂ] GeneratorSpace (k + 2))
        (G : HmsosCanonicalSampledSourcePrefix
          (Fintype.card (hmsosStoppedSlow T y (sourceFastSetup L z))) m)
        (e : Fin n ↪ Fin m) (g : Fin m → ℂ)
        (Ncan : Finset CoefficientRgEdge → ℕ) (radius : Finset CoefficientRgEdge → ℝ),
        Ncan ∅ ≤ (T.scale : ℕ) → 0 ≤ radius ∅ →
        HmsosCanonicalSampledRetainedPrefixInputs F β ξ T hT w y (sourceFastSetup L z)
          h f G e g b B η Ncan radius →
        ∀ (D : AdaptedInfraredCutoffData) (H : SourceCriticalHistory) (t : ℂ),
          let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
          let Z : ℂ := R.Z (G.J - 1)
          Z ≠ 0 → t ^ 2 = (T.scale : ℂ) / Z →
          let P := hmsosCanonicalStoppedTorusPolynomial F β ξ T hT w y (sourceFastSetup L z) h f
          let M := hmsosCanonicalSampledPhysicalTerminalMoments F β ξ T hT w y (sourceFastSetup L z) G
          let S := (M.toReadouts P).rescale Z (T.scale : ℂ) t
          (rgBerezin F β hβ ξ hξ T hT w y hy (fun _ => 0) =
            S.prefactor * berezin 2 (NormedSpace.exp S.action)) ∧
          ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
            ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
              berezin 2 (S.polynomial E A) =
                rgBerezin F β hβ ξ hξ T hT w y hy (torusFirstStepProjectSources T E A) ∧
              S.polynomial E A =
                (S.prefactor * Complex.exp (S.ultraviolet E A +
                  (∑ j ∈ Finset.range S.J, S.shell E j A) + S.terminal E A)) •
                  NormedSpace.exp (S.action + S.mixed E A) := by
  obtain ⟨η, hη, hretained⟩ := hmsosCanonicalRetainedIdentity_of_activeTerminalBound b B hB
  refine ⟨η, hη, ?_⟩
  intro F β hβ ξ hξ w T hT y hy hyunit L z hw k m n h f G e g Ncan radius hN hr I
    D H t R Z hZ ht P M S
  have hm : ∀ E, max (Ncan ∅) (Ncan E) ≤ (T.scale : ℕ) →
      ∀ A : CoefficientRgFiniteSource E, ‖A‖ ≤ radius E →
        M.HasExactMomentAt P (torusFirstStepProjectSources T E A) :=
    hmsosCanonicalSampledSourcePrefix_of_inputs
      F β ξ T hT w y (sourceFastSetup L z) h f G Ncan radius I.sourcePrefix
  have hzero : torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0 = 0 := by
    ext edge
    simp [torusFirstStepProjectSources]
  have hempty : max (Ncan ∅) (Ncan ∅) ≤ (T.scale : ℕ) := by simpa only [max_self] using hN
  have hrzero : ‖(0 : CoefficientRgFiniteSource ∅)‖ ≤ radius ∅ := by simpa using hr
  have hmoment₀ : M.HasExactMomentAt P 0 := by simpa only [hzero] using hm ∅ hempty 0 hrzero
  have hsmall₀ : ‖M.activeInteraction e 0‖ ≤ η := by
    simpa only [hzero] using I.terminalSmall ∅ hempty 0 hrzero
  obtain ⟨hread₀, hread⟩ := hretained F hβ hξ w T hT y hy hyunit L z hw h f M e g
    I.activeCount I.diagonal I.inactive I.covarianceBound Ncan radius hN
    ⟨hmoment₀, hsmall₀⟩
    (fun E hNE A hA => ⟨hm E hNE A hA, I.terminalSmall E hNE A hA⟩)
  have hscale : (T.scale : ℂ) ≠ 0 := by exact_mod_cast T.scale.pos.ne'
  obtain ⟨hv₀, hv⟩ := (M.toReadouts P).rescale_berezin_of_sq Z (T.scale : ℂ) t hZ hscale ht
  refine ⟨hread₀.trans hv₀.symm, ?_⟩
  intro E hNE A hA
  obtain ⟨hBerezin, hPolynomial⟩ := hread E hNE A hA
  exact ⟨(hv E A).1.trans hBerezin, (hv E A).2 hPolynomial⟩

end TiltedIsing.Impl.Transfer
