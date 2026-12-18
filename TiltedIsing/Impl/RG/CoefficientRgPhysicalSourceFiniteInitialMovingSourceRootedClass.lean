-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingCombinedTuple
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingSourceRootedRate
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedSeries
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass

/-! # Source-rooted decay for the physical moving derivative -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal

/-- The actual one-edge derivative can be rooted at the source edge
before summing all retained output coordinates. The positive rooted rates
of the thin and fat interactions give the same small factor in the entire
source-rooted derivative mass (the proof of Theorem 5.15 [`thm:torus-first-step`]; Lemma 5.30 [`lem:source-endpoints-localization`]). -/
theorem torusFirstTrees_movingSourceRootedDerivative_le_of_splitRates
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {d : ℕ}
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (ch : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (p : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (u rB rW s v η ρ : ℝ) (hu : 0 < u) (hrB : 0 ≤ rB) (hrW : 0 ≤ rW)
    (hs : 0 < s) (hsrow : 2*s ≤ C.rowExponent) (hsext : 3*s ≤ C.externalExponent)
    (hv : 0 < v) (hη : 0 ≤ η) (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1)
    (hdet : ∀ P, ((ch P).patchMatrix K.weights y).det ≠ 0)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (edge : RGTorusEdgeOrbit T)
    (Δt Δf b : ℝ≥0∞) (hδ : Δt + Δf ≠ 0) (hδb : Δt + Δf ≤ b)
    (hb : b ≠ ⊤) :
    let w := K.weights
    let Γ := rgPeriodLattice T.basis
    let A : RGTorusEdgeOrbit T → ℂ := fun _ => (ρ : ℂ)
    let thin (P : RGTorusPattern T) :=
      torusFirstTreesMovingSupportActivity (TorusFirstTreesInputChart.ordinary P).selected
        C u rB rW (2*s+s) (2*s*(3*(rgTorusPatternSupport P).card))
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A) 1
    let fat (P : RGTorusPattern T) :=
      torusFirstTreesMovingSupportActivity (ch P).selected C u rB rW (2*s+s)
        (2*s*(3*(rgTorusPatternSupport P).card))
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A)
        ((ch P).patchMatrix w y).det
    let L := max 1 (max
      (rW * (Real.exp (2*s+s) * C.externalMass) + max 1 (Real.sqrt (1 + u ^ 2)))
      (rB * (Real.exp (2*s+s) * C.externalMass) + max 1 (C.rowMass / u)))
    let free := ENNReal.ofReal (L ^ 2 * Real.exp (12*s))
    let G := ENNReal.ofReal (24 * (Real.exp (2*s * Real.sqrt 2) * C.rowMass))
    let E := (ENNReal.ofReal (Real.exp (2*η)) * free) *
      ENNReal.ofReal (2 * ρ) * ENNReal.ofReal (Real.exp (2 * v))
    let δ := Δt + Δf
    let B := (b + 3*E) / (1 - 4 * (G * (b + 3*E) / ENNReal.ofReal v))
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      thin P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ Δt) →
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      fat P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ Δf) →
    4 * (G * (b + 3*E) / ENNReal.ofReal v) ≤ ENNReal.ofReal (1/2) →
    let base (i : TorusFirstTreesInput T J) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern i) * torusFirstTreesMovingInputActivity D β ξ hT i

    torusFirstTreesMovingSourceRootedDerivativeMass w y
      (movingFastCovarianceSymbol (sourceFastSetup F p)) (K.externalMultiplier p)
      rB rW s η out base edge ≤ (B / b / ENNReal.ofReal ρ) * δ := by
  intro w Γ A thin fat L free G E δ B hthin hfat hreserve base
  let support := torusFirstTreesInputSupport (T := T) (F := J)
  let m := movingFastCovarianceSymbol (sourceFastSetup F p)
  let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstTreesMovingPhysicalFastRow T y m) x z
  let interaction P := thin P + fat P
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hk x z : k x z = k z x := by
    simp only [k, torusFirstTrees_stencilEdge_comm Γ (2*s) (torusFirstTreesMovingPhysicalFastRow T y m) x z]
  have hrow x : (∑' z, k x z) ≤ G := by
    have h := torusFirstTrees_movingStencilEdge_row_le_of_class T y F K p hfast
      (2*s) (by positivity) hsrow x
    change (∑' z, 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstTreesMovingPhysicalFastRow T y m) x z) ≤ _
    rw [ENNReal.tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h (bot_le : (0 : ℝ≥0∞) ≤ 2)).trans_eq ?_
    dsimp only [G]
    rw [← mul_assoc, ENNReal.ofReal_mul (by norm_num : 0 ≤ (24 : ℝ))]
    norm_num
  have hi x : (∑' P, if x ∈ rgTorusPatternSupport P then
      interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ δ := by
    have hsum (P : RGTorusPattern T) :
        (if x ∈ rgTorusPatternSupport P then
          interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
            (rgTorusPatternSupport P) else 0) =
        (if x ∈ rgTorusPatternSupport P then
          thin P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
            (rgTorusPatternSupport P) else 0) +
        (if x ∈ rgTorusPatternSupport P then
          fat P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
            (rgTorusPatternSupport P) else 0) := by
      split_ifs <;> simp [interaction, add_mul]
    simp_rw [hsum]
    rw [ENNReal.tsum_add]
    exact add_le_add (hthin x) (hfat x)
  have hE : E ≠ ⊤ := by
    dsimp only [E, free]
    repeat apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  have hnum : b + 3*E ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hb, ENNReal.mul_ne_top (by norm_num) hE⟩
  have hden : 1 - 4 * (G * (b + 3*E) / ENNReal.ofReal v) ≠ 0 := by
    apply ne_of_gt
    apply tsub_pos_of_lt
    exact hreserve.trans_lt (by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num)
  have hB : B ≠ ⊤ := ENNReal.div_ne_top hnum hden

  refine torusFirstTrees_movingSourceRootedDerivative_le_of_tupleBound w y hy m
    (K.externalMultiplier p) rB rW s v η ρ hv hη hρ hρ₁ out base edge edge.1.1
    (by simp [rgTorusEdgeOrbitSupport]) interaction k hk G δ b free hδ hδb hb hrow hi hB ?_
  intro r input
  exact (torusFirstTrees_movingCombinedSiteTuple_le_of_class D β hβ ξ hξ hT split
    ch y hy₀ hy₁ hy₂ F K p hfast hmu hsmall hprofile u rB rW s s hu hrB hrW hs.le hs.le
    (by linarith) A input out (Finset.univ.biUnion fun i => support (input i))
    (fun x hx => by
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
      exact ⟨i, hi⟩) hdet).1

end TiltedIsing.Impl.RG
