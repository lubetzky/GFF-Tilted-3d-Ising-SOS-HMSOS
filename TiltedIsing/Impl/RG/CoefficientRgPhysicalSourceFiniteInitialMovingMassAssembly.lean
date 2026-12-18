-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingCombinedTuple
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedMass
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingReservedSeries
import TiltedIsing.Impl.RG.TorusFirstTreesMarkedProfile
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingVacuum
import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass

/-! # Rooted summation of the actual moving coefficient tuples -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann
open scoped ENNReal

/-- The explicit thin, fat, and free-source bounds imply the reserved
rooted bound for the actual moving finite coefficients. The size weight
counts input occurrences and the spatial weight sees every input and
output site (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_movingFullFootprintRootedMass_le_of_splitRates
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
    (hv : 0 < v) (hη : 0 ≤ η) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (hdet : ∀ P, ((ch P).patchMatrix K.weights y).det ≠ 0)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (root : QuotientHexVertex (rgPeriodLattice T.basis))
    (Δt Δf H : ℝ≥0∞) (ht : Δt ≠ ⊤) (hf : Δf ≠ ⊤) (hH : H ≠ ⊤) :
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
    let B := (δ + 3*E) / (1 - 4 * (G * (δ + 3*E) / ENNReal.ofReal v))
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      thin P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ Δt) →
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      fat P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal (v + η))
        (rgTorusPatternSupport P) else 0) ≤ Δf) →
    (∑' x : QuotientHexVertex Γ,
      ENNReal.ofReal (Real.exp (-s * torusFirstTreesQuotientEdgeCost Γ root.1 x.1))) ≤ H →
    4 * (G * (δ + 3*E) / ENNReal.ofReal v) ≤ ENNReal.ofReal (1/2) →
    let base (i : TorusFirstTreesInput T J) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern i) * torusFirstTreesMovingInputActivity D β ξ hT i
    let mass := torusFirstTreesMovingFullFootprintRootedMass w y
      (movingFastCovarianceSymbol (sourceFastSetup F p)) (K.externalMultiplier p) rB rW s η ρ out base root
    let vacuum (i : FirstTreeInputTupleIndex (TorusFirstTreesInput T J)) :=
      torusFirstTreesMovingSiteTupleCoefficient w y
        (movingFastCovarianceSymbol (sourceFastSetup F p)) (K.externalMultiplier p)
        rB rW out i.2 base A ∅ / ((i.1+1).factorial : ℂ)
    mass ≤ B * (2*H) ∧ mass ≠ ⊤ ∧
      (∑' i, ENNReal.ofReal ‖vacuum i‖) ≤ (Fintype.card (QuotientHexVertex Γ) : ℝ≥0∞) * B ∧
      Summable (fun i => ‖vacuum i‖) := by
  intro w Γ A thin fat L free G E δ B hthin hfat hpin hreserve base mass vacuum
  let m := movingFastCovarianceSymbol (sourceFastSetup F p)
  let k x z := 2 * torusFirstTreesStencilEdge Γ (2*s) (torusFirstTreesMovingPhysicalFastRow T y m) x z
  let interaction P := thin P + fat P
  have hy (j : Fin 3) : ‖y j‖ = 1 := by
    fin_cases j
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hA (e : RGTorusEdgeOrbit T) (_ : e ∈ J) : ‖A e‖ ≤ ρ := by
    simp [A, Complex.norm_real, Real.norm_of_nonneg hρ]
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
  have series := torusFirstTrees_combinedReservedSeries_le_of_interactionRooted J w y hy A
    ρ hρ hρ₁ hA interaction k v η hv hη G δ free hrow hi
  have hE : E ≠ ⊤ := by
    dsimp only [E, free]
    repeat apply ENNReal.mul_ne_top
    all_goals exact ENNReal.ofReal_ne_top
  have hnum : δ + 3*E ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ht, hf⟩, ENNReal.mul_ne_top (by norm_num) hE⟩
  have hden : 1 - 4 * (G * (δ + 3*E) / ENNReal.ofReal v) ≠ 0 := by
    apply ne_of_gt
    apply tsub_pos_of_lt
    exact hreserve.trans_lt (by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
      norm_num)
  have hB : B ≠ ⊤ := ENNReal.div_ne_top hnum hden
  let support := torusFirstTreesInputSupport (T := T) (F := J)
  let activity := torusFirstTreesCombinedActivity (F := J) w y A interaction free
  let reserved x := ENNReal.ofReal (Real.exp (η * (support x).card)) * activity x
  have htuple (r : ℕ) (input : Fin (r+1) → TorusFirstTreesInput T J) :=
    torusFirstTrees_movingCombinedSiteTuple_le_of_class D β hβ ξ hξ hT split ch y hy₀ hy₁ hy₂
      F K p hfast hmu hsmall hprofile u rB rW s s hu hrB hrW hs.le hs.le (by linarith) A input out
      (Finset.univ.biUnion fun i => support (input i))
      (fun x hx => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
        exact ⟨i, hi⟩) hdet
  have hp := torusFirstTrees_movingFullFootprintRootedMass_le_of_tupleBound w y m (K.externalMultiplier p)
    rB rW s η s ρ out base activity k hk B H hB hH root
    (by simpa only [torusFirstTrees_quotientEdgeCost_comm Γ root.1] using hpin) series (by
      intro r input
      have h := (htuple r input).2 (out.symm root)
      simpa only [torusFirstTreesMovingSiteTupleCoefficient, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero,
        Equiv.apply_symm_apply] using h)
  refine ⟨hp.1, hp.2, torusFirstTrees_movingVacuumSeries_le_of_rootedTupleBound w y m
    (K.externalMultiplier p) rB rW out base A reserved k B hB series ?_⟩
  intro r input
  let C0 := torusFirstTreesMovingSiteTupleCoefficient w y m (K.externalMultiplier p) rB rW out
    input base A
  let marks := Finset.univ.biUnion fun i => support (input i)
  let weighted (U : Finset (Fin (2*d))) := ENNReal.ofReal
    (‖C0 U‖ * Real.exp (s * torusFirstTreesQuotientTreeLength Γ Prod.fst (marks ∪ U.image out)))
  calc
    _ ≤ weighted ∅ := ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hs.le (torusFirstTrees_quotientTreeLength_nonneg Γ Prod.fst _))))
    _ ≤ ∑ U, weighted U := Finset.single_le_sum (f := weighted) (fun _ _ => bot_le) (Finset.mem_univ ∅)
    _ ≤ firstTreePatternTupleWeight support activity k input := (htuple r input).1
    _ ≤ _ := torusFirstTrees_tupleWeight_le_sizeReserve support activity k η hη input

end TiltedIsing.Impl.RG
