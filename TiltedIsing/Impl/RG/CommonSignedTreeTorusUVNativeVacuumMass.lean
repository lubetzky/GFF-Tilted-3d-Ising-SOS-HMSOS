-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEmptyCoordinate
public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import Mathlib.Tactic

/-! # Summing the connected vacuum orders with two root masses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Grassmann
open scoped ENNReal

/-- Apply the all-order rooted sum to the actual thin, fat and free-source
native tupling. The vacuum needs no outgoing field weight. Interaction
roots cost the number of sites and free-source roots cost the number of
specified orbit edges. -/
theorem physicalTorusUVBareSiteConnected_le_of_nativeRootMass
    {Ξ : Type} [TopologicalSpace Ξ] {T : RGTorusShape} {d : ℕ}
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ)
    (hξ : ξ ∈ D.parameterRange) (hT : T ∈ D.tori) (split : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (fatChart : ∀ P : RGTorusPattern T, TorusFirstTreesInputChart P)
    (y : Fin 3 → ℂ) (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.s₀.val F.bStar) C)
    (p : DressedSourceParameter F.s₀.val F.bStar)
    (hfast : ∀ x, K.covariance.kernel p x = dressedSourceFastSpatialMatrixElement F p x)
    (hmu : (sourceFastSetup F p).mu = kasteleynSymbol K.weights)
    (O : AdaptedInfraredCutoffData) (hO : S2PhysicalChart F p O)
    (I E₀ : ℝ) (hI : 0 < I) (hE₀ : 0 ≤ E₀)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E₀)
    (hcapD : E₀ * (2*I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1+4*I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) (M : ℝ) (hM : 0 < M)
    (hm : ∀ k, ‖physicalTorusUVNativeFastSymbol (sourceFastSetup F p) O j k‖ ≤ M)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier p k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (cut : TorusFirstStepCutoff) (hcut : cut.cutoff.weights = K.weights)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ)
    (u v ρ : ℝ) (hu : 0 < u) (hv : 0 < v) (hρ : 0 ≤ ρ) (hρone : ρ ≤ 1)
    (hA : ∀ e ∈ J, ‖A e‖ ≤ ρ) (G δ : ℝ≥0∞) (hδ : δ ≠ ⊤)
    (hdet : ∀ P, ((fatChart P).patchMatrix K.weights y).det ≠ 0) :
    let w := K.weights
    let mf := physicalTorusUVNativeFastSymbol (sourceFastSetup F p) O j
    let ms := K.externalMultiplier p
    let C' := { C with rowMass := M, rowMass_pos := hM }
    let k x z := 2 * torusFirstTreesStencilEdge (rgPeriodLattice T.basis) 0
      (torusFirstTreesMovingPhysicalFastRow T y mf) x z
    let interaction (P : RGTorusPattern T) :=
      torusFirstTreesMovingSupportActivity (TorusFirstTreesInputChart.ordinary P).selected C' u 0 0 0 0
        (rgTorusLabelledThinCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A) 1 +
      torusFirstTreesMovingSupportActivity (fatChart P).selected C' u 0 0 0 0
        (rgTorusLabelledFatCoefficient D β hβ ξ hξ hT split w y P * rgTorusPatternSourceMultiplier P A)
        ((fatChart P).patchMatrix w y).det
    let L := max 1 (max (max 1 (Real.sqrt (1 + u ^ 2))) (max 1 (M/u)))
    let free := ENNReal.ofReal (L^2)
    let charge := free * ENNReal.ofReal (2*ρ) * ENNReal.ofReal (Real.exp (2*v))
    let rate := 4 * (G * (δ + 3*charge) / ENNReal.ofReal v)
    (∀ x, (∑' z, k x z) ≤ G) →
    (∀ x, (∑' P, if x ∈ rgTorusPatternSupport P then
      interaction P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
        (rgTorusPatternSupport P) else 0) ≤ δ) →
    rate ≤ 1/2 →
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (gaussianCovarianceFunctional (torusFirstTreesMovingSiteCovariance T y mf))
      (physicalTorusUVBareSiteInsertion D β ξ hT cut y J A))
    Summable (fun m => ‖c m‖) ∧
      (∑' m, ‖c m‖) ≤
        (2 * ((Fintype.card (QuotientHexVertex (rgPeriodLattice T.basis)) : ℝ≥0∞) * δ +
          (J.card : ℝ≥0∞) * (2*charge))).toReal := by
  classical
  intro w mf ms C' k interaction L free charge rate hrow hroot hrate c
  let V := QuotientHexVertex (rgPeriodLattice T.basis)
  let num : ℝ≥0∞ := (Fintype.card V : ℝ≥0∞) * δ + (J.card : ℝ≥0∞) * (2*charge)
  let activity := torusFirstTreesCombinedActivity (F := J) w y A interaction free
  have hy (i : Fin 3) : ‖y i‖ = 1 := by
    fin_cases i
    · simp [hy₀]
    · exact hy₁
    · exact hy₂
  have hcharge : charge ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hnum : num ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top (by simp) hδ, ENNReal.mul_ne_top (by simp)
      (ENNReal.mul_ne_top (by norm_num) hcharge)⟩
  have hB : 2 * num ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hnum
  have hw : firstTreeWindowPatternSeries torusFirstTreesInputSupport activity k ≤ 2 * num := by
    have h := torusFirstTrees_combinedWindowSeries_le_of_interactionRooted J w y hy A ρ hρ
      hρone hA interaction k v hv G δ free hrow hroot
    refine h.trans ?_
    change num / (1-rate) ≤ 2 * num
    have hd : (2 : ℝ≥0∞)⁻¹ ≤ 1-rate := by
      calc
        _ = (1 : ℝ≥0∞) - 1/2 := by norm_num
        _ ≤ _ := tsub_le_tsub_left hrate _
    simpa only [div_eq_mul_inv, inv_inv, mul_comm num 2] using
      ENNReal.div_le_div_left hd num
  apply physicalTorusUVBareSiteOrder_summable_of_windowMass D β ξ hT cut y J A
    mf ms 0 0 activity k (2 * num) hB _ hw
  intro r p'
  rw [hcut, ← physicalTorusUVMovingTuple_empty_eq_scalar w y mf ms 0 0 out]
  let marks := (∅ : Finset V)
  have H := (physicalTorusUVNativeCombinedTuple_le_of_chartBounds D β hβ ξ hξ hT split
    fatChart y hy₀ hy₁ hy₂ F K p hfast hmu O hO I E₀ hI hE₀ hmap hderiv hcapD hcapJ
    j M hM hm hsmall hprofile u 0 0 0 0 hu le_rfl le_rfl le_rfl le_rfl
    (by simpa using C.externalExponent_pos.le) A p' out marks (by simp [marks]) hdet).1
  rw [show (2*0+0 : ℝ) = 0 by norm_num] at H
  simp only [zero_mul, mul_zero, Real.exp_zero, mul_one, zero_add] at H
  exact (Finset.single_le_sum (f := fun U =>
    ENNReal.ofReal ‖torusFirstTreesMovingSiteTupleCoefficient w y mf ms 0 0 out p'
      (fun z => torusFirstTreesPatchInputSign (torusFirstTreesInputPattern z) *
        torusFirstTreesMovingInputActivity D β ξ hT z) A U‖)
    (fun _ _ => bot_le) (Finset.mem_univ ∅)).trans (by
      simpa [torusFirstTreesMovingSiteTupleCoefficient, activity, k, C', free, L, interaction] using H)

end TiltedIsing.Impl.RG.Packet3

