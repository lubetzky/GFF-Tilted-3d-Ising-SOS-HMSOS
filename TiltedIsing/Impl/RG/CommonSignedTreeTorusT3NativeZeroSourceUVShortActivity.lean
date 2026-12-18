-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortTupleMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortAllocatedMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
import Mathlib.Tactic

/-! # Thin and fat patch activities for the short unmarked UV tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

noncomputable section

/-- Distribute the fixed-tuple short-image bound over the two endpoint
activities. Each coefficient uses the determinant of its own patch.
The identity patch handles the zero-activity case, and the connected
factorial remains the one from the unmarked cumulant. -/
theorem physicalT3_nativeUVShortTupleActivity_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {hβ : β ∈ F.betaRange} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d₀ : ℝ) (hd : 0 < d₀)
    (hangle : d₀ ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d₀)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d₀ + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d₀ hd hangle)
    (hsep : 6*d₀ < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {k : ℕ}
    (p : Fin (k+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)))
    (P : Fin (k+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hproj : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O 0 (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 ≤ μ) :
    let words := physicalTorusOuterWords p
    let slots := firstTreeInputSlotEnum words
    let label := firstTreeInputSlotLabel words
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let mass x := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O 0 x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    (∀ a b (x y : HexCoord),
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T a →
      (y : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T b →
      HasSum (physicalVacuumNativeSiteImage S O 0 x y) (C a b)) →
    ∀ (short : VacuumTorusTupleHistory p → Prop)
      (x : VacuumTorusTupleHistory p → Fin (Fintype.card (FirstTreeInputSlot words)) → HexCoord)
      (shift : VacuumTorusTupleHistory p → Fin (k+1) → rgPeriodLattice T.basis),
    (∀ h, short h → ∀ l,
      (x h l : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label l).1 ∧
        (x h l, decide ((label l).2 = 0)) ∈ ((P (slots l).1).support : Set HexVertex)) →
    (∀ h, short h →
      let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.1.val
      let bs := firstTreeRoleBlackSlot role h.1.property
      let ws := firstTreeRoleWhiteSlot role h.1.property
      let pos l := x h l + (shift h (slots l).1).val
      ∀ a b, momentumNorm (rgIntegerDisplacement
        (torusFirstStepModeCoordinates (pos (bs a)) - torusFirstStepModeCoordinates (pos (ws b)))) ≤
        vacuumTreeSystole T / 4) →
    let amp v := physicalTorusOuterAmplitude F β ξ hT cut G.twist 0 (p v)
    let sumMarks (h : VacuumTorusTupleHistory p) :=
      if short h then
        let role := firstTreeChoiceRole (fun l => (label l).2 != 0) h.1.val
        let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily words)
          (firstTreeBalancedRoleEnum role h.1.property)
        let bs := firstTreeRoleBlackSlot role h.1.property
        let ws := firstTreeRoleWhiteSlot role h.1.property
        let image a b (γ : rgPeriodLattice T.basis) := physicalVacuumNativeSiteImage S O 0
          (x h (bs a)) (x h (ws b)) (torusFirstStep_periodModeEquiv T γ)
        ∑' c, ‖vacuumShortLiftChanges h.2.1.val f.blackVertex f.whiteVertex h.2.2.1.val
          (physicalVacuumOrderSign 0 ⟨p,h⟩) amp (C.submatrix (Prod.fst ∘ label ∘ bs)
            (Prod.fst ∘ label ∘ ws)) image (shift h) c‖
      else 0
    let patch v tag := vacuumPlanarInputPatch L Pmatch tag (P v)
    let patchT v tag := vacuumFirstChange_projectPatch T L Pmatch tag (P v) (hi v)
    let det v tag := ‖(rgTorusPatchMatrix (patchT v tag)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p v)
    (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) →
    let price := 4 * Real.exp 4
    let cost v tag := Real.exp (3*η*((patch v tag).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) * (η⁻¹ + 2*(M*price)/η^2)
    let line x y := ENNReal.ofReal price * (2*vacuumShortSupportLine T mass x y)
    let activity v := ∑ tag, ENNReal.ofReal (coeff v tag / det v tag * cost v tag)
    ENNReal.ofReal (∑' h, sumMarks h) ≤ ENNReal.ofReal scale *
      (firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p) activity line id /
        ((k+1).factorial : ℝ≥0∞)) := by
  intro words slots label C mass symbol χs hSpec hRest hMass hMassCap hImage short x shift hx hShort
    amp sumMarks patch patchT det coeff hdet price cost scale line activity
  let support := torusFirstTreesInputSupport ∘ p
  let trees := ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
    ∏ l : Fin k, firstTreeSupportEdge line (support (firstTreeLabelledParent S l)) (support l.succ)
  let f : ℝ≥0∞ := ((k+1).factorial : ℝ≥0∞)⁻¹
  let X := ENNReal.ofReal (∑' h, sumMarks h)
  have hA (v : Fin (k+1)) (tag : Bool) : 0 ≤ coeff v tag := by
    unfold coeff vacuumTorusEndpointSplitMass
    cases p v <;> split <;> positivity
  have hU (v : Fin (k+1)) : det v false = 1 := by
    unfold det patchT
    rw [vacuumFirstChange_projectPatch_thin_det, norm_one]
  have hcancel (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (det v tag) * (ENNReal.ofReal (coeff v tag) / ENNReal.ofReal (det v tag)) =
        ENNReal.ofReal (coeff v tag) := by
    by_cases hz : coeff v tag = 0
    · simp [hz]
    · have hd : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (hdet v tag hz).symm
      rw [mul_comm]
      exact ENNReal.div_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hd)) ENNReal.ofReal_ne_top
  have hamp (v : Fin (k+1)) : ‖amp v‖ ≤ ∑ tag, coeff v tag := by
    have hz : torusFirstTreesInputSourceFactor 0 (p v) = 1 := by
      cases h : p v with
      | inl P => simp [torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier]
      | inr e => exact (Finset.notMem_empty _ e.property).elim
    simpa only [amp, physicalTorusOuterAmplitude, hz, mul_one, norm_mul,
      torusFirstTreesPatchInputSign, norm_pow, norm_neg, norm_one, one_pow, one_mul] using
      vacuumTorusInputBaseScalar_norm_le_split Q hT cut.cutoff.weights G.twist (p v)
  have hSrc : ENNReal.ofReal (∏ v, ‖amp v‖) ≤ ∏ v, ∑ tag, ENNReal.ofReal (coeff v tag) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg _)]
    apply Finset.prod_le_prod
    intro v _
    rw [← ENNReal.ofReal_sum_of_nonneg (fun tag _ => hA v tag)]
    exact ENNReal.ofReal_le_ofReal (hamp v)
  have hmark₀ (h : VacuumTorusTupleHistory p) : 0 ≤ sumMarks h := by
    dsimp only [sumMarks]
    split
    · exact tsum_nonneg fun _ => norm_nonneg _
    · exact le_rfl
  have hBound (tag : Fin (k+1) → Bool) :
      X * ∏ v, ENNReal.ofReal (det v (tag v)) ≤
        (∏ v, ∑ t, ENNReal.ofReal (coeff v t)) *
          ((∏ v, ENNReal.ofReal (cost v (tag v))) * (ENNReal.ofReal scale * (f*trees))) := by
    as_aux_lemma =>
      have hs := physicalT3_nativeUVShortTupleMass_of_stencilMass F β ξ hT G cut S O
        weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr p P hi hproj L Pmatch tag
        hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ
      dsimp only at hs
      have hs := hs hSpec hRest hMass hMassCap hImage short x shift hx hShort
      have hmass₀ : 0 ≤ (∑' h, sumMarks h) := tsum_nonneg hmark₀
      have hs₀ : 0 ≤ scale := by dsimp only [scale,price]; positivity
      have hpref : 0 ≤ ((k+1).factorial : ℝ)⁻¹ := by positivity
      have hScale :
          ENNReal.ofReal (Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
            ((((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) * (η⁻¹ + 2*(M*price)/η^2))) =
            ENNReal.ofReal scale * f * ENNReal.ofReal (∏ v, ‖amp v‖) := by
        have he : Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
            ((((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) * (η⁻¹ + 2*(M*price)/η^2)) =
            scale * (((k+1).factorial : ℝ)⁻¹) * ∏ v, ‖amp v‖ := by
          unfold scale
          ac_rfl
        rw [he, ENNReal.ofReal_mul (mul_nonneg hs₀ hpref), ENNReal.ofReal_mul hs₀,
          ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (k+1).factorial), ENNReal.ofReal_natCast]
      change ENNReal.ofReal ((∑' h, sumMarks h) * ∏ v, det v (tag v)) ≤
        ENNReal.ofReal (Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          ((((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) * (η⁻¹ + 2*(M*price)/η^2))) *
          (∏ v, ENNReal.ofReal (cost v (tag v))) * trees at hs
      rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg _), ← ENNReal.ofReal_mul hmass₀]
      refine hs.trans ?_
      rw [hScale]
      calc
        _ = ENNReal.ofReal (∏ v, ‖amp v‖) *
            ((∏ v, ENNReal.ofReal (cost v (tag v))) * (ENNReal.ofReal scale * (f*trees))) := by ac_rfl
        _ ≤ _ := mul_le_mul_of_nonneg_right hSrc bot_le
  have hX := shortTuple_mul_prod_split_le X (ENNReal.ofReal scale * (f*trees))
    (fun v tag => ENNReal.ofReal (coeff v tag)) (fun v tag => ENNReal.ofReal (det v tag))
    (fun v tag => ENNReal.ofReal (cost v tag)) (fun _ _ => ENNReal.ofReal_ne_top)
    (fun v => by rw [hU, ENNReal.ofReal_one]) hcancel hBound
  have hact (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (coeff v tag) / ENNReal.ofReal (det v tag) * ENNReal.ofReal (cost v tag) =
      ENNReal.ofReal (coeff v tag / det v tag * cost v tag) := by
    by_cases hd : det v tag = 0
    · have he : coeff v tag = 0 := by by_contra hc; exact hdet v tag hc hd
      simp [he,hd]
    · have hd' : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      rw [← ENNReal.ofReal_div_of_pos hd', ← ENNReal.ofReal_mul (div_nonneg (hA _ _) hd'.le)]
  simp_rw [hact] at hX
  change X ≤ (∏ v, activity v) * (ENNReal.ofReal scale * (f*trees)) at hX
  have htree : firstTreePatternTupleWeight support activity line id = (∏ v, activity v) * trees := by
    unfold firstTreePatternTupleWeight trees firstTreePatternUnrootedTerm
    rw [Finset.mul_sum]
    rfl
  rw [htree]
  exact hX.trans_eq (by unfold f; simp only [div_eq_mul_inv]; ac_rfl)

end

end TiltedIsing.Impl.RG.Packet3
