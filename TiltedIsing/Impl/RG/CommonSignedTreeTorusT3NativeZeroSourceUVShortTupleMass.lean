-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVShortPatchMass
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortTupleMass
import Mathlib.Tactic

/-! # Summing short native UV rows on the original unmarked tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

noncomputable section

/-- Sum the short-image mass over the actual ordered histories of an
unmarked tuple. All histories use the same selected endpoint patches.
The chosen short lifts may depend on the history. The bound uses only
the original support tree weight and retains the connected factorial. -/
theorem physicalT3_nativeUVShortTupleMass_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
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
    (fat : Fin (k+1) → Bool)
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
    let patch v := vacuumPlanarInputPatch L Pmatch (fat v) (P v)
    let patchT v := vacuumFirstChange_projectPatch T L Pmatch (fat v) (P v) (hi v)
    let Kdet := ∏ v, ‖(rgTorusPatchMatrix (patchT v)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let price := 4 * Real.exp 4
    let cost v := Real.exp (3*η*((patch v).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v).2.2.Residual)
    let δ := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4))
    let scale := δ * ((((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) * (η⁻¹ + 2*(M*price)/η^2))
    let line x y := ENNReal.ofReal price * (2*vacuumShortSupportLine T mass x y)
    let support v := torusFirstTreesInputSupport (p v)
    ENNReal.ofReal ((∑' h, sumMarks h) * Kdet) ≤
      ENNReal.ofReal scale * (∏ v, ENNReal.ofReal (cost v)) *
        ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
          ∏ l : Fin k, firstTreeSupportEdge line (support (firstTreeLabelledParent S l)) (support l.succ) := by
  intro words slots label C mass symbol χs hSpec hRest hMass hMassCap hImage short x shift hx hShort
    amp sumMarks patch patchT Kdet price cost δ scale line support
  let a := firstTreeInputWordFamily words
  let colour t := (label t).2 != 0
  let site t := rgBerezinCoordinateIndex T (label t).1
  let K : Matrix (Fin (Fintype.card (FirstTreeInputSlot words))) _ ℂ := fun i j =>
    (vacuumShortQuotientLine T mass (site i) (site j) : ℂ)
  let price₀ x y := vacuumShortSupportLine T mass x y
  let c := scale * (∏ v, cost v) * price^k
  have hmass (x : HexCoord) : 0 ≤ mass x := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hc : 0 ≤ c := by dsimp only [c,scale,cost,price,δ]; positivity
  by_cases hA : Nonempty (VacuumTorusTupleHistory p)
  swap
  · let noHistory : IsEmpty (VacuumTorusTupleHistory p) := not_nonempty_iff.mp hA
    simp
  obtain ⟨h₀⟩ := hA
  have hSym (x y) : price₀ x y = price₀ y x := by
    unfold price₀ vacuumShortSupportLine
    rw [add_comm]
  have hrow := vacuumShort_historyMass_le_supportProducts a colour K support price₀ hSym h₀ c hc
    (fun h => sumMarks h * Kdet)
  have hPoint (h : VacuumTorusTupleHistory p) :
      let role := firstTreeChoiceRole colour h.1.val
      let B := firstTreeRoleBlackSlot role h.1.property
      let W := firstTreeRoleWhiteSlot role h.1.property
      sumMarks h * Kdet ≤ c * ‖contractionCovarianceProduct (K.submatrix B W) h.2.2.1.val‖ := by
    as_aux_lemma =>
      intro role B W
      by_cases hh : short h
      · let i : PhysicalTorusOuterHistory (∅ : Finset (RGTorusEdgeOrbit T)) (k+1) 0 := ⟨p,h⟩
        have hImg (b w : Fin (firstTreeRoleCount role .fastBlack)) :
            HasSum (physicalVacuumNativeSiteImage S O 0 (x h (B b)) (x h (W w)))
              (C (label (B b)).1 (label (W w)).1) :=
          hImage _ _ _ _ (hx h hh (B b)).1 (hx h hh (W w)).1
        have hMassBound := physicalT3_nativeUVShortPatchMass_of_stencilMass F β ξ hT G cut S O
          weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr i P hi hproj (shift h) L Pmatch fat
          hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ
          hSpec hRest hMass hMassCap (x h) (hx h hh) (hShort h hh) hImg
        simp only [sumMarks, hh, ite_true]
        refine hMassBound.2.trans_eq ?_
        have hAmp : ‖physicalVacuumOrderSign 0 i * ∏ v, amp v‖ =
            ((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖ := by
          rw [norm_mul, norm_physicalVacuumOrderSign, norm_prod]
          simp
        change δ * (‖physicalVacuumOrderSign 0 i * ∏ v, amp v‖ * (η⁻¹ + 2*(M*price)/η^2)) *
          (∏ v, cost v) * price^k * ‖contractionCovarianceProduct (K.submatrix B W) h.2.2.1.val‖ = _
        simp only [c, scale, hAmp]
      · simp only [sumMarks, hh, ite_false, zero_mul]
        exact mul_nonneg hc (norm_nonneg _)
  have hEnds := vacuumShort_orientedEndpointWeight_le_support p mass hmass
    ⟨firstTreeRoleBlackSlot _ h₀.1.property, firstTreeRoleBlackSlot_injective _ _⟩
    ⟨firstTreeRoleWhiteSlot _ h₀.1.property, firstTreeRoleWhiteSlot_injective _ _⟩
  have h := hrow hPoint hEnds
  rw [tsum_mul_right] at h
  refine h.trans_eq ?_
  have heLine (x y : Finset _) :
      firstTreeSupportEdge line x y = ENNReal.ofReal price *
        firstTreeSupportEdge (fun x y => 2*price₀ x y) x y := by
    unfold firstTreeSupportEdge
    simp only [line, price₀, Finset.mul_sum]
  simp_rw [heLine, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum, ← mul_assoc, ← ENNReal.ofReal_pow (by dsimp [price]; positivity),
    ← ENNReal.ofReal_prod_of_nonneg (fun v _ => by dsimp [cost]; positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  have hScale₀ : 0 ≤ scale * ∏ i, cost i := by dsimp only [scale,cost,price,δ]; positivity
  rw [show c = (scale * ∏ i, cost i) * price^k from rfl, ENNReal.ofReal_mul hScale₀]

end

end TiltedIsing.Impl.RG.Packet3
