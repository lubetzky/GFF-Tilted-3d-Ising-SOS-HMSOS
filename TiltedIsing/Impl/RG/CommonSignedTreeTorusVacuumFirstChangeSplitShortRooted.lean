-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortAllocatedMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusRooted
import Mathlib.Tactic

/-! # Root the actual regular short rows at the first labelled source -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

/-- The short slice of the split index retains the regular tuple,
the compatible history, and the first selected-line or residual mark. -/
abbrev PhysicalVacuumRegularShortIndex
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ D.tori)
    {E : Finset CoefficientRgEdge} {m k : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) :=
  Σ p : VacuumRegularTorusAllocatedTuple D T e owner,
    Σ h : {h : VacuumTorusTupleHistory p.val //
        let a : VacuumRegularAllocatedHistory D T (k := k+1) e := ⟨owner,p,h⟩
        a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4},
      VacuumRegularAllocatedHistory.Change (k := k) (m := m)
        (⟨owner,p,h.val⟩ : VacuumRegularAllocatedHistory D T (k := k+1) e)

/-- At a fixed connected order and source allocation the actual short
rows have a rooted mass bound. Their projected patch costs are charged
to the endpoint activity, and the marked nonprincipal images pay the
common winding rate. -/
theorem physicalVacuumTreeSplit_short_allocated_mass_of_stencil_and_rootCaps
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {hβ : β ∈ D.betaRange} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData)
    (weight : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ weight / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart weight)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus weight‖ ‖liquidRootMinus weight‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff weight d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus weight - liquidRootMinus weight‖)
    (r : ℝ) (hr : r ≠ 0)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (j : Fin 2) (owner : Fin (m+1) → Fin (k+1))
    (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)

    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ a v : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) (ha : 0 < a) (ha₁ : a ≤ 1)
    (hv : 0 < v) (Pline dmass : ℝ≥0∞) :
    let U := VacuumRegularTorusAllocatedTuple D T e owner
    let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let mass (x : HexCoord) := firstIntegrationSpatialWeight μ x * ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    let price := 4*Real.exp 4
    let line x y := ENNReal.ofReal price * (2*vacuumShortSupportLine T mass x y)
    let patch (p : U) v tag := vacuumPlanarInputPatch L Pmatch tag ((vacuumRegularLiftReference D T hT e owner p).endpoint v)
    let det (p : U) v tag :=
      let R := vacuumRegularLiftReference D T hT e owner p
      ‖(rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L Pmatch tag (R.endpoint v) (R.embedded v))
        (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let coeff (p : U) v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p.val v)
    let cost (p : U) v tag := Real.exp (3*η*((patch p v tag).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch p v tag).2.2.Residual)
    let charge (p : U) v := if (p.val v).isRight then a else 1
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    Summable mass → (∑' x, mass x) ≤ M →
    (∀ (i k : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (x z : HexCoord),
      (x : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T i →
      (z : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T k →
      HasSum (physicalVacuumNativeSiteImage S O j x z) (C i k)) →
    (∀ p v tag, coeff p v tag ≠ 0 → det p v tag ≠ 0) →
    ∀ activity : TorusFirstTreesInput T J → ℝ≥0∞,
    (∀ p v, (∑ tag, ENNReal.ofReal (charge p v * coeff p v tag / det p v tag * cost p v tag)) ≤
      activity (p.val v)) →
    (∀ x, (∑' y, line x y) ≤ Pline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      activity p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ dmass) →
    4 * (Pline * dmass / ENNReal.ofReal v) ≤ 1/4 →
    let I := PhysicalVacuumRegularShortIndex D hT e owner
    let row (z : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r e
      (.short j ⟨owner,z.1,z.2.1.val⟩ z.2.1.property z.2.2)
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (η⁻¹+2*(M*price)/η^2)
    (∑' z, ENNReal.ofReal ‖row z‖) ≤ ENNReal.ofReal (scale / a^(m+1)) *
      (dmass * (1/4)^k / ((m+1).factorial : ℝ≥0∞)) := by
  intro U J C mass symbol χs price line patch det coeff cost charge hSpec hrest hf hM hImg hdet
    activity hdom hline hActivity hbranch I row scale
  let rootEdge := rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e 0).val)
  let x₀ := rootEdge.1.val
  let sct := ENNReal.ofReal (scale / a^(m+1))
  have hs₀ : 0 ≤ scale := by dsimp only [scale,price]; positivity
  have ha₀ : 0 < a^(m+1) := pow_pos ha _
  let W (p : U) := firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p.val)
    (activity ∘ p.val) line id / ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞)
  have hMass p : (∑' z, ENNReal.ofReal ‖row ⟨p,z⟩‖) ≤ sct * W p := by
    let hReg (h : VacuumTorusTupleHistory p.val) : VacuumRegularAllocatedHistory D T (k := k+1) e := ⟨owner,p,h⟩
    let short (h : VacuumTorusTupleHistory p.val) :=
      (hReg h).treeLength hT ((hReg h).shortestLift hT) < vacuumTreeSystole T / 4
    let f (h : VacuumTorusTupleHistory p.val) :=
      if short h then
        ∑' c, ‖physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j (hReg h) ((hReg h).shortestLift hT) c‖
      else 0
    have hTuple := physicalVacuumRegularShort_allocatedTupleMass_le_of_stencilMass D β ξ Q hT G cut S O
      weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j owner p L Pmatch hy₀ hy₁ hy₂
      hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ ha ha₁ hSpec hrest hf hM hImg (hdet p)
    let act v := ∑ tag, ENNReal.ofReal (charge p v * coeff p v tag / det p v tag * cost p v tag)
    have hdomW : firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p.val) act line id ≤
        firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p.val) (activity ∘ p.val) line id := by
      unfold firstTreePatternTupleWeight firstTreePatternUnrootedTerm
      apply Finset.sum_le_sum
      intro t _
      apply mul_le_mul_of_nonneg_right _ bot_le
      exact Finset.prod_le_prod fun v _ => hdom p v
    have hS : (∑' h : VacuumTorusTupleHistory p.val, ENNReal.ofReal (a^(m+1) * f h)) ≤
        ENNReal.ofReal scale * W p := by
      apply hTuple.trans
      unfold W
      exact mul_le_mul_of_nonneg_left
        (calc
          _ ≤ firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p.val)
              (activity ∘ p.val) line id / ((m+1).factorial : ℝ≥0∞) /
                ((k+1).factorial : ℝ≥0∞) := ENNReal.div_le_div_right
                  (ENNReal.div_le_div_right hdomW _) _
          _ = _ := by simp only [div_eq_mul_inv]; ac_rfl) bot_le
    have hlongLeft (h : {h // short h}) :
        ∑' c, ENNReal.ofReal ‖row ⟨p,h,c⟩‖ = ENNReal.ofReal (f h.val) := by
      let z := hReg h.val
      let u := z.shortestLift hT
      let urow := physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j z u
      have hnorm (c : z.Change) : ‖row ⟨p,h,c⟩‖ = ‖urow c‖ := by
        let sign : ℂ := if j = 1 then 1 else -1
        have hsign : ‖sign‖ = 1 := by unfold sign; split <;> simp
        change ‖sign * urow c‖ = _
        rw [norm_mul,hsign,one_mul]
      have hsum : Summable (fun c => ‖urow c‖) := by
        let i := z.outer
        let word := physicalTorusOuterWords i.1
        let slots := firstTreeInputSlotLabel word
        let role := firstTreeChoiceRole (fun l => (slots l).2 != 0) i.2.1.val
        let f := firstTreeOccurrenceRelabel (firstTreeInputWordFamily word)
          (firstTreeBalancedRoleEnum role i.2.1.property)
        let bs := firstTreeRoleBlackSlot role i.2.1.property
        let ws := firstTreeRoleWhiteSlot role i.2.1.property
        let R := vacuumRegularLiftReference D T hT e owner p
        let x := vacuumRegularReferenceSlot z R
        have hx (l : Fin (Fintype.card (FirstTreeInputSlot word))) :
            ((x l + (u.val.1 ((firstTreeInputSlotEnum word) l).1).val : HexCoord) :
              HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (slots l).1 :=
          (((physicalVacuumHistory_exists_translatableSlotLift (fun _ => 1)
            i R.endpoint R.embedded R.projects).choose_spec u.val.1).1 l).1
        exact (physicalVacuumRegularShortTreeRow_mass_le_of_patchCaps D β ξ hT G cut S O r e j
          z u h.property hμ.le (P₀ := 0) (Gl := 0) (Gr := 0) le_rfl le_rfl le_rfl
          hf (fun b w => hImg _ _ _ _ (hx (bs b)) (hx (ws w))) (by simp) (by simp)).1
      change (∑' c : z.Change, ENNReal.ofReal ‖row ⟨p,h,c⟩‖) =
        ENNReal.ofReal (f h.val)
      rw [show f h.val = (∑' c, ‖urow c‖) from ite_eq_left h.property]
      simp_rw [hnorm]
      exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hsum).symm
    have hsum :
        (∑' z, ENNReal.ofReal ‖row ⟨p,z⟩‖) ≤
          ∑' h : VacuumTorusTupleHistory p.val, ENNReal.ofReal (f h) := by
      rw [ENNReal.tsum_sigma']
      simp_rw [hlongLeft]
      exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun h => ENNReal.ofReal (f h))
    have hsMul := ENNReal.div_le_div_right hS (ENNReal.ofReal (a^(m+1)))
    have haEN : ENNReal.ofReal (a^(m+1)) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr ha₀)
    simp_rw [ENNReal.ofReal_mul ha₀.le, ENNReal.tsum_mul_left] at hsMul
    rw [mul_comm (ENNReal.ofReal (a^(m+1))), ENNReal.mul_div_cancel_right haEN ENNReal.ofReal_ne_top] at hsMul
    refine hsum.trans (hsMul.trans_eq ?_)
    unfold sct
    rw [ENNReal.ofReal_div_of_pos ha₀]
    simp only [div_eq_mul_inv]
    ac_rfl
  have hx (p : U) : x₀ ∈ torusFirstTreesInputSupport (p.val (owner 0)) :=
    torusFirstTreesInputSupport_mem_of_sourceOrbit _ rootEdge (p.property.2.1 0)
  let rooted (p : Fin (k+1) → TorusFirstTreesInput T J) :=
    firstTreePatternTupleWeight torusFirstTreesInputSupport activity line p /
      ((k+1).factorial : ℝ≥0∞) * (if x₀ ∈ torusFirstTreesInputSupport (p (owner 0)) then 1 else 0)
  have hdomRoot (p : U) : W p = rooted p.val / ((m+1).factorial : ℝ≥0∞) := by
    simp only [rooted, W, if_pos (hx p), mul_one]
    rfl
  rw [ENNReal.tsum_sigma']
  calc
    _ ≤ ∑' p : U, sct * W p := ENNReal.tsum_le_tsum hMass
    _ ≤ sct * ∑' p : Fin (k+1) → TorusFirstTreesInput T J,
        rooted p / ((m+1).factorial : ℝ≥0∞) := by
      rw [ENNReal.tsum_mul_left]
      apply mul_le_mul_of_nonneg_left _ bot_le
      simp_rw [hdomRoot]
      exact ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
        (fun p => rooted p / ((m+1).factorial : ℝ≥0∞))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      have hsym (x y) : line x y = line y x := by
        unfold line vacuumShortSupportLine
        rw [add_comm]
      simp only [div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right]
      apply mul_le_mul_of_nonneg_right _ bot_le
      refine (vacuumTreeSplit_fixedOwner_rootedOrder_le k (owner 0) torusFirstTreesInputSupport
        activity line hsym v hv Pline dmass hline hActivity x₀).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left' hbranch k) bot_le

end TiltedIsing.Impl.RG.Packet3

