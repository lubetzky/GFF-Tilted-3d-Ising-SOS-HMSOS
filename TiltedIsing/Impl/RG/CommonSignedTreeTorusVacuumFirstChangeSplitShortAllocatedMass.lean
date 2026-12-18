-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitShortTupleMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import Mathlib.Tactic

/-! # Restore the label split and source reserve in the short tuple -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal InnerProductSpace

private theorem shortTuple_mul_prod_split_le {V : Type*} [Fintype V]
    (X F : ℝ≥0∞) (A det cost : V → Bool → ℝ≥0∞)
    (hfin : ∀ v tag, A v tag ≠ ⊤)
    (hunit : ∀ v, det v false = 1)
    (hcancel : ∀ v tag, det v tag * (A v tag / det v tag) = A v tag)
    (h : ∀ tag : V → Bool,
      X * ∏ v, det v (tag v) ≤ (∏ v, ∑ t, A v t) * ((∏ v, cost v (tag v)) * F)) :
    X ≤ (∏ v, ∑ tag, A v tag / det v tag * cost v tag) * F := by
  let S := ∏ v, ∑ t, A v t
  have hS : S ≠ ⊤ := ENNReal.prod_ne_top fun v _ => ENNReal.sum_ne_top.mpr fun tag _ => hfin v tag
  by_cases hS₀ : S = 0
  · have h₀ := h (fun _ => false)
    simp only [hunit, Finset.prod_const_one, mul_one] at h₀
    change X ≤ S * _ at h₀
    rw [hS₀,zero_mul] at h₀
    exact h₀.trans bot_le
  have hNorm (tag : V → Bool) :
      (X / S) * ∏ v, det v (tag v) ≤ (∏ v, cost v (tag v)) * F := by
    calc
      _ = (X * ∏ v, det v (tag v)) / S := by simp only [div_eq_mul_inv]; ac_rfl
      _ ≤ (S * ((∏ v, cost v (tag v)) * F)) / S := ENNReal.div_le_div_right (h tag) _
      _ = _ := by rw [mul_comm S, ENNReal.mul_div_cancel_right hS₀ hS]
  exact (ENNReal.div_mul_cancel hS₀ hS).symm.le.trans
    (ennreal_mul_prod_split_le (X / S) F A det cost hNorm hcancel)

/-- A projected identity patch has unit determinant for every quotient
kernel. Its value does not depend on the endpoint or the twist. -/
theorem vacuumFirstChange_projectPatch_thin_det (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (K : RGTorusPatchKernel T) :
    (rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L M false P hi) K).det = 1 := by
  suffices h : rgTorusPatchMatrix (vacuumFirstChange_projectPatch T L M false P hi) K = 1 by
    rw [h, Matrix.det_one]
  ext i j
  have hNone : (vacuumFirstChange_projectPatch T L M false P hi).patch i = none := by
    cases P <;> rfl
  simp [rgTorusPatchMatrix,hNone,Matrix.one_apply]

/-- Distribute the actual short tuple bound over the thin and fat
endpoint activities. The positive source reserve pays every occupied
free endpoint once. Both factorials stay outside the support products. -/
theorem physicalVacuumRegularShort_allocatedTupleMass_le_of_stencilMass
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
    (p : VacuumRegularTorusAllocatedTuple D T e owner) (L : ℕ+) (Pmatch : Dimers.PlaneHoneycombMatching)
   
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (U₀ W₀ : HexCoord → K) (hU₀ : ∀ x, ‖U₀ x‖ ≤ η/4) (hW₀ : ∀ x, ‖W₀ x‖ ≤ η/4)
    (hplane : ∀ x z, (∑ d : Fin 3, rgBerezinLiquidEdgeWeight weight d * G.twist d *
        physicalVacuumNativeSiteImage S O j (x + honeycombOffset d) z 0) =
        (if x = z then 1 else 0) + ⟪U₀ x,W₀ z⟫_ℂ)
    {M μ a : ℝ} (hM₀ : 0 ≤ M) (hμ : 0 < μ) (ha : 0 < a) (ha₁ : a ≤ 1) :
    let ref := vacuumRegularLiftReference D T hT e owner p
    let patch v tag := vacuumPlanarInputPatch L Pmatch tag (ref.endpoint v)
    let patchT v tag := vacuumFirstChange_projectPatch T L Pmatch tag (ref.endpoint v) (ref.embedded v)
    let det v tag := ‖(rgTorusPatchMatrix (patchT v tag)
      (torusEntropyPatches_actualBerezinPatchKernel T weight G.twist)).det‖
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p.val v)
    let charge v := if (p.val v).isRight then a else 1
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let mass (x : HexCoord) := firstIntegrationSpatialWeight μ x *
      ‖physicalVacuumNativeLatticeRow S.family S.member O j x‖
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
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
    (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) →
    let history (h : VacuumTorusTupleHistory p.val) : VacuumRegularAllocatedHistory D T (k := k+1) e :=
      ⟨owner,p,h⟩
    let sumMarks (h : VacuumTorusTupleHistory p.val) : ℝ :=
      let a := history h
      if a.treeLength hT (a.shortestLift hT) < vacuumTreeSystole T / 4 then
        ∑' c, ‖physicalVacuumRegularShortTreeRow D β ξ hT G cut S O r e j a (a.shortestLift hT) c‖
      else 0
    let amp v := sourceDirectionalDerivative
      (sourceAllocatedDirections owner (fun l => Pi.single (e l) 1) v)
      (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist
        (torusFirstStepProjectSources T E X) (p.val v)) 0
    let price := 4*Real.exp 4
    let cost v tag := Real.exp (3*η*((patch v tag).1 : ℝ)) *
      (1+(8*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (patch v tag).2.2.Residual)
    let scale := Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
      (η⁻¹ + 2*(M*price)/η^2)
    let line x y := ENNReal.ofReal price * (2*vacuumShortSupportLine T mass x y)
    let activity v := ∑ tag, ENNReal.ofReal (charge v * coeff v tag / det v tag * cost v tag)
    (∑' h, ENNReal.ofReal (a^(m+1) * sumMarks h)) ≤ ENNReal.ofReal scale *
      (firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p.val) activity line id /
        ((m+1).factorial : ℝ≥0∞) / ((k+1).factorial : ℝ≥0∞)) := by
  intro ref patch patchT det coeff charge C mass symbol χs hSpec hRest hf hM hImg hdet history sumMarks amp
    price cost scale line activity
  let support := torusFirstTreesInputSupport ∘ p.val
  let trees := ∑ S : {S : Finset (ForestPair (Fin (k+1))) // S ∈ wickSpanningTrees},
    ∏ l : Fin k, firstTreeSupportEdge line (support (firstTreeLabelledParent S l)) (support l.succ)
  let f : ℝ≥0∞ := ((m+1).factorial : ℝ≥0∞)⁻¹ * ((k+1).factorial : ℝ≥0∞)⁻¹
  let A v tag := charge v * coeff v tag
  let X := ENNReal.ofReal (a^(m+1) * ∑' h, sumMarks h)
  have hA (v : Fin (k+1)) (tag : Bool) : 0 ≤ A v tag := by
    unfold A coeff charge vacuumTorusEndpointSplitMass
    cases p.val v <;> cases tag <;> simp <;> positivity
  have hU (v : Fin (k+1)) : det v false = 1 := by
    unfold det patchT
    rw [vacuumFirstChange_projectPatch_thin_det, norm_one]
  have hcancel (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (det v tag) * (ENNReal.ofReal (A v tag) / ENNReal.ofReal (det v tag)) =
        ENNReal.ofReal (A v tag) := by
    by_cases hz : coeff v tag = 0
    · simp [A,hz]
    · have hd : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (hdet v tag hz).symm
      rw [mul_comm]
      exact ENNReal.div_mul_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hd)) ENNReal.ofReal_ne_top
  have hAmp : a^(m+1) * (∏ v, ‖amp v‖) ≤ ∏ v, ∑ tag, A v tag := by
    have h := physicalVacuumAllocatedAmplitude_prod_le_split_of_freeReserve Q hT cut G.twist e owner p.val p.2.2 ha ha₁
    simpa only [A, Finset.mul_sum] using h
  have hSrc : ENNReal.ofReal (a^(m+1) * ∏ v, ‖amp v‖) ≤ ∏ v, ∑ tag, ENNReal.ofReal (A v tag) := by
    apply (ENNReal.ofReal_le_ofReal hAmp).trans_eq
    rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg (fun tag _ => hA v tag))]
    simp_rw [ENNReal.ofReal_sum_of_nonneg (fun tag _ => hA _ tag)]
  have hmark₀ (h : VacuumTorusTupleHistory p.val) : 0 ≤ sumMarks h := by
    dsimp only [sumMarks]
    split
    · exact tsum_nonneg fun _ => norm_nonneg _
    · exact le_rfl
  have hBound (tag : Fin (k+1) → Bool) :
      X * ∏ v, ENNReal.ofReal (det v (tag v)) ≤
        (∏ v, ∑ t, ENNReal.ofReal (A v t)) *
          ((∏ v, ENNReal.ofReal (cost v (tag v))) * (ENNReal.ofReal scale * (f*trees))) := by
    have hs := physicalVacuumRegularShort_tupleMass_mul_patch_le_of_stencilMass D β ξ hT G cut S O
      weight d hd hangle hchart hscale hO hinside hcut hsep r hr e j owner p L Pmatch tag
      hy₀ hy₁ hy₂ hη hA₀ hA₀η U₀ W₀ hU₀ hW₀ hplane hM₀ hμ hSpec hRest hf hM hImg
    have hmass₀ : 0 ≤ (∑' h, sumMarks h) := tsum_nonneg hmark₀
    have hs₀ : 0 ≤ scale := by dsimp only [scale,price]; positivity
    have hm₀ : 0 ≤ ((m+1).factorial : ℝ)⁻¹ := by positivity
    have hpref : 0 ≤ ((m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ := by positivity
    have hScale :
        ENNReal.ofReal (Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (((m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) *
            (η⁻¹ + 2*(M*price)/η^2)) = ENNReal.ofReal scale * f * ENNReal.ofReal (∏ v, ‖amp v‖) := by
      have he : Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
          (((m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) *
          (η⁻¹ + 2*(M*price)/η^2) =
          scale * (((m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹) * ∏ v, ‖amp v‖ := by
        unfold scale
        ac_rfl
      rw [he, ENNReal.ofReal_mul (mul_nonneg hs₀ hpref), ENNReal.ofReal_mul hs₀]
      have hf' : ENNReal.ofReal (((m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹) = f := by
        unfold f
        rw [ENNReal.ofReal_mul hm₀,
          ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (m+1).factorial),
          ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (k+1).factorial)]
        simp only [ENNReal.ofReal_natCast]
      rw [hf']
    change ENNReal.ofReal ((∑' h, sumMarks h) * ∏ v, det v (tag v)) ≤
      ENNReal.ofReal (Real.exp (-μ * Real.sqrt (3 * vacuumTreeSystole T / 4)) *
        (((m+1).factorial : ℝ)⁻¹ * ((k+1).factorial : ℝ)⁻¹ * ∏ v, ‖amp v‖) *
        (η⁻¹ + 2*(M*price)/η^2)) * (∏ v, ENNReal.ofReal (cost v (tag v))) * trees at hs
    have hscaled := mul_le_mul_of_nonneg_left hs (show (0 : ℝ≥0∞) ≤ ENNReal.ofReal (a^(m+1)) from bot_le)
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg ha.le _) hmass₀)]
    rw [← ENNReal.ofReal_mul (pow_nonneg ha.le _), ← mul_assoc] at hscaled
    refine hscaled.trans ?_
    rw [hScale]
    calc
      _ = ENNReal.ofReal (a^(m+1) * ∏ v, ‖amp v‖) *
          ((∏ v, ENNReal.ofReal (cost v (tag v))) * (ENNReal.ofReal scale * (f*trees))) := by
        rw [ENNReal.ofReal_mul (pow_nonneg ha.le _)]
        ac_rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right hSrc bot_le
  have hX := shortTuple_mul_prod_split_le X (ENNReal.ofReal scale * (f*trees))
    (fun v tag => ENNReal.ofReal (A v tag)) (fun v tag => ENNReal.ofReal (det v tag))
    (fun v tag => ENNReal.ofReal (cost v tag)) (fun _ _ => ENNReal.ofReal_ne_top)
    (fun v => by rw [hU, ENNReal.ofReal_one]) hcancel hBound
  have hact (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (A v tag) / ENNReal.ofReal (det v tag) * ENNReal.ofReal (cost v tag) =
      ENNReal.ofReal (charge v * coeff v tag / det v tag * cost v tag) := by
    by_cases hd : det v tag = 0
    · have he : coeff v tag = 0 := by by_contra hc; exact hdet v tag hc hd
      simp [A,he,hd]
    · have hd' : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
      rw [← ENNReal.ofReal_div_of_pos hd', ← ENNReal.ofReal_mul (div_nonneg (hA _ _) hd'.le)]
  simp_rw [hact] at hX
  have hsum : (∑' h, ENNReal.ofReal (a^(m+1) * sumMarks h)) = X := by
    unfold X
    rw [← tsum_mul_left]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun h => mul_nonneg (pow_nonneg ha.le _) (hmark₀ h))
      Summable.of_finite).symm
  change X ≤ (∏ v, activity v) * (ENNReal.ofReal scale * (f*trees)) at hX
  have htree : firstTreePatternTupleWeight support activity line id = (∏ v, activity v) * trees := by
    unfold firstTreePatternTupleWeight trees firstTreePatternUnrootedTerm
    rw [Finset.mul_sum]
    rfl
  rw [hsum, htree]
  exact hX.trans_eq (by unfold f; simp only [div_eq_mul_inv]; ac_rfl)

end TiltedIsing.Impl.RG.Packet3

