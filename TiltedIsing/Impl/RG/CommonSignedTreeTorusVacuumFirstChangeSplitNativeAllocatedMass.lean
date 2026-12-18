-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitNativeWeightedTuple
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitExceptionalCutoffs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusEndpointSplit
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumTupleBound
import Mathlib.Tactic

/-! # Allocated cutoff rows with their actual native patch -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Matrix Transfer
open scoped ENNReal Classical

/-- Charge the full native patch against the corresponding thin or fat
coefficient, and keep the free-source reserve and both actual factorials.
The selected lines use shortest torus displacements. -/
theorem physicalVacuumNativeTorus_allocatedTupleMass_of_stencilMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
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
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1))
    (p : Fin (k+1) → TorusFirstTreesInput T (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)))
    (hi : VacuumTorusAllocationIncident e owner p) (j : Fin 2) (α : ℝ)
    (chart : ∀ v : Fin (k+1), Bool → TorusFirstTreesInputChart (torusFirstTreesInputPattern (p v)))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4)
    {M a : ℝ} (hM₀ : 0 ≤ M) (ha : 0 < a) (ha₁ : a ≤ 1) (σ : ℝ) :
    let words := physicalTorusOuterWords p
    let slots := firstTreeInputWordFamily words
    let label := firstTreeInputSlotLabel words
    let colour t := (label t).2 != 0
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites j
    let q t := rgBerezinCoordinateIndex T (label t).1
    let d t v := torusFirstStepModeCoordinates (q t).out - torusFirstStepModeCoordinates (q v).out
    let w t v := firstIntegrationSpatialWeight α (d t v +
      (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) (d t v)).val)
    let det v tag := ‖((chart v tag).patchMatrix weight G.twist).det‖
    let cost v tag := Real.exp (η * ((chart v tag).n : ℝ)) *
      (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(Fintype.card (chart v tag).selected.Residual)
    let coeff v tag := vacuumTorusEndpointSplitMass Q hT cut.cutoff.weights G.twist tag (p v)
    let charge v := if (p v).isRight then a else 1
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O j
    let χs := AddChar (HexCoord ⧸ torusFirstStepModePeriodLattice T) ℂ
    (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    ((Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℝ)⁻¹ *
      ∑ χ : χs, ‖(fun k => kasteleynSymbol weight k * symbol k - 1)
        (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ A₀ →
    (∀ v tag, coeff v tag ≠ 0 → det v tag ≠ 0) →
    let activity v := ENNReal.ofReal (Real.exp (σ * vacuumTorusInputSize (p v))) *
      ∑ tag, ENNReal.ofReal (charge v * coeff v tag / det v tag * cost v tag)
    let line x y := ENNReal.ofReal (4*Real.exp 4) * (2*vacuumTorusSelectedSupportLine T α C x y)
    let row (h : VacuumTorusTupleHistory p) :=
      physicalVacuumAllocatedCutoffRow D β ξ hT cut G.twist C e ⟨p,h⟩ owner
    (∑' h : VacuumTorusTupleHistory p, ENNReal.ofReal
      ((∏ v, Real.exp (σ * vacuumTorusInputSize (p v))) *
        vacuumCoordinateLineWeight slots colour w h *
        ‖((a^(m+1) : ℝ) : ℂ) * row h‖)) ≤
      firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p) activity line id /
        ((k+1).factorial : ℝ≥0∞) / ((m+1).factorial : ℝ≥0∞) := by
  classical
  intro words slots label colour C q d w det cost coeff charge symbol χs hSpec hmass hdet activity line row
  let K := C.submatrix (Prod.fst ∘ label) (Prod.fst ∘ label)
  let ell := vacuumCoordinateLineWeight slots colour w
  let entry (i : VacuumTorusTupleHistory p) :=
    torusFirstStepBBFCoordinateEntry K slots colour id id (fun _ => 0) ∅ i
  let mass := ∑' i, ell i * ‖entry i‖
  let support v := torusFirstTreesInputSupport (p v)
  let trees (line' : _ → _ → ℝ≥0∞) := ∑ t : {t : Finset (ForestPair (Fin (k+1))) // t ∈ wickSpanningTrees},
    ∏ b : Fin k, firstTreeSupportEdge line'
      (support (firstTreeLabelledParent t b)) (support b.succ)
  let price := ENNReal.ofReal (4*Real.exp 4)
  let base x y := 2 * vacuumTorusSelectedSupportLine T α C x y
  let size v := Real.exp (σ * vacuumTorusInputSize (p v))
  let amp v := sourceDirectionalDerivative (sourceAllocatedDirections owner (fun l => Pi.single (e l) 1) v)
    (fun X => physicalTorusOuterAmplitude D β ξ hT cut G.twist (torusFirstStepProjectSources T E X) (p v)) 0
  let A v tag := size v * (charge v * coeff v tag)
  have hell (i : VacuumTorusTupleHistory p) : 0 ≤ ell i := by
    unfold ell vacuumCoordinateLineWeight
    exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
  have hmass₀ : 0 ≤ mass := tsum_nonneg fun i => mul_nonneg (hell i) (norm_nonneg _)
  have hcoeff v tag : 0 ≤ coeff v tag := by
    unfold coeff vacuumTorusEndpointSplitMass
    cases p v <;> split <;> positivity
  have hcharge v : 0 ≤ charge v := by unfold charge; split <;> positivity
  have hA v tag : 0 ≤ A v tag := mul_nonneg (Real.exp_nonneg _) (mul_nonneg (hcharge v) (hcoeff v tag))
  have hcost v tag : 0 ≤ cost v tag := by unfold cost; positivity
  have htrees : trees line = price^k * trees base := by
    have he (U V) : firstTreeSupportEdge line U V = price * firstTreeSupportEdge base U V := by
      unfold firstTreeSupportEdge
      simp only [line, price, base, Finset.mul_sum]
    unfold trees
    simp_rw [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  have htree (tag : Fin (k+1) → Bool) :
      ENNReal.ofReal mass * (∏ v, ENNReal.ofReal (det v (tag v))) ≤
      (∏ v, ENNReal.ofReal (cost v (tag v))) * trees line := by
    have h := physicalVacuumNativeTorusWeightedTuple_mul_patch_le_of_stencilMass G cut S O
      weight d₀ hd hangle hchart hscale hO hinside hcut hsep r hr p j α (fun v => chart v (tag v))
      hy₀ hy₁ hy₂ hη hA₀ hA₀η hM₀ hSpec hmass
    have hg : Real.exp (η * ∑ v, ((chart v (tag v)).n : ℝ)) *
        (1+(4*(1+Real.sqrt M)/η)*(3*Real.sqrt M))^(∑ v, Fintype.card (chart v (tag v)).selected.Residual) =
        ∏ v, cost v (tag v) := by
      rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun v _ => norm_nonneg _), ← ENNReal.ofReal_mul hmass₀,
      ← ENNReal.ofReal_prod_of_nonneg (fun v _ => hcost v (tag v)), htrees, ← mul_assoc,
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 4*Real.exp 4),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun v _ => hcost v (tag v)), ← hg]
    exact h
  have hcancel (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (det v tag) * (ENNReal.ofReal (A v tag) / ENNReal.ofReal (det v tag)) =
        ENNReal.ofReal (A v tag) := by
    by_cases hz : coeff v tag = 0
    · simp [A,hz]
    · have hd : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (hdet v tag hz).symm
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul hd.le,
        mul_div_cancel₀ (A v tag) hd.ne']
  have hprod := ennreal_mul_prod_split_le (ENNReal.ofReal mass) (trees line)
    (fun v tag => ENNReal.ofReal (A v tag)) (fun v tag => ENNReal.ofReal (det v tag))
    (fun v tag => ENNReal.ofReal (cost v tag)) htree hcancel
  have hactivity (v : Fin (k+1)) (tag : Bool) :
      ENNReal.ofReal (A v tag) / ENNReal.ofReal (det v tag) * ENNReal.ofReal (cost v tag) =
        ENNReal.ofReal (size v) * ENNReal.ofReal (charge v * coeff v tag / det v tag * cost v tag) := by
    by_cases hz : det v tag = 0
    · have hc : coeff v tag = 0 := by by_contra hh; exact hdet v tag hh hz
      simp [A, hc, hz]
    · have hd : 0 < det v tag := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      rw [← ENNReal.ofReal_div_of_pos hd, ← ENNReal.ofReal_mul (div_nonneg (hA v tag) hd.le),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      congr 1
      unfold A
      ring
  simp_rw [hactivity, ← Finset.mul_sum] at hprod
  have hamps : a ^ (m+1) * (∏ v, ‖amp v‖) ≤ ∏ v, charge v * ∑ tag, coeff v tag :=
    physicalVacuumAllocatedAmplitude_prod_le_split_of_freeReserve Q hT cut G.twist e owner p hi ha ha₁
  have hamps' : (∏ v, size v) * (a ^ (m+1) * (∏ v, ‖amp v‖)) ≤ ∏ v, ∑ tag, A v tag := by
    apply (mul_le_mul_of_nonneg_left hamps (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _)).trans_eq
    rw [← Finset.prod_mul_distrib]
    simp only [A, size, ← Finset.mul_sum]
  let pref := (((m+1).factorial : ℝ)⁻¹ * (((k+1).factorial : ℝ)⁻¹))
  let ampMass := (∏ v, size v) * (a ^ (m+1) * (∏ v, ‖amp v‖))
  have hnorm (i : VacuumTorusTupleHistory p) :
      (∏ v, size v) * ell i *
        ‖((a^(m+1) : ℝ) : ℂ) * row i‖ =
        (ampMass * pref) * (ell i * ‖entry i‖) := by
    change (∏ v, size v) * ell i *
      ‖((a ^ (m+1) : ℝ) : ℂ) * ((((m+1).factorial : ℕ) : ℂ)⁻¹ *
      ((((k+1).factorial : ℕ) : ℂ)⁻¹) * entry i * (∏ v, amp v))‖ = _
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ha.le _),
      norm_inv, Complex.norm_natCast, norm_prod, pref, ampMass]
    ring
  have hampMass : 0 ≤ ampMass := by unfold ampMass; positivity
  have hpref : 0 ≤ pref := by unfold pref; positivity
  change (∑' i : VacuumTorusTupleHistory p, ENNReal.ofReal
    ((∏ v, size v) * ell i *
      ‖((a^(m+1) : ℝ) : ℂ) * row i‖)) ≤ _
  simp_rw [hnorm, ENNReal.ofReal_mul (mul_nonneg hampMass hpref), ENNReal.tsum_mul_left]
  have hsum : (∑' i : VacuumTorusTupleHistory p, ENNReal.ofReal (ell i * ‖entry i‖)) = ENNReal.ofReal mass := by
    have hm' : mass = ∑ i : VacuumTorusTupleHistory p, ell i * ‖entry i‖ := tsum_fintype _
    rw [hm', tsum_fintype, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hell i) (norm_nonneg _))]
  rw [hsum]
  have hfac : ENNReal.ofReal pref =
      ((k+1).factorial : ℝ≥0∞)⁻¹ * ((m+1).factorial : ℝ≥0∞)⁻¹ := by
    unfold pref
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (m+1).factorial),
      ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (k+1).factorial)]
    simp only [ENNReal.ofReal_natCast, mul_comm]
  have hweight : (∏ v, activity v) * trees line =
      firstTreePatternTupleWeight (torusFirstTreesInputSupport ∘ p) activity line id := by
    unfold trees firstTreePatternTupleWeight firstTreePatternUnrootedTerm
    rw [Finset.mul_sum]
    rfl
  rw [ENNReal.ofReal_mul hampMass, hfac, ← hweight]
  simp only [div_eq_mul_inv]
  calc
    _ = (ENNReal.ofReal mass * ENNReal.ofReal ampMass) *
        (((k+1).factorial : ℝ≥0∞)⁻¹ * ((m+1).factorial : ℝ≥0∞)⁻¹) := by ac_rfl
    _ ≤ _ := by
      rw [mul_assoc ((∏ v, activity v) * trees line)]
      apply mul_le_mul_of_nonneg_right _ bot_le
      apply (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hamps') bot_le).trans
      rw [ENNReal.ofReal_prod_of_nonneg (fun v _ => Finset.sum_nonneg fun tag _ => hA v tag)]
      simp_rw [ENNReal.ofReal_sum_of_nonneg (fun tag _ => hA _ tag)]
      exact hprod

end TiltedIsing.Impl.RG.Packet3

