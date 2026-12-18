-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVRootedTupleHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitSelectedLineWeight
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple
import Mathlib.Tactic

/-! # Absolute native UV tuple mass with one marked outgoing occurrence -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

namespace UVNativeTupleHistory

variable {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)} {k : ℕ}
  {P : Fin (k+1) → TorusFirstTreesInput T J}

/-- Spend the spatial reserve only on the original selected native lines. -/
@[expose] noncomputable def selectedReserve (α : ℝ) (h : UVNativeTupleHistory P) : ℝ :=
  let word := physicalTorusOuterWords P
  let label := firstTreeInputSlotLabel word
  let x t := torusFirstStepModeCoordinates (rgBerezinCoordinateIndex T (label t).1).out
  let weight t u := firstIntegrationSpatialWeight α (x t - x u +
    (vacuumTreeShortestShift Γ[T] (x t - x u)).val)
  physicalFieldCoordinateLineWeight (firstTreeInputWordFamily word)
    (fun t => (label t).2 != 0) weight (h.assign (n := 1) (fun _ => 0)).2

private theorem selectedReserve_nonneg (α : ℝ) (h : UVNativeTupleHistory P) :
    0 ≤ h.selectedReserve α := by
  unfold selectedReserve physicalFieldCoordinateLineWeight
  exact Finset.prod_nonneg fun _ _ => Real.exp_nonneg _

private theorem selectedMass_eq (α : ℝ) (h : UVNativeTupleHistory P)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ) :
    let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
    let role := firstTreeChoiceRole (fun t => (label t).2 != 0) h.1.val
    let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
    let w := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
    h.selectedMass α C = ENNReal.ofReal
      (h.selectedReserve α * ‖contractionCovarianceProduct (C.submatrix b w) h.2.2.val‖) := by
  intro label role b w
  let x t := torusFirstStepModeCoordinates (rgBerezinCoordinateIndex T (label t).1).out
  let weight t u := firstIntegrationSpatialWeight α (x t - x u +
    (vacuumTreeShortestShift Γ[T] (x t - x u)).val)
  have he := norm_selectedLines_mul_weights h.2.2.val (C.submatrix b w)
    (fun i j => weight (firstTreeRoleBlackSlot role h.1.property i)
      (firstTreeRoleWhiteSlot role h.1.property j)) (fun _ _ => Real.exp_nonneg _)
  let L : Matrix (Fin (firstTreeRoleCount role .fastBlack)) _ ℂ := fun i j =>
    (weight (firstTreeRoleBlackSlot role h.1.property i)
      (firstTreeRoleWhiteSlot role h.1.property j) : ℂ) * (C.submatrix b w) i j
  change ‖contractionCovarianceProduct L h.2.2.val‖ₑ = _
  rw [← ofReal_norm]
  exact congrArg ENNReal.ofReal he.symm

end UVNativeTupleHistory

private theorem bbfProduct_eq_zero_of_endpoint {s a b c : ℂ} (ha : a = 0) :
    s * a * b * c = 0 := by simp only [ha, mul_zero, zero_mul]

private theorem physicalT3_uvNativeBBF_eq_zero_of_freeOwner
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (C : Matrix (Fin (Fintype.card Q[T])) (Fin (Fintype.card Q[T])) ℂ)
    {E : Finset CoefficientRgEdge} {k n : ℕ}
    (H : PhysicalTorusOuterHistory J[T,E] k n) (i : Fin k) (hi : (H.1 i).isLeft = false) :
    physicalT3OuterAllocatedBBFFactor D β ξ hT cut y C (Fin.elim0 : Fin 0 → E) H Fin.elim0 = 0 := by
  have hAmp : physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E 0)
      (H.1 i) = 0 := by
    cases he : H.1 i with
    | inl p => simp [he] at hi
    | inr p =>
      simp [physicalTorusOuterAmplitude, torusFirstStepProjectSources,
        torusFirstTreesInputSourceFactor]
  let endpoint (j : Fin k) :=
    physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E 0) (H.1 j)
  have hprod : (∏ j, endpoint j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) hAmp
  unfold physicalT3OuterAllocatedBBFFactor outerBBFProduct
  simp only [sourceAllocatedDirections, List.ofFn_zero, List.filterMap_nil, sourceDirectionalDerivative]
  exact bbfProduct_eq_zero_of_endpoint hprod

/-- Sum individual native lower BBF rows at one chosen emitted occurrence.
The original positions, full patch residuals and logarithmic factorial are kept.
The incident activity may carry an additional reserve for each primitive. -/
theorem physicalT3_uvNativeTuple_pinnedHistoryMass_le_of_patchStencil
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights) (d : ℝ) (hd : 0 < d)
    (hangle : d ≤ liquidRootAngle₁ w / 4)
    (hchart : S.family.source.chart = kasteleynFamilyChart w)
    (hscale : firstStepFamilyMovingSupportConstant S.family.source * S.family.s₀.val ≤ d)
    (hO : S2PhysicalChart S.family S.member O)
    (hinside : d + max ‖liquidRootPlus w‖ ‖liquidRootMinus w‖ < Real.pi)
    (hcut : cut.cutoff = firstParametersCutoff w d hd hangle)
    (hsep : 6*d < ‖liquidRootPlus w - liquidRootMinus w‖)
    (r : ℝ) (hr : r ≠ 0)
    (E : Finset CoefficientRgEdge)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M)
    {t α v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (Gline δ : ℝ≥0∞)
    (extra : TorusFirstTreesInput T J[T,E] → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞) :
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let symbol := physicalTorusUVNativeFastSymbol (sourceFastSetup S.family S.member) O 0
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    (Fintype.card Q[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol (torusFirstStepActualModeMomentum G.twist χ)‖) ≤ M →
    (Fintype.card Q[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol (torusFirstStepActualModeMomentum G.twist χ) - 1‖) ≤ A₀ →
    (∀ p tag, vacuumTorusEndpointSplitMass Q hT w G.twist tag p ≠ 0 →
      ‖((chart p tag).patchMatrix w G.twist).det‖ ≠ 0) →
    let K := 4 * Real.exp 4
    let A (p : TorusFirstTreesInput T J[T,E]) := if p.isLeft then
      ENNReal.ofReal (Real.exp ((t*K) * (physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length)) *
        (extra p * ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p))
      else 0
    let line x y := ENNReal.ofReal K * (2 * vacuumTorusSelectedSupportLine T α C x y)
    (∀ x, (∑' y, line x y) ≤ Gline) →
    (∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) →
    let H (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) :=
      {h : UVNativeTupleHistory P // 0 < h.degree}
    ∀ slot : ∀ k P, (h : H k P) → Fin h.val.degree,
      (∑' k : ℕ, (∑' P : Fin (k+1) → TorusFirstTreesInput T J[T,E], ∑' h : H k P,
        ((∏ i, extra (P i)) *
          (ENNReal.ofReal (t^h.val.degree) * ENNReal.ofReal (h.val.selectedReserve α)) *
          ‖physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
            (h.val.assign (n := 1) (fun _ => 0)) Fin.elim0‖ₑ) *
          leg (h.val.emitter (slot k P h)).2)) ≤
        (δ / (1-4*(Gline*δ/ENNReal.ofReal v))) * ∑' x, leg x := by
  intro C symbol χs hSpec hStencil hdet K A line hrow hactivity H slot
  let activity (p : TorusFirstTreesInput T J[T,E]) := if p.isLeft then
    extra p * ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart p) else 0
  let bb (k : ℕ) (P : Fin (k+1) → TorusFirstTreesInput T J[T,E]) (h : UVNativeTupleHistory P) :=
    physicalT3OuterAllocatedBBFFactor D β ξ hT cut G.twist C (Fin.elim0 : Fin 0 → E)
      (h.assign (n := 1) (fun _ => 0)) Fin.elim0
  let row k P (h : UVNativeTupleHistory P) :=
    ((k+1).factorial : ℝ≥0∞) * (∏ i, extra (P i)) *
      ENNReal.ofReal (h.selectedReserve α) * ‖bb k P h‖ₑ
  have hK : 1 ≤ K := by dsimp only [K]; linarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 4)]
  have hbound k P (h : UVNativeTupleHistory P) : row k P h ≤
      h.selectedMass α C * (ENNReal.ofReal (K^(h.degree/2 + k)) * ∏ i, activity (P i)) := by
    by_cases hp : ∀ i, (P i).isLeft = true
    · have hAct i : activity (P i) =
          extra (P i) * ENNReal.ofReal (uvUnaryTorusPatchActivity Q hT w G.twist η M chart (P i)) :=
        ite_eq_left (hp i)
      have hb := physicalT3_uvNativeTuple_BBF_norm_le_of_patchStencil Q hT G cut S O w d hd
        hangle hchart hscale hO hinside hcut hsep r hr (h.assign (n := 1) (fun _ => 0)) chart
        hy₀ hy₁ hy₂ hη hA₀ hA₀η hM hSpec hStencil hdet
      let label := firstTreeInputSlotLabel (physicalTorusOuterWords P)
      let role := firstTreeChoiceRole (fun t => (label t).2 != 0) h.1.val
      let b := Prod.fst ∘ label ∘ firstTreeRoleBlackSlot role h.1.property
      let w' := Prod.fst ∘ label ∘ firstTreeRoleWhiteSlot role h.1.property
      let l := ‖contractionCovarianceProduct (C.submatrix b w') h.2.2.val‖
      let cost i := uvUnaryTorusPatchActivity Q hT w G.twist η M chart (P i)
      have hcost i : 0 ≤ cost i := by
        unfold cost uvUnaryTorusPatchActivity
        refine Finset.sum_nonneg fun tag _ => ?_
        have hcoeff : 0 ≤ vacuumTorusEndpointSplitMass Q hT w G.twist tag (P i) := by
          cases P i <;> cases tag <;> simp [vacuumTorusEndpointSplitMass]
        positivity
      have hfac : 0 < ((k+1).factorial : ℝ) := by positivity
      have he : ‖bb k P h‖ ≤ ((k+1).factorial : ℝ)⁻¹ * l * (K^(h.degree/2 + k) * ∏ i, cost i) := hb
      have he' : ENNReal.ofReal (((k+1).factorial : ℝ) * ‖bb k P h‖) ≤
          ENNReal.ofReal (l * (K^(h.degree/2 + k) * ∏ i, cost i)) := by
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ((k+1).factorial : ℝ) * (((k+1).factorial : ℝ)⁻¹ * l *
              (K^(h.degree/2 + k) * ∏ i, cost i)) := mul_le_mul_of_nonneg_left he hfac.le
          _ = (((k+1).factorial : ℝ) * ((k+1).factorial : ℝ)⁻¹) *
              (l * (K^(h.degree/2 + k) * ∏ i, cost i)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hfac.ne', one_mul]
      have hw := mul_le_mul' (a := (∏ i, extra (P i)) * ENNReal.ofReal (h.selectedReserve α))
        le_rfl he'
      rw [ENNReal.ofReal_mul hfac.le, ENNReal.ofReal_natCast, ofReal_norm,
        ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hK) _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hcost i)] at hw
      calc
        _ = ((∏ i, extra (P i)) * ENNReal.ofReal (h.selectedReserve α)) *
            (((k+1).factorial : ℝ≥0∞) * ‖bb k P h‖ₑ) := by dsimp only [row]; ac_rfl
        _ ≤ _ := hw
        _ = _ := by
          rw [UVNativeTupleHistory.selectedMass_eq, ENNReal.ofReal_mul (h.selectedReserve_nonneg α)]
          simp only [hAct, Finset.prod_mul_distrib, cost]
          ac_rfl
    · push Not at hp
      obtain ⟨i,hi⟩ := hp
      have hz : bb k P h = 0 :=
        physicalT3_uvNativeBBF_eq_zero_of_freeOwner D β ξ hT cut G.twist C
          (h.assign (n := 1) (fun _ => 0)) i (Bool.eq_false_iff.mpr hi)
      simp only [row, hz, enorm_zero, mul_zero, zero_le]
  have hA p : ENNReal.ofReal (Real.exp ((t*K) *
      ((physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length : ℝ))) * activity p = A p := by
    cases hp : p.isLeft <;> simp [A, activity, hp]
  let mass k P (h : H k P) := ENNReal.ofReal (t^h.val.degree) * row k P h.val
  have hMass k P : (∑' h : H k P, mass k P h) ≤
      firstTreePatternTupleWeight torusFirstTreesInputSupport A line P := by
    refine (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
      (fun h : UVNativeTupleHistory P => ENNReal.ofReal (t^h.degree) * row k P h)).trans ?_
    rw [tsum_fintype]
    simpa only [hA, line] using UVNativeTupleHistory.mass_sum_le_of_historyBounds
      α C (row k P) activity ht hK (hbound k P)
  have hsum := uvRootedTupleHistory_mass_le_of_supportTrees torusFirstTreesInputSupport A line
    (fun x y => by dsimp only [line, vacuumTorusSelectedSupportLine]; rw [add_comm])
    H mass (fun k P h => (h.val.emitter (slot k P h)).1)
    (fun k P h => (h.val.emitter (slot k P h)).2)
    (fun _ _ h => h.val.emitter_mem _) hMass leg hv Gline δ hrow (by
      intro x
      convert hactivity x using 1
      apply tsum_congr
      intro p
      by_cases hp : x ∈ torusFirstTreesInputSupport p
      · simp only [ite_eq_left hp]
      · simp only [ite_eq_right hp])
  refine le_trans ?_ hsum
  apply ENNReal.tsum_le_tsum
  intro k
  have hfac : ((k+1).factorial : ℝ≥0∞) ≠ 0 := by positivity
  rw [ENNReal.le_div_iff_mul_le (Or.inl hfac) (Or.inl (ENNReal.natCast_ne_top _)),
    ← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro P
  rw [← ENNReal.tsum_mul_right]
  apply ENNReal.tsum_le_tsum
  intro h
  dsimp only [mass, row, bb]
  exact le_of_eq (by ac_rfl)

end TiltedIsing.Impl.RG.Packet3
