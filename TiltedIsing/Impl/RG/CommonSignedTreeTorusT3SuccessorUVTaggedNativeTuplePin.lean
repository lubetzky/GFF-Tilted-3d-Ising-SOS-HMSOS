-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVTaggedNativeTuplePatch
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeTuplePin
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTuple
import Mathlib.Tactic

/-! # Pinned lower-history mass for the native tagged covariance -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped ENNReal

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "J[" T "," E "]" =>
  Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- At one compensator value, sum the individual native BBF norms at a
marked emitted occurrence, with the original tuple factorials and full
endpoint patches. The selected lines spend the spatial reserve at the
same compensator value. -/
theorem uvTaggedNativeTuple_pinnedHistoryMass_le_of_spectralMass
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ D.betaRange} {ξ : Ξ} {hξ : ξ ∈ D.parameterRange}
    (Q : RGCoefficientSplitCertificate D β hβ ξ hξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (w : LiquidHoneycombWeights)
    (hw : cut.cutoff.weights = w) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (z : ℂ)
    (hslow : ∀ i, physicalTorusUVIntegratedDiagonal G O 0 i ≠ 0 →
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (E : Finset CoefficientRgEdge)
    (chart : ∀ p : TorusFirstTreesInput T J[T,E], Bool →
      TorusFirstTreesInputChart (torusFirstTreesInputPattern p))
    (hy₀ : G.twist 0 = 1) (hy₁ : ‖G.twist 1‖ = 1) (hy₂ : ‖G.twist 2‖ = 1)
    {η A₀ M : ℝ} (hη : 0 < η) (hA₀ : 0 ≤ A₀) (hA₀η : Real.sqrt A₀ ≤ η/4) (hM : 0 ≤ M)
    {t α v : ℝ} (ht : 0 ≤ t) (hv : 0 < v) (Gline δ : ℝ≥0∞)
    (extra : TorusFirstTreesInput T J[T,E] → ℝ≥0∞)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞) :
    let C := uvTaggedSiteCovariance G S O cut r G.sites z
    let symbol := uvTaggedNativeFastSample G S O z
    let χs := AddChar (HexCoord ⧸ Γ[T]) ℂ
    (Fintype.card Q[T] : ℝ)⁻¹ * (∑ χ : χs, ‖symbol χ‖) ≤ M →
    (Fintype.card Q[T] : ℝ)⁻¹ * (∑ χ : χs,
      ‖kasteleynSymbol w (torusFirstStepActualModeMomentum G.twist χ) *
        symbol χ - 1‖) ≤ A₀ →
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
      have hb := uvTaggedNativeTuple_BBF_norm_le_of_spectralMass Q hT G cut S O w hw r hr hsep z hslow
        (h.assign (n := 1) (fun _ => 0)) chart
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
      have hweighted := mul_le_mul' (a := (∏ i, extra (P i)) * ENNReal.ofReal (h.selectedReserve α))
        le_rfl he'
      rw [ENNReal.ofReal_mul hfac.le, ENNReal.ofReal_natCast, ofReal_norm,
        ENNReal.ofReal_mul (norm_nonneg _), ENNReal.ofReal_mul (pow_nonneg (zero_le_one.trans hK) _),
        ENNReal.ofReal_prod_of_nonneg (fun i _ => hcost i)] at hweighted
      calc
        _ = ((∏ i, extra (P i)) * ENNReal.ofReal (h.selectedReserve α)) *
            (((k+1).factorial : ℝ≥0∞) * ‖bb k P h‖ₑ) := by dsimp only [row]; ac_rfl
        _ ≤ _ := hweighted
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
