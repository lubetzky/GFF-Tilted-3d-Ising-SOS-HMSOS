-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedTransport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarWeightedRooted
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitPlanarLiftReserve
import Mathlib.Tactic

/-! # The long-plane vacuum sum at an assigned source allocation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Transfer
open scoped Classical ENNReal

/-- The absolute mass of the signed long-plane rows at one cutoff and one
allocation is bounded by the weighted bare planar sum at that same cutoff.
The exponential is paid using the total length of each complete lift. -/
theorem physicalVacuumTreeSplit_longPlane_allocated_mass_le_weightedBare
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (r : ℝ)
    {E : Finset CoefficientRgEdge} {k m : ℕ} (e : Fin (m+1) → E)
    (owner : Fin (m+1) → Fin (k+1)) (j : Fin 2)
    {s H c : ℝ} (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hH : D.shapeConstant ≤ H) (hc : 0 ≤ c) :
    let A := VacuumRegularTorusAllocatedTuple D T e owner
    let history (p : A) := VacuumTorusTupleHistory p.val
    let I := Σ (p : A) (h : history p),
      let a : VacuumRegularAllocatedHistory D T (k := k+1) e := ⟨owner,p,h⟩
      {u : a.Lifts hT // vacuumTreeSystole T / 4 ≤ a.treeLength hT u}
    let row (i : I) := physicalVacuumTreeSplitRow D β ξ hT G cut S O r e
      (.longPlane j ⟨owner,i.1,i.2.1⟩ i.2.2.val i.2.2.property)
    let decay := Real.exp (-c * (Real.sqrt (1 / (24*H)) * Real.sqrt ((T.scale : ℝ)*s)))
    let weight := firstIntegrationSpatialWeight (c * Real.sqrt s)
    let mass (p : VacuumPlanarTuple T (Subtype.val ∘ e) owner)
        (h : VacuumBarePlanarHistory p.val.1) :=
      (∏ v, Real.exp (2*c * (p.val.1 v).edges.card)) * vacuumBarePlanarLineWeight p.val.1 weight h *
        ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e) owner p h j‖
    (∑' i, ENNReal.ofReal ‖row i‖) ≤ ENNReal.ofReal decay *
      ∑' p : VacuumPlanarTuple T (Subtype.val ∘ e) owner,
        ∑' h : VacuumBarePlanarHistory p.val.1, ENNReal.ofReal (mass p h) := by
  intro A history I row decay weight mass
  let a (p : A) (h : history p) : VacuumRegularAllocatedHistory D T (k := k+1) e :=
    ⟨owner,p,h⟩
  let U := VacuumPlanarTuple T (Subtype.val ∘ e) owner
  let R := {u : U // VacuumPlanarTupleRegular D u}
  let project := vacuumRegularPlanarTupleProject D T hT e owner
  let F (p : A) := {u : R // project u = p}
  let lift (p : A) (h : history p) : (a p h).Lifts hT ≃ F p :=
    VacuumRegularAllocatedHistory.planarLiftEquiv D hT (a p h)
  let I₀ := Σ (p : A) (h : history p), (a p h).Lifts hT
  let forget (i : I) : I₀ := ⟨i.1,i.2.1,i.2.2.val⟩
  have hinj : Function.Injective forget := by
    rintro ⟨p,h,u⟩ ⟨p',h',u'⟩ he
    cases (congrArg Sigma.fst he : p = p')
    have hh := eq_of_heq (Sigma.mk.inj he).2
    cases (congrArg Sigma.fst hh : h = h')
    exact congrArg (fun z => (⟨p,h,z⟩ : I)) (Subtype.ext (eq_of_heq (Sigma.mk.inj hh).2))
  let coef (p : A) (h : history p) (u : F p) :=
    let word := physicalTorusOuterWords p.val
    let a₀ := a p h
    let x := a₀.liftedPosition hT ((lift p h).symm u)
    let ell := vacuumCoordinateLineWeight (firstTreeInputWordFamily word)
      (fun l => (firstTreeInputSlotLabel word l).2 != 0)
      (fun b w => weight (torusFirstStepModeCoordinates (x b) - torusFirstStepModeCoordinates (x w))) h
    (∏ v, Real.exp (2*c * (u.val.val.val.1 v).edges.card)) * ell *
      ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j‖
  let full (i : I₀) := ENNReal.ofReal (coef i.1 i.2.1 (lift i.1 i.2.1 i.2.2))
  have hrow (i : I) : ENNReal.ofReal ‖row i‖ ≤ ENNReal.ofReal decay * full (forget i) := by
    let b := a i.1 i.2.1
    let u := i.2.2.val
    have hl : Real.sqrt (1 / (24 * H)) * Real.sqrt ((T.scale : ℝ)*s) ≤ b.treeReserve hT u s :=
      b.longTree_sqrt_le hT u hs hH i.2.2.property
    have hp : 1 ≤ decay * Real.exp (c * b.treeReserve hT u s) := by
      dsimp only [decay]
      rw [← Real.exp_add]
      exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left hl hc])
    have hw := b.treeReserve_exp_le_planarLineWeight hT u hs hs₁ hc
    have hnorm : ‖row i‖ = ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner
          i.1 i.2.1 (lift i.1 i.2.1 u) j‖ := by
      let value := physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner i.1 i.2.1
        (lift i.1 i.2.1 u) j
      change ‖(if j = 1 then (-1 : ℂ) else 1) * value‖ = ‖value‖
      by_cases hj : j = 1 <;> simp [hj]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hnorm]
    apply ENNReal.ofReal_le_ofReal
    let q := ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner i.1 i.2.1 (lift i.1 i.2.1 u) j‖
    calc
      q ≤ (decay * Real.exp (c * b.treeReserve hT u s)) * q :=
        le_mul_of_one_le_left (norm_nonneg _) hp
      _ ≤ decay * (coef i.1 i.2.1 (lift i.1 i.2.1 u)) := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        dsimp only [coef]
        rw [(lift i.1 i.2.1).symm_apply_apply]
        exact hw
  have hbound (p : A) (u : F p) :
      (∑' h : history p, ENNReal.ofReal (coef p h u)) ≤
        ∑' h : VacuumBarePlanarHistory u.val.val.val.1, ENNReal.ofReal (mass u.val.val h) := by
    rcases isEmpty_or_nonempty (history p) with hempty | hnonempty
    · simp [tsum_empty]
    obtain ⟨h₀⟩ := hnonempty
    let P := u.val.val.val.1
    let words := physicalTorusOuterWords p.val
    let label := firstTreeInputSlotLabel words
    let y (h : history p) := (a p h).liftedPosition hT ((lift p h).symm u)
    let x := y h₀
    have hxmem (h : history p) (t : Fin (Fintype.card (FirstTreeInputSlot words))) :
        (y h t : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T (label t).1 ∧
        (y h t, decide ((label t).2 = 0)) ∈ ((P (firstTreeInputSlotEnum words t).1).support : Set HexVertex) := by
      have hh := (a p h).liftedPosition_spec hT ((lift p h).symm u) t
      have he := congrArg (fun u : F p => u.val.val.val.1) ((lift p h).apply_symm_apply u)
      change _ = P at he
      refine ⟨hh.1,?_⟩
      rw [← he]
      exact hh.2
    have hx (h : history p) : y h = x := by
      funext t
      let v := (firstTreeInputSlotEnum words t).1
      let color := decide ((label t).2 = 0)
      have hi := ((vacuumRegularPlanarTupleProject_eq_iff D T hT e owner u.val p).mp u.property v).choose
      have he : (y h t, color) = (x t, color) :=
        hi (hxmem h t).2 (hxmem h₀ t).2 (Prod.ext ((hxmem h t).1.trans (hxmem h₀ t).1.symm) rfl)
      exact congrArg Prod.fst he
    let l := physicalVacuumPlanarCutoff_weightedHistoryMass_le_original D β ξ hT cut S O e owner
      p u j weight (fun _ => Real.exp_nonneg _) x (hxmem h₀)
    let size := ∏ v, Real.exp (2*c * (P v).edges.card)
    have hsize : 0 ≤ size := Finset.prod_nonneg fun _ _ => Real.exp_nonneg _
    let f (h : history p) :=
      vacuumCoordinateLineWeight (firstTreeInputWordFamily words) (fun t => (label t).2 != 0)
        (fun b w => weight (torusFirstStepModeCoordinates (x b) - torusFirstStepModeCoordinates (x w))) h *
          ‖physicalVacuumPlanarCutoffRow D β ξ hT cut S O e owner p h u j‖
    let g (h : VacuumBarePlanarHistory P) := vacuumBarePlanarLineWeight P weight h *
      ‖physicalVacuumBarePlanarCutoffRow D β ξ cut.cutoff.weights S O (Subtype.val ∘ e)
        owner u.val.val h j‖
    have hf (h : history p) : 0 ≤ f h := by
      unfold f vacuumCoordinateLineWeight
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (norm_nonneg _)
    have hg (h : VacuumBarePlanarHistory P) : 0 ≤ g h := by
      unfold g vacuumBarePlanarLineWeight vacuumCoordinateLineWeight
      exact mul_nonneg (Finset.prod_nonneg fun _ _ => Real.exp_nonneg _) (norm_nonneg _)
    have he (h : history p) : coef p h u = size * f h := by
      unfold coef f size
      change _ * vacuumCoordinateLineWeight _ _ (fun b w => weight
        (torusFirstStepModeCoordinates (y h b) - torusFirstStepModeCoordinates (y h w))) h * _ = _
      rw [hx, mul_assoc]
    have hmass (h : VacuumBarePlanarHistory P) : mass u.val.val h = size * g h := by
      unfold mass g size
      rw [mul_assoc]
    simp_rw [he, hmass, ENNReal.ofReal_mul hsize, ENNReal.tsum_mul_left]
    apply mul_le_mul_of_nonneg_left _ bot_le
    rw [tsum_fintype, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun h _ => hf h),
      ← ENNReal.ofReal_sum_of_nonneg (fun h _ => hg h)]
    have h := ENNReal.ofReal_le_ofReal (show (∑' i, f i) ≤ ∑' i, g i from l)
    simpa only [tsum_fintype] using h
  calc
    _ ≤ ENNReal.ofReal decay * ∑' i, full i := by
      rw [← ENNReal.tsum_mul_left]
      exact (ENNReal.tsum_le_tsum hrow).trans
        (ENNReal.tsum_comp_le_tsum_of_injective hinj (fun i => ENNReal.ofReal decay * full i))
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      have hfibre (p : A) :
          (∑' h : history p, ∑' u : (a p h).Lifts hT, full ⟨p,h,u⟩) =
            ∑' u : F p, ∑' h : history p, ENNReal.ofReal (coef p h u) := by
        calc
          _ = ∑' h : history p, ∑' u : F p, ENNReal.ofReal (coef p h u) := by
            apply tsum_congr
            intro h
            exact (lift p h).tsum_eq (fun u => ENNReal.ofReal (coef p h u))
          _ = _ := ENNReal.tsum_comm
      rw [ENNReal.tsum_sigma']
      have hsigma (p : A) : (∑' v : Σ h : history p, (a p h).Lifts hT, full ⟨p,v⟩) =
          ∑' u : F p, ∑' h : history p, ENNReal.ofReal (coef p h u) := by
        rw [ENNReal.tsum_sigma']
        exact hfibre p
      simp_rw [hsigma]
      refine (ENNReal.tsum_le_tsum fun p => ENNReal.tsum_le_tsum (hbound p)).trans ?_
      let g (u : U) := ∑' h : VacuumBarePlanarHistory u.val.1, ENNReal.ofReal (mass u h)
      calc
        _ = ∑' i : Σ p, F p, g i.2.val := (ENNReal.tsum_sigma' (fun i : Σ p, F p => g i.2.val)).symm
        _ = ∑' u : R, g u.val := (Equiv.sigmaFiberEquiv project).tsum_eq (fun u => g u.val)
        _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective g

end TiltedIsing.Impl.RG.Packet3

