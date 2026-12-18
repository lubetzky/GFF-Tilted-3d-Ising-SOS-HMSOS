-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleProductionMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneAssignedTupleMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneSupportChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneTupleSupport
import Mathlib.Tactic

/-! # The regularized emission profile bounds an original plane window row -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- At every original plane production address the absolute row is bounded
by its own bare-fast history and the convolution at its own assigned sites.
Both field units are charged per emitted leg. -/
theorem physicalT3_uvPlaneTuple_windowRowMass_le_of_siteReadout
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {r n d : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : Fin (r+1) → ↥inputs) (h : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d) :
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs r [] I
    let H := UVPlaneFastTupleHistory.ofProduction h
    let y (i : Fin H.degree) := torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (h.2.2.2 i)).2
    let b := max ‖u‖ ‖u⁻¹‖
    ‖R.amplitude ⟨P, Fin.elim0, h⟩‖ₑ ≤
      (ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val []‖) *
        H.mass fast fast b * ∏ i, ‖emit (H.outgoingDisplacement y i)‖ₑ) / ((r+1).factorial : ℝ≥0∞) := by
  intro R H y b
  let A := ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val []‖)
  let wave (x : HexVertex) : GeneratorSpace d := uvUnaryPlaneWindowEmit site sites u emit
    (if x.2 then whiteVector (loc x) else blackVector (loc x))
  let E (i : Fin H.degree) := ‖emit (H.outgoingDisplacement y i)‖ₑ
  have hb : 0 ≤ b := le_max_of_le_left (norm_nonneg _)
  have hw (i : Fin H.degree) : ‖wave (H.emitter i).2 (h.2.2.2 i)‖ₑ ≤ ENNReal.ofReal b * E i := by
    let x := (H.emitter i).2
    have hx : site (loc x) = torusFirstStepModeCoordinates x.1 :=
      hsite _ (P (H.emitter i).1).property _ (H.emitter_mem i)
    change ‖uvUnaryPlaneWindowEmit site sites u emit
        (if x.2 then whiteVector (loc x) else blackVector (loc x)) (h.2.2.2 i)‖ₑ ≤ _
    rw [uvUnaryPlaneWindowEmit_apply, hx]
    change ‖(if x.2 = decide (d ≤ (h.2.2.2 i).val) then
      if x.2 then u⁻¹ * emit (y i - H.emitterSite i) else u * emit (H.emitterSite i - y i)
      else 0)‖ₑ ≤ _
    by_cases he : x.2 = decide (d ≤ (h.2.2.2 i).val)
    · rw [ite_eq_left he]
      by_cases hc : x.2 = true
      · rw [ite_eq_left hc, enorm_mul, ← ofReal_norm]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right _ _))
          (le_of_eq (by simp only [E, UVPlaneFastTupleHistory.outgoingDisplacement, x,
            uvPlaneEmissionDisplacement, hc, ite_true]))
      · rw [ite_eq_right hc, enorm_mul, ← ofReal_norm]
        exact mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left _ _))
          (le_of_eq (by simp only [E, UVPlaneFastTupleHistory.outgoingDisplacement, x,
            uvPlaneEmissionDisplacement, hc, Bool.false_eq_true, ite_false]))
    · rw [ite_eq_right he, enorm_zero]
      exact bot_le
  have hprod :
      (∏ i, ‖wave (H.emitter i).2 (h.2.2.2 i)‖ₑ) ≤
        ENNReal.ofReal (b^H.degree) * ∏ i, E i := by
    refine (Finset.prod_le_prod fun i _ => hw i).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hb]
  have hmass : H.mass fast fast b = ENNReal.ofReal (b^H.degree) * H.mass fast fast 1 := by
    simpa only [one_mul, ENNReal.ofReal_pow hb] using H.mass_mul_radius fast fast zero_le_one hb
  refine (physicalT3_uvPlaneTuple_productionMass_le_of_siteReadout D β ξ weights fast site loc
    (uvUnaryPlaneWindowEmit site sites u emit) inputs I hsite P h).trans ?_
  apply ENNReal.div_le_div_right
  calc
    _ ≤ A * H.mass fast fast 1 * (ENNReal.ofReal (b^H.degree) * ∏ i, E i) :=
      mul_le_mul' le_rfl hprod
    _ = _ := by rw [hmass]; ac_rfl

/-- Every original ordered assignment with its marked slot fixed has a
unique address in the pinned spatial carrier. The remaining positions may
coincide, and no ordering of the lattice points is needed. -/
theorem UVPlanePositiveFastHistory.existsUnique_pinnedWord
    (h : UVPlanePositiveFastHistory) (root : Fin h.2.2.val.degree) (pin : Pt)
    (y : Fin h.2.2.val.degree → Pt) (hy : y root = pin) :
    ∃! x : h.Outgoing, h.pinnedWord root pin x = y := by
  let e := h.2.2.val.outgoingPinEquiv (UVPlanePositiveFastHistory.degree_eq_sub_add_one h) root
  let x : h.Outgoing := fun i => y (e i.succ)
  refine ⟨x, ?_, ?_⟩
  · funext i
    change Fin.cons (α := fun _ => Pt) pin x (e.symm i) = y i
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    refine Fin.cases ?_ (fun _ => rfl) j
    change pin = y (e 0)
    have he : e 0 = root := UVPlaneFastTupleHistory.outgoingPinEquiv_zero _ _ _
    rw [he, hy]
  · intro x' hx'
    funext i
    have hi := congrFun hx' (e i.succ)
    change Fin.cons (α := fun _ => Pt) pin x' (e.symm (e i.succ)) = y (e i.succ) at hi
    rw [e.symm_apply_apply] at hi
    exact hi

/-- The assigned mass majorizes each original production row at its actual
marked emitted position, with the original degree power and complete
position weight. -/
theorem physicalT3_uvPlaneTuple_windowRow_pinnedMass_le
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {r n d : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput) (I : Finset (Fin (2*d)))
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : Fin (r+1) → ↥inputs) (z : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d)
    (hz : 0 < (UVPlaneFastTupleHistory.ofProduction z).degree)
    {t κ s : ℝ} (ht : 0 ≤ t) :
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs r [] I
    let H : UVPlanePositiveFastHistory := ⟨r, Subtype.val ∘ P, ⟨UVPlaneFastTupleHistory.ofProduction z, hz⟩⟩
    let y (i : Fin H.2.2.val.degree) :=
      torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (z.2.2.2 i)).2
    ∀ (root : Fin H.2.2.val.degree) (pin : Pt) (x : H.Outgoing), H.pinnedWord root pin x = y →
      ENNReal.ofReal (t ^ H.2.2.val.degree) *
        ENNReal.ofReal (jetPositionWeight κ s y) * ‖R.amplitude ⟨P, Fin.elim0, z⟩‖ₑ ≤
      H.assignedMass D β ξ weights fast emit (t * max ‖u‖ ‖u⁻¹‖) κ s pin root x := by
  intro R H y root pin x hx
  let h := H.2.2.val
  let b := max ‖u‖ ‖u⁻¹‖
  let A := ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val []‖)
  let W := ENNReal.ofReal (jetPositionWeight κ s y)
  let E := ∏ i, ‖emit (h.outgoingDisplacement y i)‖ₑ
  let f := ((r+1).factorial : ℝ≥0∞)
  have hrow := physicalT3_uvPlaneTuple_windowRowMass_le_of_siteReadout
    D β ξ weights fast emit site loc sites u inputs I hsite P z
  change ‖R.amplitude ⟨P, Fin.elim0, z⟩‖ₑ ≤ (A * h.mass fast fast b * E) / f at hrow
  refine (mul_le_mul' le_rfl hrow).trans_eq ?_
  unfold UVPlanePositiveFastHistory.assignedMass
  dsimp only
  rw [hx]
  have hb : 0 ≤ b := le_max_of_le_left (norm_nonneg _)
  have hm : h.mass fast fast (t*b) = ENNReal.ofReal (t ^ h.degree) * h.mass fast fast b := by
    rw [mul_comm t b, h.mass_mul_radius fast fast hb ht, ← ENNReal.ofReal_pow ht]
  change ENNReal.ofReal (t ^ h.degree) * W * (A * h.mass fast fast b * E / f) =
    A * h.mass fast fast (t*b) / f * (W * E)
  rw [hm]
  simp only [div_eq_mul_inv]
  ac_rfl

/-- Recover the original marked BBF slot from the actual ordered raw
query. The same assignment fixes the corresponding child mass at the
raw pin, for any degree and any primitive tuple. -/
theorem physicalT3_uvPlaneTuple_markedSlot_of_rawQuery
    {r d m : ℕ} {P : Fin (r+1) → TorusFirstTreesPlanarInput}
    (z : PhysicalFieldBarePlanarHistory P d) (sites : ℕ ≃ HexCoord)
    (a : Fin m → Fin 4) (x : Fin m → Pt) (j : Fin m) (I : Finset (Fin (2*d)))
    (hd : (UVPlaneFastTupleHistory.ofProduction z).degree = m)
    (hs : I.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) =
      Finset.univ.image (initialEndpoint_originalTuple a (fun i => -x i)))
    (hc : (monomialBasis d).coord I (ExteriorAlgebra.ιMulti ℂ m
      (fun i => Pi.single (z.2.2.2 (Fin.cast hd.symm i)) 1)) ≠ 0) :
    ∃ root : Fin (UVPlaneFastTupleHistory.ofProduction z).degree,
      torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (z.2.2.2 root)).2 = x j := by
  let output (i : Fin m) := z.2.2.2 (Fin.cast hd.symm i)
  obtain ⟨query, ⟨hq, ⟨σ, hσ, _⟩⟩, _⟩ :=
    uvPlaneTuple_queryAssignment_of_coord_ne_zero sites a x output I hs hc
  refine ⟨Fin.cast hd.symm (σ.symm j), ?_⟩
  have hj : output (σ.symm j) = query j := by
    rw [hσ, Function.comp_apply, Equiv.apply_symm_apply]
  change torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (output (σ.symm j))).2 = x j
  rw [hj]
  exact (hq j).2

end TiltedIsing.Impl.RG.Packet3
