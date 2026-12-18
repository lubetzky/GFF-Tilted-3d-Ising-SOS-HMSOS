-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneChildAssignmentMass
import Mathlib.Tactic

/-! # The relative-word mass of an original bare-fast plane history -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- At one fixed bare tree and residual history, summing every original
coordinate, outgoing label assignment and pinned ordered raw query costs
the literal query factorial and a degree factor of two. The spatial weight
and the entire lower length use the same outgoing assignment as the row. -/
theorem physicalT3_uvPlaneChild_historyMass_le_of_siteReadout
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {r n d m : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (inputs : Finset TorusFirstTreesPlanarInput)
    (hsite : ∀ P ∈ inputs, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    (P : Fin (r+1) → ↥inputs) (h : UVPlaneFastTupleHistory (Subtype.val ∘ P))
    (hh : 0 < h.degree) (pivot : Fin m) (pin : Pt) (p : Fin 2 → ℝ × ℝ)
    {t : ℝ} (ht : 0 ≤ t) (κ s c : ℝ) :
    let H : UVPlanePositiveFastHistory := ⟨r, Subtype.val ∘ P, ⟨h,hh⟩⟩
    let R := physicalT3PlaneOuterOrderRows D β ξ weights (fun a b => fast (site a - site b))
      loc (uvUnaryPlaneWindowEmit site sites u emit) inputs r []
    let y (f : Fin h.degree → Fin (2*d)) := fun i =>
      torusFirstStepModeCoordinates (firstTreeWindowOutput sites d (f i)).2
    let row (f : Fin h.degree → Fin (2*d)) (U : Finset (Fin (2*d)))
        (α : Fin m → Fin 4) (x : Fin m → Pt) :=
      let v := initialEndpoint_originalTuple α (fun i => -x i)
      if x pivot = pin ∧ Finset.univ.image v =
          U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d) then
        (initialEndpoint_orderingSign v * infraredFermiPhase p α x) *
          ((R U).amplitude ⟨P, Fin.elim0, h.1, h.2.1, h.2.2, f⟩ *
            initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U))
      else 0
    let b := max ‖u‖ ‖u⁻¹‖
    let reserve (z : Fin h.degree → Pt) :=
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.outgoingLength z)))
    (∑ f, ∑ U, ∑' α, ∑' x, ENNReal.ofReal (t^h.degree) * reserve (y f) *
      ENNReal.ofReal (jetPositionWeight κ s x) * ‖row f U α x‖ₑ) ≤
      (2 : ℝ≥0∞)^m * (m.factorial : ℝ≥0∞) *
        ∑ root : Fin h.degree, ∑' x : H.Outgoing,
          reserve (H.pinnedWord root pin x) *
            H.assignedMass D β ξ weights fast emit (t*b) κ s pin root x := by
  intro H R y row b reserve
  let z (f : Fin h.degree → Fin (2*d)) : PhysicalFieldBarePlanarHistory (Subtype.val ∘ P) d :=
    ⟨h.1, h.2.1, h.2.2, f⟩
  let A (f : Fin h.degree → Fin (2*d)) (U : Finset (Fin (2*d))) :=
    (R U).amplitude ⟨P, Fin.elim0, z f⟩
  let w q := Real.exp (c * Real.sqrt (s * h.outgoingLength q))
  let W (q : Fin h.degree → Pt) := ENNReal.ofReal (t^h.degree) *
    ENNReal.ofReal (jetPositionWeight κ s q)
  let B (q : Fin h.degree → Pt) := reserve q *
    ((ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val []‖) *
      h.mass fast fast (t*b) / ((r+1).factorial : ℝ≥0∞)) *
      (ENNReal.ofReal (jetPositionWeight κ s q) * ∏ i, ‖emit (h.outgoingDisplacement q i)‖ₑ))
  let A' f U := (w (y f) : ℂ) * A f U
  let colour (i : Fin h.degree) : Fin 4 := if (h.emitter i).2.2 then 1 else 0
  have hout (f) (U) (ha : A' f U ≠ 0) :
      (U = Finset.univ.image f ∧ U.card = h.degree) ∧
        ∀ i, (firstTreeWindowOutput sites d (f i)).1 = colour i := by
    have hn : A f U ≠ 0 := right_ne_zero_of_mul ha
    exact uvPlaneTuple_windowRow_output_of_ne_zero D β ξ weights fast emit site loc sites u
      inputs U P (z f) hn
  have hB (f) : W (y f) * ‖A' f (Finset.univ.image f)‖ₑ ≤ B (y f) := by
    have h0 := physicalT3_uvPlaneTuple_windowRowMass_le_of_siteReadout D β ξ weights
      fast emit site loc sites u inputs (Finset.univ.image f) hsite P (z f)
    let T := ENNReal.ofReal (t^h.degree)
    let E := ENNReal.ofReal (jetPositionWeight κ s (y f))
    let M := ENNReal.ofReal (∏ i, ‖vacuumPlanarAllocatedAmplitude D β ξ weights (P i).val []‖)
    let Y := ∏ i, ‖emit (h.outgoingDisplacement (y f) i)‖ₑ
    let F := ((r+1).factorial : ℝ≥0∞)
    change ‖A f (Finset.univ.image f)‖ₑ ≤ (M * h.mass fast fast b * Y) / F at h0
    have hb : 0 ≤ b := le_max_of_le_left (norm_nonneg _)
    have hm : h.mass fast fast (t*b) = T * h.mass fast fast b := by
      rw [mul_comm t b, h.mass_mul_radius fast fast hb ht, ← ENNReal.ofReal_pow ht]
    have hw : ‖(w (y f) : ℂ)‖ₑ = reserve (y f) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [show W (y f) = T * E from rfl, show A' f (Finset.univ.image f) =
      (w (y f) : ℂ) * A f (Finset.univ.image f) from rfl, enorm_mul, hw]
    refine (mul_le_mul' le_rfl (mul_le_mul' le_rfl h0)).trans_eq ?_
    change T * E * (reserve (y f) * (M * h.mass fast fast b * Y / F)) =
      reserve (y f) * (M * h.mass fast fast (t*b) / F * (E * Y))
    rw [hm]
    simp only [div_eq_mul_inv]
    ac_rfl
  let query (x : Fin m → Pt) := ENNReal.ofReal (t^h.degree) *
    ENNReal.ofReal (jetPositionWeight κ s x)
  have hweight (f) (U) (α : Fin m → Fin 4) (x : Fin m → Pt)
      (ha : A' f U ≠ 0) (hs : Finset.univ.image (initialEndpoint_originalTuple α (fun i => -x i)) =
        U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d)) : query x = W (y f) := by
    have he := uvPlaneChild_positionWeight_eq_of_support sites U f α x (hout f U ha).1.1 hs κ s
    simp only [query, W, y, he]
  have hsum := uvPlaneChild_queryMass_le_of_assignedMass pivot sites pin p colour A' B W query
    hout hweight hB
  let e (root : Fin h.degree) : H.Outgoing ≃ {x : Fin h.degree → Pt // x root = pin} :=
    Equiv.ofBijective (fun x => ⟨H.pinnedWord root pin x, H.pinnedWord_root root pin x⟩) (by
      constructor
      · intro x x' hx
        have hy := congrArg Subtype.val hx
        obtain ⟨y₀, _, huniq⟩ := H.existsUnique_pinnedWord root pin
          (H.pinnedWord root pin x) (H.pinnedWord_root root pin x)
        exact (huniq x rfl).trans (huniq x' hy.symm).symm
      · intro x
        obtain ⟨z₀,hz₀,_⟩ := H.existsUnique_pinnedWord root pin x.val x.property
        exact ⟨z₀, Subtype.ext hz₀⟩)
  refine le_trans ?_ (hsum.trans_eq ?_)
  · apply Finset.sum_le_sum
    intro f _
    apply Finset.sum_le_sum
    intro U _
    apply ENNReal.tsum_le_tsum
    intro α
    apply ENNReal.tsum_le_tsum
    intro x
    let v := initialEndpoint_originalTuple α (fun i => -x i)
    let ok := x pivot = pin ∧ Finset.univ.image v =
      U.image (firstTreeWindowOutput (uvPlaneSupportSites sites) d)
    let left := initialEndpoint_orderingSign v * infraredFermiPhase p α x
    let right := initialEndpoint_orderingSign (initialEndpoint_windowTuple (uvPlaneSupportSites sites) d U)
    change ENNReal.ofReal (t^h.degree) * reserve (y f) * ENNReal.ofReal (jetPositionWeight κ s x) *
        ‖(if ok then left * (A f U * right) else 0)‖ₑ ≤
      query x * ‖(if ok then left * (A' f U * right) else 0)‖ₑ
    by_cases hk : ok
    · simp only [ite_eq_left hk, query, A', enorm_mul]
      have hw : ‖(w (y f) : ℂ)‖ₑ = reserve (y f) := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      rw [hw]
      exact le_of_eq (by ac_rfl)
    · simp only [ite_eq_right hk, enorm_zero, mul_zero, le_refl]
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact ((e i).tsum_eq (fun x => B x.val)).symm

end TiltedIsing.Impl.RG.Packet3
