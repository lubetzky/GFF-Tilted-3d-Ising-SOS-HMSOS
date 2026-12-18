-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneRootsDiffMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneDatumDiffMassNotKeptSum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalBadMassWeighted
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPlaneChildReach
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPlaneExitPhysicalOversizeAddress
import Mathlib.Tactic

/-! # The carry roots outside the kept inputs

`uvPlaneRootCarryMass_le_of_notKept`: the order-summed weighted pinned mass of the difference of
the carry roots (the children themselves) between the addresses over `A` and those over the subset
`Zs` of kept inputs is at most `exp (-c sqrt (s min (R, N-1)))` times the child bound
`(e! cap + [e = 2] Q) / t^e`. Only the pinned leg of the child is required to lie within `ρ` of the
centre `c₀`: a leg of a nonzero fast child is within twice the length of every primitive vertex
(`uvPlaneFastRawAddress_inr_vertex_dist_le`), so that a primitive with a vertex at distance at least
`ρ + 6 R` from `c₀` forces length at least `3 R`, and an oversize primitive forces length at least
`N - 1` (`uvPlaneFastRawAddress_oversize_length`).
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal

/-- The pinned leg of a word lies within `ρ` of the centre `c₀`. -/
def uvPlaneLegNear (c₀ : Pt) (ρ : ℝ) {m : ℕ} (pin : Fin m) (v : Fin m → JetLeg × Pt) : Prop :=
  firstIntegrationLatticeLength ((v pin).2 - c₀) ≤ ρ

/-- **The carry roots outside the kept inputs.** -/
theorem uvPlaneRootCarryMass_le_of_notKept
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (weights : LiquidHoneycombWeights) {n b : ℕ} (fast emit : Pt → ℂ)
    (site : Fin n → Pt) (loc : HexVertex → Fin n) (sites : ℕ ≃ HexCoord) (u : ℂ)
    (A : Finset TorusFirstTreesPlanarInput) (O : Finset ℕ)
    (hsite : ∀ P ∈ A, ∀ x ∈ P.support, site (loc x) = torusFirstStepModeCoordinates x.1)
    {p : Fin 2 → ℝ × ℝ} (y : PhysicalChartParameter)
    {κ s c t : ℝ} (hs : 0 < s) (hc : 0 ≤ c) (ht : 0 < t) (cap : ℝ≥0∞)
    (hCap : ∀ pin : Pt, ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree,
      ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp (c * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root pin x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s pin root x ≤ cap)
    (V : Finset Pt) (K : ℕ)
    (Zs : Finset TorusFirstTreesPlanarInput)
    (hord : ∀ j : UVPlaneFastRawAddress A O b, uvPlaneFastAddressOrder j ≤ K)
    (Ka Kb : ℕ → SourceRGRawKernel)
    (hKa : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Ka z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z ∧
          uvPlaneFastAddressInPatterns Zs j then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    (hKb : ∀ z ≤ K, ∀ m, 2 ≤ m → ∀ (α : Fin m → JetLeg) (x : Fin m → Pt),
      (if ∀ t, x t ∈ V then Kb z m α x else 0) =
        ∑ j : UVPlaneFastRawAddress A O b, if uvPlaneFastAddressOrder j = z then
          uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V j m α x else 0)
    {e : ℕ} (he : 2 ≤ e) (pin : Fin e) (x₀ c₀ : Pt) (ρ R N : ℝ)
    (hρ : firstIntegrationLatticeLength (x₀ - c₀) ≤ ρ)
    (hnk : ∀ P ∈ A, P ∉ Zs → vacuumPlanarAllocatedAmplitude D β ξ weights P [] ≠ 0 →
      (∃ a ∈ P.support,
        ρ + 6 * R ≤ firstIntegrationLatticeLength (torusFirstStepModeCoordinates a.1 - c₀)) ∨
        N ≤ (P.edges.card : ℝ)) :
    uvPlaneRootCarryMass V K Ka Kb κ s pin x₀ ≤
      ENNReal.ofReal (Real.exp (-c * Real.sqrt (s * min R (N - 1)))) *
        (((e.factorial : ℝ≥0∞) * cap + (if e = 2 then ENNReal.ofReal (t^2) *
          ENNReal.ofReal (14*s*((coefficientRgCompensatingJet y).magnitude : ℝ)) else 0)) /
          ENNReal.ofReal (t^e)) := by
  classical
  set l₀ := coefficientRgCompensatingJet y with hl₀
  set rowV := uvPlaneOriginalRow D β ξ weights fast emit site loc sites u A O p y s V
    (b := b) with hrowV
  let leg : (Fin e → JetLeg × Pt) → Prop := uvPlaneLegNear c₀ ρ pin
  -- the geometric hypothesis of the child reserve
  have hbad : ∀ v : Fin e → JetLeg × Pt, leg v → ∀ h : UVPlaneFastRawAddress A O b,
      ¬ uvPlaneFastAddressInPatterns Zs h →
      h.weight (fun i j => fast (site i - site j)) loc (uvUnaryPlaneWindowEmit site sites u emit)
        (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) (uvPlaneSupportSites sites)
        (JetKernel.localize p s l₀) [] e (Prod.fst ∘ v) (Prod.snd ∘ v) ≠ 0 →
      min R (N - 1) ≤ UVPlaneFastRawAddress.length (uvPlaneSupportSites sites) h := by
    intro v hv h hbadh hw
    rcases h with u' | ⟨k', I', P', hh'⟩
    · exact absurd trivial hbadh
    · simp only [uvPlaneFastAddressInPatterns, not_forall] at hbadh
      obtain ⟨w, hw'⟩ := hbadh
      have hamp := uvPlaneFastRawAddress_inr_amp_ne_zero _ _ _ _ _ _ _ _ _ _ k' I' P' hh' hw w
      have hL := UVPlaneFastRawAddress.length_nonneg (uvPlaneSupportSites sites)
        (Sum.inr ⟨k', I', P', hh'⟩ : UVPlaneFastRawAddress A O b)
      rcases hnk (P' w).val (P' w).property hw' hamp with ⟨a, ha, hfar⟩ | hover
      · have h1 := uvPlaneFastRawAddress_inr_vertex_dist_le
          (fun i j => fast (site i - site j)) loc (uvUnaryPlaneWindowEmit site sites u emit)
          (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) sites
          (JetKernel.localize p s l₀) [] e (Prod.fst ∘ v) (Prod.snd ∘ v) k' I' P' hh' hw pin ha
        have h2 := firstIntegrationLatticeLength_add_le
          (torusFirstStepModeCoordinates a.1 - (v pin).2) ((v pin).2 - c₀)
        have h3 : torusFirstStepModeCoordinates a.1 - (v pin).2 + ((v pin).2 - c₀) =
            torusFirstStepModeCoordinates a.1 - c₀ := by abel
        rw [h3] at h2
        have h4 : (Prod.snd ∘ v) pin = (v pin).2 := rfl
        rw [h4] at h1
        have h5 : leg v := hv
        have h6 : R ≤ UVPlaneFastRawAddress.length (uvPlaneSupportSites sites)
            (Sum.inr ⟨k', I', P', hh'⟩ : UVPlaneFastRawAddress A O b) := by
          rcases le_or_gt R 0 with hR | hR
          · exact hR.trans hL
          · simp only [leg, uvPlaneLegNear] at h5
            linarith
        exact (min_le_left _ _).trans h6
      · have hOver : UVPlaneFastRawAddress.Oversize N
            (Sum.inr ⟨k', I', P', hh'⟩ : UVPlaneFastRawAddress A O b) := ⟨w, hover⟩
        exact (min_le_right _ _).trans (uvPlaneFastRawAddress_oversize_length sites N _ hOver)
  have hCap' : ∑' h : UVPlanePositiveFastHistory, ∑ root : Fin h.2.2.val.degree, ∑' x : h.Outgoing,
      ENNReal.ofReal (Real.exp ((0 + c) * Real.sqrt (s * h.2.2.val.outgoingLength
        (h.pinnedWord root x₀ x)))) * h.assignedMass D β ξ weights fast emit
          (2*(t * max ‖u‖ ‖u⁻¹‖)) κ s x₀ root x ≤ cap := by
    simpa only [zero_add] using hCap x₀
  have hmain := physicalT3_uvOriginalPlaneChild_badMassWeighted_le D β ξ weights (d := b) (m := e)
    (by omega) fast emit site loc sites u A O hsite pin x₀ y ht κ s 0 c hs hc cap hCap'
    (min R (N - 1)) leg (fun h => ¬ uvPlaneFastAddressInPatterns Zs h) hbad
  have hpt (y : {y : Fin e → JetLeg × Pt // (y pin).2 = x₀}) :
      ∑ k ∈ Finset.range (K+1),
        ‖(if ∀ t, (Prod.snd ∘ y.val) t ∈ V then Kb k e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
            else 0) -
          (if ∀ t, (Prod.snd ∘ y.val) t ∈ V then Ka k e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
            else 0)‖ₑ ≤
      ∑ h : UVPlaneFastRawAddress A O b,
        if leg y.val ∧ ¬ uvPlaneFastAddressInPatterns Zs h then
          ENNReal.ofReal (Real.exp (0 * Real.sqrt (s * UVPlaneFastRawAddress.length
            (uvPlaneSupportSites sites) h))) *
            ‖h.weight (fun i j => fast (site i - site j)) loc
              (uvUnaryPlaneWindowEmit site sites u emit)
              (fun P => vacuumPlanarAllocatedAmplitude D β ξ weights P []) (uvPlaneSupportSites sites)
              (JetKernel.localize p s l₀) [] e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)‖ₑ
        else 0 := by
    have hleg : leg y.val := by
      simp only [leg, uvPlaneLegNear, y.property]
      exact hρ
    have hdiff (k : ℕ) (hk : k ≤ K) :
        (if ∀ t, (Prod.snd ∘ y.val) t ∈ V then Kb k e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
            else 0) -
          (if ∀ t, (Prod.snd ∘ y.val) t ∈ V then Ka k e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val)
            else 0) =
        ∑ j : UVPlaneFastRawAddress A O b,
          if uvPlaneFastAddressOrder j = k ∧ ¬ uvPlaneFastAddressInPatterns Zs j then
            rowV j e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) else 0 := by
      rw [hKb k hk e he _ _, hKa k hk e he _ _, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h1 : uvPlaneFastAddressOrder j = k <;> by_cases h2 : uvPlaneFastAddressInPatterns Zs j <;>
        simp [h1, h2]
    calc
      _ = ∑ k : Fin (K+1), ‖∑ j : UVPlaneFastRawAddress A O b,
          if uvPlaneFastAddressOrder j = k.val ∧ ¬ uvPlaneFastAddressInPatterns Zs j then
            rowV j e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) else 0‖ₑ := by
        rw [Finset.sum_range]
        exact Finset.sum_congr rfl fun k _ => by rw [hdiff k.val (Nat.le_of_lt_succ k.isLt)]
      _ ≤ ∑ j : UVPlaneFastRawAddress A O b, ‖if ¬ uvPlaneFastAddressInPatterns Zs j then
            rowV j e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val) else 0‖ₑ :=
        uvPlane_sum_enorm_ord_le uvPlaneFastAddressOrder hord
          (fun j => rowV j e (Prod.fst ∘ y.val) (Prod.snd ∘ y.val))
          (fun j => ¬ uvPlaneFastAddressInPatterns Zs j)
      _ ≤ _ := by
        refine Finset.sum_le_sum fun j _ => ?_
        by_cases hg : uvPlaneFastAddressInPatterns Zs j
        · simp [hg]
        · simp only [hg, not_false_eq_true, ite_true, hleg, true_and, zero_mul, Real.exp_zero,
            ENNReal.ofReal_one, one_mul]
          simp only [hrowV, uvPlaneOriginalRow]
          split_ifs
          · exact le_rfl
          · simp
  refine le_trans (le_of_eq ?_) (le_trans
    (ENNReal.tsum_le_tsum fun y => mul_le_mul' le_rfl (le_trans (hpt y) ?_)) hmain)
  · unfold uvPlaneRootCarryMass
    rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
    refine tsum_congr fun y => ?_
    rw [Finset.mul_sum]
  · exact le_of_eq (Finset.sum_congr rfl fun h _ => by congr)

end TiltedIsing.Impl.RG.Packet3
