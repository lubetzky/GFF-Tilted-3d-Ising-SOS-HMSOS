-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVNativeOmissionChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldSlottedSectionComparison
import Mathlib.Tactic

/-! # The native omitted history rows split before the pinned alternation -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped ENNReal Topology
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The consumer length seen from pinned position `i`. A degree mismatch is an exceptional
zero-row case, matching `uvNativeFieldHistoryRow`'s degree guard. -/
@[expose] noncomputable def uvSectionNativeOmissionLength
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) {T : RGTorusShape}
    (hT : T ∈ F.tori) (root : HexCoord) {k n : ℕ} (i : Fin (n+2))
    (h : UVNativeFieldHistory T k) : Option ℝ :=
  if n+2 = physicalT3OuterEmittedDegree h.val then
    uvSectionFieldLength F hT root (Equiv.swap i 0) h
  else none

/-- The original history summand on an ordered derivative word. -/
@[expose] noncomputable def uvSectionNativeOmissionHistoryRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    {k n : ℕ} (z : Fin (n+2) → JetLeg × Q[T])
    (h : UVNativeFieldHistory T k) : ℂ :=
  uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h (fun j => (z j).1) (fun j => (z j).2)

/-- The native window mask: all endpoints lie in `U`, and one is omitted from `V`. -/
@[expose] noncomputable def uvSectionNativeOmissionSelectedRow
    {T : RGTorusShape} {k : ℕ} (U V : Finset (UVNativeFieldEndpoint T))
    (h : UVNativeFieldHistory T k) : Prop :=
  (∀ v, h.val.1 v ∈ U) ∧ ∃ v, h.val.1 v ∉ V

/-- The unalternated native omission window, with all-in-`U` and some-outside-`V` histories. -/
@[expose] noncomputable def uvSectionNativeOmissionRawWindow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m k : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (U V : Finset (UVNativeFieldEndpoint T))
    (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) : ℂ := by
  classical
  let H := UVNativeFieldHistory T k
  letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  exact ∑ h ∈ Finset.univ.filter (uvSectionNativeOmissionSelectedRow (k := k) U V),
    uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h α x

/-- The native first-site pin of the omitted window is its signed permutation sum in the S-8 chart
gauge. -/
theorem uvSectionNativeOmissionPin_eq_signedExpansion
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m k n : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (D : AdaptedInfraredCutoffData) (U V : Finset (UVNativeFieldEndpoint T))
    (α : Fin (n+2) → JetLeg) (q : Fin (n+1) → Q[T]) :
    uvFieldPinAlternating G D
        (uvSectionNativeOmissionRawWindow (k := k) F β ξ hT G frame O ix cut r U V) ⟨n, α, q⟩ =
      (∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
        (∑ h ∈ Finset.univ.filter (uvSectionNativeOmissionSelectedRow (k := k) U V),
          uvNativeFieldHistoryRow F β ξ hT G frame O ix cut r h
            (α ∘ σ) ((Fin.cons 0 q : Fin (n+2) → Q[T]) ∘ σ))) /
        ∏ j : Fin (n+1), finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
          (α j.succ).1 (q j) := by
  rw [uvFieldPinAlternating_eq_signedSum_div_gauge]
  rfl

/-- The long part of the selected native history sum at pinned slot `i`. -/
@[expose] noncomputable def uvSectionNativeOmissionLongRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (root : HexCoord) (k n : ℕ) (U V : Finset (UVNativeFieldEndpoint T))
    (i : Fin (n+2)) (z : Fin (n+2) → JetLeg × Q[T]) : ℂ := by
  classical
  let H := UVNativeFieldHistory T k
  letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  exact ∑ h : H, if uvSectionNativeOmissionSelectedRow U V h ∧
      (uvSectionNativeOmissionLength F hT root i h).any
        (fun L => decide (vacuumTreeSystole T / 4 ≤ L)) = true then
      uvSectionNativeOmissionHistoryRow F β ξ hT G frame O ix cut r z h else 0

/-- The `none`-length part of the selected native history sum at pinned slot `i`. -/
@[expose] noncomputable def uvSectionNativeOmissionExceptionalRow
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (root : HexCoord) (k n : ℕ) (U V : Finset (UVNativeFieldEndpoint T))
    (i : Fin (n+2)) (z : Fin (n+2) → JetLeg × Q[T]) : ℂ := by
  classical
  let H := UVNativeFieldHistory T k
  letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  exact ∑ h : H, if uvSectionNativeOmissionSelectedRow U V h ∧
      uvSectionNativeOmissionLength F hT root i h = none then
      uvSectionNativeOmissionHistoryRow F β ξ hT G frame O ix cut r z h else 0

/-- The actual native omitted-history expansion is the sum of its quarter-systole-long and
`none`-length rows, at each word and pinned position. The only geometric input is that the kept
endpoint set is `uvSectionEndpoints`; the endpoint classification is applied before alternation. -/
theorem uvSectionNativeOmissionRow_eq_long_add_exceptional
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (root : HexCoord) (patch : Finset HexVertex)
    (hpatch : uvSectionBall T root ⊆ patch) {k n : ℕ}
    (U V : Finset (UVNativeFieldEndpoint T))
    (hV : V = uvSectionEndpoints F T root patch)
    (i : Fin (n+2)) (z : Fin (n+2) → JetLeg × Q[T]) :
    (∑ h ∈ Finset.univ.filter
      (uvSectionNativeOmissionSelectedRow (k := k) U V),
      uvSectionNativeOmissionHistoryRow F β ξ hT G frame O ix cut r z h) =
    uvSectionNativeOmissionLongRow F β ξ hT G frame O ix cut r root k n U V i z +
      uvSectionNativeOmissionExceptionalRow F β ξ hT G frame O ix cut r root k n U V i z := by
  classical
  let H := UVNativeFieldHistory T k
  letI : Fintype H := by unfold H UVNativeFieldHistory PhysicalTorusOuterHistory; infer_instance
  let omitted (h : H) := uvSectionNativeOmissionSelectedRow (k := k) U V h
  let len (h : H) := uvSectionNativeOmissionLength F hT root i h
  let row (h : H) := uvSectionNativeOmissionHistoryRow F β ξ hT G frame O ix cut r z h
  have hCover : ∀ h ∈ Finset.univ, omitted h →
      len h = none ∨ (len h).any (fun L => decide (vacuumTreeSystole T / 4 ≤ L)) = true := by
    intro h _ ho
    by_cases he : n+2 = physicalT3OuterEmittedDegree h.val
    · obtain ⟨v, hv⟩ := ho.2
      have hout : h.val.1 v ∉ uvSectionEndpoints F T root patch := by simpa [hV] using hv
      have hclass := uvSectionOmittedHistory_long_or_exceptional F hT root patch hpatch
        (Equiv.swap i 0) h he (by omega) v hout
      rcases hclass with hn | hl
      · exact Or.inl (by simpa [len, uvSectionNativeOmissionLength, he] using hn)
      · exact Or.inr (by simpa [len, uvSectionNativeOmissionLength, he] using hl)
    · exact Or.inl (by
        change (if n+2 = physicalT3OuterEmittedDegree h.val then _ else none) = none
        exact ite_eq_right he)
  have hsum := uvSectionOmitted_sum_eq_long_add_exceptional
    (F := Finset.univ) (len := len) (R := vacuumTreeSystole T / 4)
    (omitted := omitted) (row := row) hCover
  simpa [Finset.sum_filter, omitted, len, row, uvSectionNativeOmissionLongRow,
    uvSectionNativeOmissionExceptionalRow, uvSectionNativeOmissionLength] using hsum

/-- The native rowwise split consumed by the slotted chart-mass estimate. -/
theorem uvSectionNativeOmissionRow_hSplit
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (root : HexCoord) (patch : Finset HexVertex)
    (hpatch : uvSectionBall T root ⊆ patch) {k n : ℕ}
    (U V : Finset (UVNativeFieldEndpoint T))
    (hV : V = uvSectionEndpoints F T root patch)
    (i : Fin (n+2)) (z : Fin (n+2) → JetLeg × Q[T]) :
    ‖∑ h ∈ Finset.univ.filter
      (uvSectionNativeOmissionSelectedRow (k := k) U V),
      uvSectionNativeOmissionHistoryRow F β ξ hT G frame O ix cut r z h‖ ≤
    ‖uvSectionNativeOmissionLongRow F β ξ hT G frame O ix cut r root k n U V i z‖ +
      ‖uvSectionNativeOmissionExceptionalRow F β ξ hT G frame O ix cut r root k n U V i z‖ := by
  rw [uvSectionNativeOmissionRow_eq_long_add_exceptional F β ξ hT G frame O ix cut r
    root patch hpatch U V hV i z]
  exact norm_add_le _ _

/-- The `finiteVolumeJetChartWeight` bound for the native omission after its rowwise split. The
long and exceptional inputs are the per-degree, per-pinned-slot chart budgets consumed by the
slotted alternation lemma. -/
theorem uvSectionNativeOmission_chartMass_tsum_le_of_componentBudgets
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (hτ : ∀ w x, ‖G.flavorTwist D w x‖ = 1)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (root : HexCoord) (patch : Finset HexVertex)
    (hpatch : uvSectionBall T root ⊆ patch) {k : ℕ}
    (U V : Finset (UVNativeFieldEndpoint T))
    (hV : V = uvSectionEndpoints F T root patch)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (BLong BExceptional : ℕ → ℝ)
    (hLong : ∀ n i,
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        uvChartWordWeight Γ[T] κ s z *
          ‖uvSectionNativeOmissionLongRow F β ξ hT G frame O ix cut r root k n U V i z‖ else 0) ≤
        BLong n)
    (hExceptional : ∀ n i,
      (∑ z : Fin (n+2) → JetLeg × Q[T], if (z i).2 = 0 then
        uvChartWordWeight Γ[T] κ s z *
          ‖uvSectionNativeOmissionExceptionalRow F β ξ hT G frame O ix cut r root k n U V i z‖ else 0) ≤
        BExceptional n) :
    (∑' n : ℕ, ENNReal.ofReal
      (∑ α : Fin (n+2) → JetLeg, ∑ q : Fin (n+1) → Q[T],
        finiteVolumeJetChartWeight Γ[T] κ ρ s ⟨n, α, q⟩ *
          ‖(∑ σ : Equiv.Perm (Fin (n+2)), (σ.sign : ℂ) *
              (∑ h ∈ Finset.univ.filter
                (uvSectionNativeOmissionSelectedRow (k := k) U V),
                uvSectionNativeOmissionHistoryRow F β ξ hT G frame O ix cut r
                  ((fun i => (α i, (Fin.cons 0 q : Fin (n+2) → Q[T]) i)) ∘ σ) h)) /
            ∏ j : Fin (n+1), finiteVolumeBBFLegGauge Γ[T] (G.flavorTwist D)
              (α j.succ).1 (q j)‖)) ≤
      ∑' n : ℕ, ENNReal.ofReal
        (ρ ^ (n+2) * s ^ (((n+2 : ℕ) : ℝ) / 2 - 2) * (BLong n + BExceptional n)) := by
  apply uvSectionOmitted_chartMass_tsum_le_of_components G D hτ κ ρ s hρ hs
    (fun n i z => ∑ h ∈ Finset.univ.filter
      (uvSectionNativeOmissionSelectedRow (k := k) U V),
      uvSectionNativeOmissionHistoryRow F β ξ hT G frame O ix cut r z h)
    (fun n i z => uvSectionNativeOmissionLongRow F β ξ hT G frame O ix cut r root k n U V i z)
    (fun n i z => uvSectionNativeOmissionExceptionalRow F β ξ hT G frame O ix cut r root k n U V i z)
    ?_ BLong BExceptional hLong hExceptional
  intro n i z
  exact uvSectionNativeOmissionRow_hSplit F β ξ hT G frame O ix cut r root patch hpatch
    U V hV i z

end TiltedIsing.Impl.RG.Packet3
