-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarRow
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Bounded

/-! # Common source positions for the bare planar shell-zero chart -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Grassmann Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem fullSourceDiameterWeight_le
    (Γ : AddSubgroup (ℤ × ℤ)) {m l d : ℕ}
    (src : Fin (m+1) → Q[Γ]) (support : Fin l → Q[Γ]) (x : Fin d → Q[Γ])
    (hsub : Set.range src ⊆ Set.range support)
    {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim support x))) ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ support)) *
        Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim src x))) := by
  letI := finiteVolumeJetPseudoMetric Γ
  have hdiam : quotientTupleDiameter Γ (Sum.elim support x) ≤
      quotientTupleDiameter Γ support + quotientTupleDiameter Γ (Sum.elim src x) := by
    rw [quotientTupleDiameter_eq_diam, quotientTupleDiameter_eq_diam,
      quotientTupleDiameter_eq_diam, Set.Sum.elim_range]
    let t := Set.range (Sum.elim src x)
    have ht : t.Finite := Set.finite_range _
    have hmeet : (Set.range support ∩ t).Nonempty :=
      ⟨src 0, hsub ⟨0, rfl⟩, ⟨Sum.inl 0, rfl⟩⟩
    refine le_trans (Metric.diam_mono ?_ ((Set.finite_range support).union ht).isBounded)
      (Metric.diam_union' hmeet)
    exact Set.union_subset_union_right _ (fun y ⟨i, hi⟩ => ⟨Sum.inr i, hi⟩)
  rw [← Real.exp_add, ← mul_add]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ hκ
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdiam hs)).trans ?_
  rw [mul_add]
  exact real_sqrt_add_le_add_sqrt
    (mul_nonneg hs (quotientTupleDiameter_nonneg Γ _))
    (mul_nonneg hs (quotientTupleDiameter_nonneg Γ _))

/-- Passing from the anchors of one positive source word to the full
support used by the source-disc chart costs a single diameter factor.
The cost is independent of order, emitted degree and image labels. -/
theorem physicalFieldBarePlanarSmoothChart_norm_le_of_sourceSupport
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (w : LiquidHoneycombWeights) {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {r m l n : ℕ} (e : Fin (m+1) → CoefficientRgEdge) (owner : Fin (m+1) → Fin (r+1))
    (u : VacuumPlanarTuple T e owner) (h : UVPlaneFastTupleHistory u.val.1)
    (hn : n+2 = h.degree) (src : Fin (m+1) → Q[Γ[T]]) (support : Fin l → Q[Γ[T]])
    (hsub : Set.range src ⊆ Set.range support)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    ‖physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn support κ ρ s hρ hs‖ ≤
      Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] support)) *
        ‖physicalFieldBarePlanarSmoothChart D β ξ w G S O e owner u h hn src κ ρ s hρ hs‖ := by
  let bound := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ[T] support))
  have hread {j : ℕ} (pos : Fin j → Q[Γ[T]]) :=
    (physicalFieldBarePlanarSmoothChart_projected_word D β ξ w G S O e owner u h hn
      (Nat.lt_succ_self n) pos κ ρ s hρ hs ∅ (by simp)).2
  rw [hread support, hread src]
  change _ ≤ bound * _
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun x _ => ?_
  have hw := fullSourceDiameterWeight_le Γ[T] src support x hsub hκ hs.le
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg _))
    (by positivity)).trans_eq ?_
  change _ = bound * _
  ring

end TiltedIsing.Impl.RG.Packet3
