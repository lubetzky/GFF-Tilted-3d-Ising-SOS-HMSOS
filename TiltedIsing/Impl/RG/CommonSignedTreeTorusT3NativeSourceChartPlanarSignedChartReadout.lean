-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarOrderChartReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPinnedAllocation
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarColourSummable
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarColourReadout

/-! # Signed readout of the degree-grouped planar order -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- The degree-grouped chart order from the planar tail estimate reads
as the signed allocation sum on the retained quotient position fibre. -/
theorem sourcedPlanarGroupedOrderChart_read_eq_liftSum_of_pinned_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel) (r : ℕ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let Y := HmsosSampledShellPositionLifts Γ x
    let A := Finset.univ.erase (fun _ : Fin (r + 1) => false)
    let U (d : JetKernelOneStepColorDatum (r + 1)) (a : Fin (r + 1) → Bool) :=
      d.periodizedMixedChart Γ e D k g θ κ ρ cg hρ ζ (fun _ => V) (fun _ f => S (f + 2))
        (fun i => if a i then m else 0)
    let read (u : SourcedJetChart Γ) :=
      sourcedJetChartDecode Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2)
        (sourcedJetChartAlternating Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2) hρ
          (half_pos hs) u) n α x
    let f (v : Y) (d : JetKernelOneStepColorDatum (r + 1)) (a : Fin (r + 1) → Bool) :=
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ((∏ j, χ (α j) (v.val j)) *
          sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
            (fun i => if a i then S else V.value) (n + 2) α v.val)
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun i => S (i + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e (fun i => S (i + 2)) 2 (κ + c) ρ s).toReal ≤ 1 →
    read (∑' dg : Fin (r + 1) → ℕ,
      ∑ a ∈ A, periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V
        (fun f => S (f + 2)) m dg a) = ∑' v : Y, ∑' d, ∑ a ∈ A, f v d a := by
  classical
  intro s hs τ χ G Y A U read f hV hS hPoint hReserve hSmall
  have hChart : Summable (fun d => ∑ a ∈ A, ‖U d a‖) :=
    periodizedSourcedBBF_orderColour_summable_of_point Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
      hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V (fun f => S (f + 2)) hV hS hPoint hReserve hSmall r
  have hnorm : Summable (fun d => ‖∑ a ∈ A, U d a‖) :=
    hChart.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_sum_le _ _)
  have hGrouped := jetKernelOneStepColor_tsum_grouped_of_summable (Nat.succ_pos r)
    (fun d => ∑ a ∈ A, U d a) hnorm
  have h := sourcedPlanarOrderChart_read_eq_liftSum_of_pinned_norm Γ e hm D k g θ hθ
    κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S r α x
    hV hS hPoint hReserve hSmall hChart
  change read (∑' d, ∑ a ∈ A, U d a) = ∑' v : Y, ∑' d, ∑ a ∈ A, f v d a at h
  rw [hGrouped] at h
  refine (congrArg read (tsum_congr (fun dg => ?_))).trans h
  unfold periodizedSourcedBBFColorChartSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro selection _
  rw [Finset.sum_comm]

end TiltedIsing.Impl.RG
