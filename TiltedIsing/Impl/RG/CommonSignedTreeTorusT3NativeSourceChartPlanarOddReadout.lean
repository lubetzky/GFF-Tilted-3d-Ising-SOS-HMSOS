-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarSignedChartReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarSignedSummable
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridOddDegree

/-! # Odd receiving degrees of the signed planar chart -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- The full planar chart in exterior coordinates vanishes at an odd
receiving degree, since every complete colour contraction is even. -/
theorem sourcedPlanarGroupedChartSum_alternating_decode_eq_zero_of_odd
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (hn : ¬ Even (n + 2)) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :
    let s := infraredScale D.shell k
    let hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let C := sourceRGShellPairing D g
    let U (r : ℕ) := ∑' dg : Fin (r + 1) → ℕ,
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false),
        periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V (fun f => S (f + 2)) m dg a
    let read (u : SourcedJetChart Γ) :=
      sourcedJetChartDecode Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2)
        (sourcedJetChartAlternating Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2) hρ
          (half_pos hs) u) n
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun i => S (i + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e (fun i => S (i + 2)) 2 (κ + c) ρ s).toReal ≤ 1 →
    read (∑' r, U r) α x = 0 := by
  intro s hs τ χ G C U read hV hS hPoint hReserve hSmall
  have hU := periodizedSourcedBBF_signedOrder_summable_of_point Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
    hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V (fun f => S (f + 2)) hV hS hPoint hReserve hSmall
  have hRead := sourcedJetChartAlternating_decode_tsum Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ))
    2 κ ρ (s / 2) hρ (half_pos hs) U hU.of_norm α x
  change read (∑' r, U r) α x = ∑' r, read (U r) α x at hRead
  rw [hRead]
  refine (tsum_congr (g := fun _ : ℕ => (0 : ℂ)) ?_).trans tsum_zero
  intro r
  have h := sourcedPlanarGroupedOrderChart_read_eq_liftSum_of_pinned_norm Γ e hm D k g θ hθ
    κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S r α x
    hV hS hPoint hReserve hSmall
  change read (U r) α x = _ at h
  rw [h]
  simp only [sourceRGRawColorContraction_eq_zero_of_odd _ _ _ _ hn, mul_zero,
    Finset.sum_const_zero, tsum_zero]

end TiltedIsing.Impl.RG
