-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarProjectedOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarOrderReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout
import TiltedIsing.Impl.RG.JetKernelTreeFiniteExpansion

/-! # Signed sum of the full planar bulk response -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

/-- Exterior readout of the convergent full planar chart series is the
periodized, normalized response of the two literal planar inputs. The
summable chart series here is the full degree series of the planar tail
estimate. -/
theorem sourcedPlanarGroupedChartSum_read_eq_literalOrders_of_pinned_norm_and_ordinaryWickBudget
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (hn : Even (n + 2)) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
    {E : Finset CoefficientRgEdge} (input : CoefficientRgFiniteSource E → SourceRGRawKernel)
    (h₀ : input 0 = V.value) (R : NNReal) :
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
    let F (r : ℕ) (b : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → ℤ × ℤ) :=
      (ζ⁻¹ ^ ((n + 2) / 2) * (∏ j, χ (b j) (y j))) *
        (hmsosSampledShell_planarRawOrder C (sourceRGRawAdd V.value S) r (n + 2) b y -
          hmsosSampledShell_planarRawOrder C V.value r (n + 2) b y)
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e (fun i => S (i + 2)) 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e (fun i => S (i + 2)) 2 (κ + c) ρ s).toReal ≤ 1 →
    SourceRGOrdinaryWickWordBudget C input ρ s ζ R →
    Summable (fun r => ‖U r‖) →
    read (∑' r, U r) α x = jetKernelOneStepAlternating
      (fun b q => ∑' r, ∑' v : HmsosSampledShellPositionLifts Γ q, F r b v.val) α x := by
  classical
  intro s hs τ χ G C U read F hV hS hPoint hReserve hSmall hWick hU
  let order r b q := ∑' v : HmsosSampledShellPositionLifts Γ q, F r b v.val
  have hOrder (b : Fin (n + 2) → JetLeg) (q : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :
      Summable (fun r => order r b q) := by
    have h := sourcedPlanarWord_order_summable_of_pinned_norm_and_ordinaryWickBudget
      Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S
      b q input h₀ R hV hS hPoint hReserve hSmall hWick
    let Y := HmsosSampledShellPositionLifts Γ q
    have hJoint : Summable (fun p : ℕ × Y => ‖F p.1 b p.2.val‖) := h.prod_symm
    obtain ⟨hFibres, hTotal⟩ :=
      (summable_prod_of_nonneg (fun p : ℕ × Y => norm_nonneg (F p.1 b p.2.val))).mp hJoint
    exact (hTotal.of_nonneg_of_le (fun r => norm_nonneg (order r b q))
      (fun r => norm_tsum_le_tsum_norm (hFibres r))).of_norm
  have hRead := sourcedJetChartAlternating_decode_tsum Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ))
    2 κ ρ (s / 2) hρ (half_pos hs) U hU.of_norm α x
  change read (∑' r, U r) α x = ∑' r, read (U r) α x at hRead
  rw [hRead]
  change _ = jetKernelOneStepAlternating (fun b q => ∑' r, order r b q) α x
  rw [jetKernelTreeAlternating_tsum order hOrder]
  exact tsum_congr fun r =>
    sourcedPlanarGroupedOrderChart_read_eq_literalOrder_of_pinned_norm_and_ordinaryWickBudget
      Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S r hn α x
      input h₀ R hV hS hPoint hReserve hSmall hWick

end TiltedIsing.Impl.RG
