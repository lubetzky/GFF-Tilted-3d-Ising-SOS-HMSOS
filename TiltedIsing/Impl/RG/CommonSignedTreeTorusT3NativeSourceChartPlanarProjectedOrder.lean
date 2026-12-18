-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarSignedChartReadout
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedPlanarSuccessor
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarLiteralOrder
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarLift
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarWordSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarOrderReadout
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarRawAlternation
import TiltedIsing.Impl.RG.JetKernelTreeFiniteExpansion

/-! # Exterior readout of the literal planar bulk response -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

private theorem sourcedPlanarOrder_alternating_add_carry
    {n : ℕ} (χ : JetLeg → (ℤ × ℤ) → ℂ) (z : ℂ)
    (F S : (Fin n → JetLeg) → (Fin n → ℤ × ℤ) → ℂ)
    (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
    jetKernelOneStepAlternating (fun b y => F b y +
      z * (∏ j, χ (b j) (y j)) * (jetKernelOneStepAlternating S b y - S b y)) a x =
      jetKernelOneStepAlternating F a x := by
  let L := jetKernelTreeAlternatingLinear (L := JetLeg) (X := ℤ × ℤ) n
  let P := fun (b : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) => ∏ j, χ (b j) (y j)
  let R := jetKernelOneStepAlternating S - S
  let W := fun (b : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) => P b y * R b y
  have hR : L R = 0 := by
    change L (L S - S) = 0
    rw [map_sub, sub_eq_zero]
    funext b y
    exact jetKernelOneStepAlternating_eq_of_perm _ b y (jetKernelOneStepAlternating_comp S b y)
  have hW : L W a x = 0 := by
    change jetKernelOneStepAlternating (fun b y => P b y * R b y) a x = 0
    rw [sourcedLift_alternating_phase]
    have hz : jetKernelOneStepAlternating R a x = 0 := congrFun (congrFun hR a) x
    rw [hz, mul_zero]
  have hFun : (fun b y => F b y +
      z * (∏ j, χ (b j) (y j)) * (jetKernelOneStepAlternating S b y - S b y)) = F + z • W := by
    funext b y
    change _ = F b y + z * ((∏ j, χ (b j) (y j)) * (jetKernelOneStepAlternating S b y - S b y))
    rw [mul_assoc]
  rw [hFun]
  change L (F + z • W) a x = L F a x
  rw [map_add, map_smul]
  change L F a x + z * L W a x = L F a x
  rw [hW, mul_zero, add_zero]

/-- At each connected order the signed chart reads the exterior projection
of the literal two-input planar order, with its field normalization and
phase on the same retained position lifts. -/
theorem sourcedPlanarGroupedOrderChart_read_eq_literalOrder_of_pinned_norm_and_ordinaryWickBudget
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel) (r : ℕ)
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
    let A := Finset.univ.erase (fun _ : Fin (r + 1) => false)
    let U := ∑' dg : Fin (r + 1) → ℕ,
      ∑ a ∈ A, periodizedSourcedBBFColorChartSum Γ e D k g θ κ ρ cg hρ ζ V
        (fun f => S (f + 2)) m dg a
    let read (u : SourcedJetChart Γ) :=
      sourcedJetChartDecode Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2)
        (sourcedJetChartAlternating Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) 2 κ ρ (s / 2) hρ
          (half_pos hs) u) n
    let F (b : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → ℤ × ℤ) :=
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
    read U α x = jetKernelOneStepAlternating
      (fun b q => ∑' v : HmsosSampledShellPositionLifts Γ q, F b v.val) α x := by
  classical
  intro s hs τ χ G C A U read F hV hS hPoint hReserve hSmall hWick
  let corr (b : Fin (n + 2) → JetLeg) (y : Fin (n + 2) → ℤ × ℤ) :=
    if r = 0 then (ζ⁻¹ ^ ((n + 2) / 2) * ∏ j, χ (b j) (y j)) *
      (jetKernelOneStepAlternating (S (n + 2)) b y - S (n + 2) b y) else 0
  let L := fun b y => F b y + corr b y
  have hRow (b : Fin (n + 2) → JetLeg) (q : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ) :
      (read U b q = ∑' v : HmsosSampledShellPositionLifts Γ q, L b v.val) ∧
        Summable (fun v : HmsosSampledShellPositionLifts Γ q => L b v.val) := by
    have h := sourcedPlanarGroupedOrderChart_read_eq_liftSum_of_pinned_norm Γ e hm D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S r b q
      hV hS hPoint hReserve hSmall
    have hEq := sourcedPlanarAllocations_eq_literalOrder_of_pinned_norm_and_ordinaryWickBudget
      Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S hn b q input h₀ R
      hV hS hPoint hReserve hSmall hWick r
    have hSum := (sourcedPlanarWord_order_summable_of_pinned_norm Γ e hm D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S b q
      hV hS hPoint hReserve hSmall).2
    have hi : Function.Injective (fun v : HmsosSampledShellPositionLifts Γ q => (v, r)) :=
      fun _ _ hv => congrArg Prod.fst hv
    exact ⟨h.trans (tsum_congr hEq), ((hSum.comp_injective hi).congr
      (fun v => congrArg norm (hEq v))).of_norm⟩
  have hRead : read U = fun b q => ∑' v : HmsosSampledShellPositionLifts Γ q, L b v.val :=
    funext fun b => funext fun q => (hRow b q).1
  have hAlt : jetKernelOneStepAlternating (read U) α x = read U α x := by
    dsimp only [read]
    rw [sourcedJetChartAlternating_decode]
    exact jetKernelOneStepAlternating_eq_of_perm _ α x (jetKernelOneStepAlternating_comp _ α x)
  have hF (π : Equiv.Perm (Fin (n + 2))) :
      Summable (fun v : HmsosSampledShellPositionLifts Γ (x ∘ π) => F (α ∘ π) v.val) := by
    have h := sourcedPlanarWord_order_summable_of_pinned_norm_and_ordinaryWickBudget
      Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S
      (α ∘ π) (x ∘ π) input h₀ R hV hS hPoint hReserve hSmall hWick
    have hi : Function.Injective (fun v : HmsosSampledShellPositionLifts Γ (x ∘ π) => (v, r)) :=
      fun _ _ hv => congrArg Prod.fst hv
    exact (h.comp_injective hi).of_norm
  rw [← hAlt, hRead, sourcedLift_tsum_alternating_of_summable Γ L α x
    (fun π => (hRow (α ∘ π) (x ∘ π)).2), sourcedLift_tsum_alternating_of_summable Γ F α x hF]
  apply tsum_congr
  intro v
  by_cases hr : r = 0
  · simpa only [L, corr, ite_eq_left hr] using
      sourcedPlanarOrder_alternating_add_carry (fun l y => χ l y) (ζ⁻¹ ^ ((n + 2) / 2)) F (S (n + 2)) α v.val
  · simp only [L, corr, ite_eq_right hr, add_zero]

end TiltedIsing.Impl.RG
