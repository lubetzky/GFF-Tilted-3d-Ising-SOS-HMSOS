-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarWordMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarAbsoluteAllocation

/-! # Joint convergence on the planar successor's retained fibre -/

public section

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem summable_finsetRows_on_prod {X Y A : Type*} (I : Finset A)
    (f : X → Y → A → ℂ) (hF : ∀ x a, a ∈ I → Summable (fun y => ‖f x y a‖))
    (hM : Summable (fun x => ∑ a ∈ I, ∑' y, ‖f x y a‖)) :
    Summable (fun p : Y × X => ‖∑ a ∈ I, f p.2 p.1 a‖) := by
  have hFibre (x : X) : Summable (fun y => ‖∑ a ∈ I, f x y a‖) :=
    (summable_sum fun a ha => hF x a ha).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun _ => norm_sum_le _ _
  have hDom (x : X) : (∑' y, ‖∑ a ∈ I, f x y a‖) ≤ ∑ a ∈ I, ∑' y, ‖f x y a‖ := by
    have h := (hFibre x).tsum_le_tsum (fun y => norm_sum_le _ _)
      (summable_sum fun a ha => hF x a ha)
    rwa [Summable.tsum_finsetSum (fun a ha => hF x a ha)] at h
  have hSum : Summable (fun p : X × Y => ‖∑ a ∈ I, f p.1 p.2 a‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨hFibre, hM.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => norm_nonneg _) hDom⟩
  exact hSum.prod_symm

/-- For a fixed receiving word, the contracted planar allocation series is
absolutely summable jointly over retained lifts and connected orders. -/
theorem sourcedPlanarWord_order_summable_of_pinned_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {n m : ℕ}
    (e : Fin m → ℤ × ℤ) (hm : 0 < m)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ c ρ cg c₁ cΓ P : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hρ : 0 < ρ)
    (hcg : 0 < cg) (hc₁ : 0 ≤ c₁) (hcost : cΓ ≤ cg) (hP : 0 ≤ P)
    (hg : SourceRGShellBounds D k (κ + c) c₁ cΓ g) (ζ : ℂ) (hζ : ζ ≠ 0)
    (V : JetKernel D.shell.p) (S : SourceRGRawKernel)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
    let s := infraredScale D.shell k
    let τ := finiteVolumeBBFFlavorTwist D.shell.p θ
    let χ := fun l : JetLeg => if l.1.val % 2 = 0 then
      (τ (infraredLabelFlavor l.1))⁻¹ else τ (infraredLabelFlavor l.1)
    let G := finiteVolumeBBFLiftedUnitPairing D τ g s cg
    let F := fun f => S (f + 2)
    V.FiniteAt (κ + c) ρ s →
    planarSourcedJetRowNorm e F 2 (κ + c) ρ s < ⊤ →
    (∀ l b, ‖G l b‖ * jetKernelOneStepLineWeight (κ + c) s (l.2 - b.2) ≤ P) →
    (5 / 4 : ℝ) * (1 / Real.sqrt (2 * ‖ζ‖)) + 4 * ((5 / 4 : ℝ) * (Real.sqrt cg / ρ)) ≤ 1 →
    (c₁ / cg) * (V.normAt (κ + c) ρ s).toReal +
      (s ^ 2 * P) * (planarSourcedJetRowNorm e F 2 (κ + c) ρ s).toReal ≤ 1 →
    let f (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) (a : Fin (r + 1) → Bool)
        (v : Transfer.HmsosSampledShellPositionLifts Γ x) :=
      (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
        ((∏ j, χ (α j) (v.val j)) *
          sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
            (fun i => if a i then S else V.value) (n + 2) α v.val)
    let row (r : ℕ) (v : Transfer.HmsosSampledShellPositionLifts Γ x)
        (d : JetKernelOneStepColorDatum (r + 1)) :=
      ∑ a ∈ Finset.univ.erase (fun _ : Fin (r + 1) => false), f r d a v
    (∀ r, Summable (fun p : Transfer.HmsosSampledShellPositionLifts Γ x ×
      JetKernelOneStepColorDatum (r + 1) => ‖row r p.1 p.2‖)) ∧
      Summable (fun p : Transfer.HmsosSampledShellPositionLifts Γ x × ℕ =>
        ‖∑' d, row p.2 p.1 d‖) := by
  classical
  intro s τ χ G F hV hS hPoint hReserve hSmall
  let A (r : ℕ) := Finset.univ.erase (fun _ : Fin (r + 1) => false)
  intro f row
  let M (r : ℕ) (d : JetKernelOneStepColorDatum (r + 1)) (a : Fin (r + 1) → Bool) :=
    ‖d.absoluteLiftMixedChart Γ e D k g θ κ ρ cg hρ ζ (fun _ => V)
      (fun _ => F) (fun i => if a i then m else 0)‖
  let C := ((n + 2).factorial : ℝ)⁻¹ *
    ∑ π : Equiv.Perm (Fin (n + 2)),
      ‖(sourcedJetChartWeight Γ (fun i => (e i : Q[Γ])) 2 κ ρ (s / 2)
        ⟨n, α ∘ π, x ∘ π⟩ : ℂ)‖⁻¹
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hColour (r d a) (ha : a ∈ A r) :
      Summable (fun v => ‖f r d a v‖) ∧ (∑' v, ‖f r d a v‖) ≤ C * M r d a := by
    have hex : ∃ i, a i = true := by
      by_contra! he
      apply (Finset.mem_erase.mp ha).1
      funext i
      cases hi : a i
      · rfl
      · exact (he i hi).elim
    obtain ⟨root, hr⟩ := hex
    exact d.planarWordMass_le_of_pinned_norm Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
      hκ hc hρ hcg hc₁ hcost hP hg ζ V S a root hr α x hV hS hPoint
  have hM := sourcedPlanarColourMass_summable_of_grouped_allocations M
    (fun _ _ _ => norm_nonneg _)
    (periodizedSourcedBBF_absoluteLiftColourSeries_summable_of_point Γ e hm D k g θ
      hθ κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V F hV hS hPoint
      hReserve hSmall)
  let mass (z : Σ r : ℕ, JetKernelOneStepColorDatum (r + 1)) :=
    ∑ a ∈ A z.1, ∑' v, ‖f z.1 z.2 a v‖
  have hMass : Summable mass := by
    refine (hM.mul_left C).of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ =>
      tsum_nonneg fun _ => norm_nonneg _) fun z => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => (hColour z.1 z.2 a ha).2
  refine ⟨fun r => ?_, sourcedPlanarOrder_lift_summable_of_allocationMass f
    (fun r d a ha => (hColour r d a ha).1) hMass⟩
  have hmarg := (summable_sigma_of_nonneg (f := mass) (fun _ =>
    Finset.sum_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _)).mp hMass
  exact summable_finsetRows_on_prod (A r) (fun d v a => f r d a v)
    (fun d a ha => (hColour r d a ha).1) (hmarg.1 r)

end TiltedIsing.Impl.RG
