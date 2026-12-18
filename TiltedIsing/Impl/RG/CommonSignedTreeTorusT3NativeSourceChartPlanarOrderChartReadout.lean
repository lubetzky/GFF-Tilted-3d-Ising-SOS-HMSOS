-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarReadingDegree
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPlanarWordSeries
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartAlternatingReadout

/-! # Signed groupings of a complete planar chart order -/

public section

namespace TiltedIsing.Impl.RG

open Transfer

private theorem read_sum_fibres
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {n m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → (ℤ × ℤ) ⧸ Γ)
    {D Y A : Type*} (I : Finset A) (U : D → A → SourcedJetChart Γ) (f : Y → D → A → ℂ) :
    let read (u : SourcedJetChart Γ) :=
      sourcedJetChartDecode Γ e 2 κ ρ s (sourcedJetChartAlternating Γ e 2 κ ρ s hρ hs u) n α x
    Summable (fun d => ∑ a ∈ I, ‖U d a‖) →
    Summable (fun p : Y × D => ‖∑ a ∈ I, f p.1 p.2 a‖) →
    (∀ d a, a ∈ I → read (U d a) = ∑' v, f v d a) →
    (∀ d a, a ∈ I → Summable (fun v => f v d a)) →
    read (∑' d, ∑ a ∈ I, U d a) = ∑' v : Y, ∑' d, ∑ a ∈ I, f v d a := by
  intro read hChart hf hTerm hSum
  have hU : Summable (fun d => ∑ a ∈ I, U d a) :=
    (hChart.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun d => norm_sum_le I (U d))).of_norm
  have hRead := sourcedJetChartAlternating_decode_tsum Γ e 2 κ ρ s hρ hs
    (fun d => ∑ a ∈ I, U d a) hU α x
  change read (∑' d, ∑ a ∈ I, U d a) = ∑' d, read (∑ a ∈ I, U d a) at hRead
  refine hRead.trans ((tsum_congr (fun d => ?_)).trans
    (Summable.tsum_comm (f := fun (v : Y) (d : D) => ∑ a ∈ I, f v d a) hf.of_norm))
  have hReadFin := sourcedJetChartAlternating_decode_tsum Γ e 2 κ ρ s hρ hs
    (fun a : I => U d a.val) ((hasSum_fintype (fun a : I => U d a.val)).summable) α x
  have hFin : read (∑ a ∈ I, U d a) = ∑ a ∈ I, read (U d a) := by
    change read (∑' a : I, U d a.val) = ∑' a : I, read (U d a.val) at hReadFin
    simp only [tsum_fintype] at hReadFin
    rw [Finset.sum_coe_sort I (U d), Finset.sum_coe_sort I (fun a => read (U d a))] at hReadFin
    exact hReadFin
  rw [hFin, Summable.tsum_finsetSum (fun a ha => hSum d a ha)]
  exact Finset.sum_congr rfl fun a ha => hTerm d a ha

/-- Read the full colour chart for one order by summing lifted raw
contractions. Absolute complete-word masses justify interchanging
the colour and position-lift series at that order. -/
theorem sourcedPlanarOrderChart_read_eq_liftSum_of_pinned_norm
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
    Summable (fun d => ∑ a ∈ A, ‖U d a‖) →
    read (∑' d, ∑ a ∈ A, U d a) = ∑' v : Y, ∑' d, ∑ a ∈ A, f v d a := by
  classical
  intro s hs τ χ G Y A U read f hV hS hPoint hReserve hSmall hChart
  have hf : Summable (fun p : Y × JetKernelOneStepColorDatum (r + 1) => ‖∑ a ∈ A, f p.1 p.2 a‖) :=
    (sourcedPlanarWord_order_summable_of_pinned_norm Γ e hm D k g θ hθ
      κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ hζ V S α x hV hS hPoint hReserve hSmall).1 r
  have hTerm (d : JetKernelOneStepColorDatum (r + 1)) (a : Fin (r + 1) → Bool) (ha : a ∈ A) :
      (read (U d a) = ∑' v : Y, f v d a) ∧ Summable (fun v : Y => f v d a) := by
    have he : ∃ root, a root = true := by
      by_contra! h
      apply (Finset.mem_erase.mp ha).1
      funext i
      cases hi : a i
      · rfl
      · exact (h i hi).elim
    obtain ⟨root, hr⟩ := he
    refine ⟨?_, ?_⟩
    · have h := d.periodizedMixedChart_alternating_read_of_pinned_norm Γ e hm D k g θ hθ
        κ c ρ cg c₁ cΓ P hκ hc hρ hcg hc₁ hcost hP hg ζ V S a root hr α x hV hS hPoint
      change read (U d a) = ∑' v : Y,
        (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
          ((∏ j, χ (α j) (v.val j)) *
            sourceRGRawColorContraction (sourceRGShellPairing D g) (r + 1) d
              (fun i => if a i then S else V.value) (n + 2) α v.val)
      rw [tsum_mul_left]
      exact h
    · exact (d.planarWordMass_le_of_pinned_norm Γ e hm D k g θ hθ κ c ρ cg c₁ cΓ P
        hκ hc hρ hcg hc₁ hcost hP hg ζ V S a root hr α x hV hS hPoint).1.of_norm
  exact read_sum_fibres Γ (fun i => (e i : (ℤ × ℤ) ⧸ Γ)) κ ρ (s / 2) hρ (half_pos hs)
    α x A U f hChart hf (fun d a ha => (hTerm d a ha).1) (fun d a ha => (hTerm d a ha).2)

end TiltedIsing.Impl.RG

end
