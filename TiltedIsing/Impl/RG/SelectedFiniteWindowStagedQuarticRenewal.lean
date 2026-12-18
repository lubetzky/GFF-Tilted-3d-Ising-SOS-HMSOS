-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPrefixForcing
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedQuarticBootstrap

/-! # The quartic bootstrap at the next endpoint of a grouped prefix -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The current grouped difference supplies the last forcing term in
the quartic bootstrap. The outgoing quartic is bounded before either
grouped successor or the outgoing auxiliary rows are constructed. -/
theorem selectedStagedQuartic_cap_succ_of_groupedPrefix_and_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ : ℝ, ∃ T : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ T < ⊤ ∧
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 2*planeRhoFloor support ≤ ρ → 16*Real.sqrt Γ ≤ ρ →
      ∃ C ≥ (0 : ℝ),
      ∀ (A F Cflat rFlat : ℝ), 0 ≤ A → 0 ≤ F → 0 ≤ Cflat → 0 < rFlat →
      ∃ ε η d K : ℝ, 0 < ε ∧ ε < rFlat ∧ 0 < η ∧ 0 < d ∧ 0 ≤ K ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (M j : ℕ)
        (q : ℕ → ℂ) (v pure : ∀ p : SectorWord 0, VM p.1 0) (x δ : ℝ≥0∞),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g
        let U := finiteWindowOrdinaryAsPlaneWords v
        let mass := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
          (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1)
        let σ := (2 : ℝ)^(-(3/4 : ℝ))
        let τ := (2 : ℝ)^(-(1/2 : ℝ))
        let lq : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
        let lz := nativePositionKineticLabel true 1
        let cut (ζ : ℂ) (lab : NativePositionLocalLabel 0) :=
          finiteWindowGroupedPlaneOrdinaryContact w.D (z j) ζ j U lab
        |g| < d → ‖q 0‖ ≤ A*|g| → ‖z 0‖ ≤ F*|g| →
        (∀ k ≤ j, ‖q k‖ ≤ ε ∧ ‖z k‖ ≤ η) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
        (∀ k < j,
          ‖z (k+1) - criticalComplexPrefixScalar w.D k (fun l => q l, fun l => z l)‖ ≤ F*|g| *σ^k ∧
          ‖(q (k+1) - q k) - coefficientRgPrescribedReferencePrefixBeta w.D k
            (fun l => q l, fun l => z l)‖ ≤ F*|g| *σ^k) →
        (∀ k ≤ j, ‖coefficientRgComplexReferencePrefixBeta w.D k (fun _ => q k)‖ ≤
          Cflat*‖q k‖^2*τ^k) →
        x < ⊤ → T*x ≤ 1/2 → δ < ⊤ → mass v ≤ x → mass pure ≤ x → mass (v-pure) ≤ δ →
        C*δ.toReal ≤ F*|g| *σ^j →
        (∀ p : SectorWord 0, ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
          v p = pure p) →
        StagedOrdinaryPurePlaneData w.D q z j pure → Summable (cut 1 lq) → Summable (cut 1 lz) →
        q (j+1) = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 *
          ((∑' p, cut (1+z (j+1)) lq p) - finiteWindowKineticContacts (z (j+1)) 0 lq) →
        Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B))
          atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D (z j) j U p)) →
        ‖q (j+1)‖ ≤ K*|g| ∧
        ‖z (j+1) - criticalComplexPrefixScalar w.D j (fun l => q l, fun l => z l)‖ ≤ F*|g| *σ^j ∧
        ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta w.D j
          (fun l => q l, fun l => z l)‖ ≤ F*|g| *σ^j := by
  obtain ⟨Γ,κ₀,εF,T,hΓ,hκ₀,hεF,hT,HF⟩ := selectedStagedQuartic_prefixForcing_of_groupedMass P
  refine ⟨Γ,κ₀,T,hΓ,hκ₀,hT,?_⟩
  intro κ ρ hκ hκcap hρFloor hρ
  obtain ⟨C,hC,HF⟩ := HF κ ρ hκ hκcap hρFloor hρ
  refine ⟨C,hC,?_⟩
  intro A F Cflat rFlat hA hF hFlat hrFlat
  obtain ⟨εB,η,d,K,hεB,hεFlat,hη,hd,hK,HB⟩ :=
    selectedPrescribedQuartic_cap_of_guardedForcing_and_flatBeta P A F Cflat rFlat hA hF hFlat hrFlat
  refine ⟨min εF εB,η,d,K,lt_min hεF hεB,(min_le_right ..).trans_lt hεFlat,hη,hd,hK,?_⟩
  intro i g L hL M j q v pure x δ w z U mass σ τ lq lz cut hg hq₀ hz₀ hPrefix hz hPast hFlatPrice
    hx hSmall hδ hv hp hDiff hDiffPrice hSame hData hSumQ hSumZ hNext hLimit
  obtain ⟨hZ,hQ⟩ := HF i g L hL M j q v pure x δ
    (fun k hk => (hPrefix k hk).1.trans (min_le_left ..)) hz hx hSmall hδ hv hp hDiff
    hSame hData hSumQ hSumZ hNext hLimit
  have hZ' := hZ.trans hDiffPrice
  have hQ' := hQ.trans hDiffPrice
  have hNorm : ‖(g : ℂ)‖ = |g| := Complex.norm_real _
  refine ⟨?_,hZ',hQ'⟩
  rw [← hNorm]
  apply HB i q z (g : ℂ) (j+1) (by rwa [hNorm]) (by rwa [hNorm]) (by rwa [hNorm])
    (fun k hk => (hPrefix k (Nat.le_of_lt_succ hk)).2) _ _ (j+1) le_rfl
  · intro k hk _
    rw [hNorm]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h | rfl
    · exact hPast k h
    · exact ⟨hZ',hQ'⟩
  · intro k hk _
    exact hFlatPrice k (Nat.le_of_lt_succ hk)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
