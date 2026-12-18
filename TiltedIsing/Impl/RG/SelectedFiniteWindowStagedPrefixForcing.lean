-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedQuarticForcing
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPureSignedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput

/-! # A single forcing price for the actual and pure grouped tables -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The positive-depth forcing pair takes its difference price from the
full grouped table. Its signed pure reads are supplied by the guarded
pure invariant on the same ratio calendar. -/
theorem selectedStagedQuartic_prefixForcing_of_groupedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ ε : ℝ, ∃ T : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ε ∧ T < ⊤ ∧
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 2*planeRhoFloor support ≤ ρ → 16*Real.sqrt Γ ≤ ρ →
      ∃ C ≥ (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (M j : ℕ)
        (q : ℕ → ℂ) (v pure : ∀ p : SectorWord 0, VM p.1 0) (x δ : ℝ≥0∞),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g
        let U := finiteWindowOrdinaryAsPlaneWords v
        let mass := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
          (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1)
        let lq : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
        let lz := nativePositionKineticLabel true 1
        let cut (ζ : ℂ) (lab : NativePositionLocalLabel 0) :=
          finiteWindowGroupedPlaneOrdinaryContact w.D (z j) ζ j U lab
        (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
        x < ⊤ → T*x ≤ 1/2 → δ < ⊤ → mass v ≤ x → mass pure ≤ x → mass (v-pure) ≤ δ →
        (∀ p : SectorWord 0, ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
          v p = pure p) →
        StagedOrdinaryPurePlaneData w.D q z j pure → Summable (cut 1 lq) → Summable (cut 1 lz) →
        q (j+1) = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 *
          ((∑' p, cut (1+z (j+1)) lq p) - finiteWindowKineticContacts (z (j+1)) 0 lq) →
        Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B))
          atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D (z j) j U p)) →
        ‖z (j+1) - criticalComplexPrefixScalar w.D j (fun k => q k, fun k => z k)‖ ≤ C*δ.toReal ∧
        ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta w.D j
          (fun k => q k, fun k => z k)‖ ≤ C*δ.toReal := by
  obtain ⟨ΓS,κS,εS,t,hΓS,hκS,hεS,ht,HS⟩ := selectedStagedPure_hasSum_contacts_of_guardedPrefix P
  obtain ⟨θ,ΓF,κF,r,_,hΓF,hκF,hr,HF⟩ := selectedStagedQuartic_forcing_le_of_groupedDifference P
  let Γ := max ΓS ΓF
  let T := t+2*ENNReal.ofReal θ
  refine ⟨Γ,min κS κF,min εS r,T,hΓS.trans (le_max_left ..),lt_min hκS hκF,lt_min hεS hr,
    by dsimp only [T]; finiteness,?_⟩
  intro κ ρ hκ hκcap hFloor hρ
  have hρpos : 0 < ρ := (mul_pos (by norm_num : 0 < (16 : ℝ))
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le (hΓS.trans (le_max_left ΓS ΓF))))).trans_le hρ
  have hWeight (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  obtain ⟨C,hC,HF⟩ := HF κ ρ hκ (hκcap.trans (min_le_right ..)) (hWeight ΓF (le_max_right ..))
  refine ⟨C,hC,?_⟩
  intro i g L hL M j q v pure x δ w z U mass lq lz cut hq hz hx hSmall hδ hv hp hd hSame hPure
    hSumQ hSumZ hNext hLimit
  obtain ⟨hPureQ,hPureZ⟩ := HS i g L hL M j q pure κ ρ x
    (fun k hk => (hq k hk).trans (min_le_left ..)) (fun k hk => hz k (Nat.le_succ_of_le hk))
    hκ (hκcap.trans (min_le_left ..)) hFloor (hWeight ΓS (le_max_left ..)) hx
    ((mul_le_mul' (show t ≤ T from le_self_add) le_rfl).trans hSmall) hp hPure
  obtain ⟨hV,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρpos j v x hx hv
  obtain ⟨hP,_⟩ := ordinaryPlaneWordMass_activity_le κ ρ hρpos j pure x hx hp
  let e (p : SelectedScalarInputWord) : SectorWord 0 := ⟨p.1.val,p.2,Fin.elim0⟩
  have he : Function.Injective e := by
    rintro ⟨⟨n,hn⟩,p⟩ ⟨⟨m,hm⟩,q⟩ h
    have hnm : n = m := congrArg Sigma.fst h
    subst m
    have hpq : p = q := congrArg Prod.fst (Sigma.mk.inj_iff.mp h).2.eq
    subst q
    rfl
  let price (Y : ∀ p : SectorWord 0, VM p.1 0) (p : SectorWord 0) :=
    nativePositionPlaneLabelMass κ ρ (stagedScale j) (selectedPlaneDirections ∘ p.2.1) (Y p)
  have hPrice (Y : ∀ p : SectorWord 0, VM p.1 0) :
      (∑' p, price Y (e p)) ≤ mass Y := ENNReal.tsum_comp_le_tsum_of_injective he _
  let E := ∑' p : SelectedScalarInputWord, max (price v (e p)) (price pure (e p))
  have hE : E ≤ 2*x := by
    refine (ENNReal.tsum_le_tsum (g := fun p => price v (e p) + price pure (e p)) fun p => ?_).trans ?_
    · exact max_le (le_self_add) (le_add_self)
    · rw [ENNReal.tsum_add,two_mul]
      exact add_le_add ((hPrice v).trans hv) ((hPrice pure).trans hp)
  have hE' : ENNReal.ofReal θ*E ≤ 1/2 := by
    refine (mul_le_mul' le_rfl hE).trans ?_
    rw [show ENNReal.ofReal θ*(2*x) = (2*ENNReal.ofReal θ)*x by ring]
    exact (mul_le_mul' (show 2*ENNReal.ofReal θ ≤ T from le_add_self) le_rfl).trans hSmall
  have hDiff := (hPrice (v-pure)).trans hd
  have hDiffFin := hDiff.trans_lt hδ
  obtain ⟨hZ,hQ⟩ := HF i L hL M g j q U (finiteWindowOrdinaryAsPlaneWords pure)
    (fun k hk => (hq k hk).trans (min_le_right ..)) hz
    (fun p => hV ⟨p.1.val,0,p.2,Fin.elim0⟩) (fun p => hP ⟨p.1.val,0,p.2,Fin.elim0⟩)
    (fun p hp => hSame (e p) hp) hE' hDiffFin hSumQ hSumZ hNext hLimit hPureQ hPureZ
  have hBound := mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hδ.ne hDiff) hC
  exact ⟨hZ.trans hBound,hQ.trans hBound⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
