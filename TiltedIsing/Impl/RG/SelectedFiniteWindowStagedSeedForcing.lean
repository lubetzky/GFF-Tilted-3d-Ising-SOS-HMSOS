-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedQuarticForcing
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPureSignedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneSizeStep

/-! # The depth-zero forcing pair on the two grouped seed tables -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The depth-zero forcing pair uses the sum of the seed prices. This
initializes the forcing bound before the two positive-depth tables
have common relevant words. -/
theorem selectedStagedQuartic_seedForcing_of_groupedMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ Γ κ₀ ε : ℝ, ∃ T : ℝ≥0∞, 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < ε ∧ T < ⊤ ∧
      ∀ κ ρ : ℝ, 0 < κ → κ ≤ κ₀ → 2*planeRhoFloor support ≤ ρ → 16*Real.sqrt Γ ≤ ρ →
      ∃ C ≥ (0 : ℝ),
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L) (M : ℕ)
        (q : ℕ → ℂ) (v pure : ∀ p : SectorWord 0, VM p.1 0) (x : ℝ≥0∞),
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        let z := zAt w g
        let U := finiteWindowOrdinaryAsPlaneWords v
        let mass := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ 1 1
          (fun p => selectedPlaneDirections ∘ p.2.1)
        let lq : NativePositionLocalLabel 0 := .inr nativePositionLocalQuarticColors
        let cut := finiteWindowGroupedPlaneOrdinaryContact w.D (z 0) (1+z 1) 0 U lq
        ‖q 0‖ ≤ ε → (∀ k ≤ 1, ‖z k‖ ≤ 1/201) →
        x ≤ 1 → T*x ≤ 1/2 → mass v ≤ x → mass pure ≤ x →
        StagedOrdinaryPurePlaneData w.D q z 0 pure →
        q 1 = ((packet7C3Parameters w.D).sqrtDisc : ℂ)^2 * ((∑' p, cut p) -
          finiteWindowKineticContacts (z 1) 0 lq) →
        Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g 1 B))
          atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D (z 0) 0 U p)) →
        ‖z 1 - criticalComplexPrefixScalar w.D 0 (fun k => q k, fun k => z k)‖ ≤ C*x.toReal ∧
        ‖(q 1 - q 0) - coefficientRgPrescribedReferencePrefixBeta w.D 0
          (fun k => q k, fun k => z k)‖ ≤ C*x.toReal := by
  obtain ⟨ΓS,κS,εS,tS,hΓS,hκS,hεS,htS,HS⟩ := selectedStagedPure_hasSum_contacts_of_guardedPrefix P
  obtain ⟨BM,ΓM,κM,CM,_,hΓM,hκM,hCM,HM⟩ := finiteWindowStagedPlaneCut_mass_le_of_incomingMass P
  obtain ⟨r,hr,HF⟩ := selectedStagedQuartic_seed_forcing_le_of_pretrimMass P
  let tM := ENNReal.ofReal (2*(BM/ΓM))
  let T := tS+2*tM
  let Γ := max ΓS ΓM
  have htM : tM < ⊤ := ENNReal.ofReal_lt_top
  refine ⟨Γ,min κS κM,min εS r,T,hΓS.trans (le_max_left ..),lt_min hκS hκM,lt_min hεS hr,
    by dsimp only [T]; finiteness,?_⟩
  intro κ ρ hκ hκ₀ hFloor hρ
  have hWeight (G : ℝ) (hG : G ≤ Γ) : 16*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hG) (by norm_num)).trans hρ
  have hρpos : 0 < ρ := (mul_pos (by norm_num : 0 < (16 : ℝ))
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓS))).trans_le (hWeight ΓS (le_max_left ..))
  let a := ρ/2
  have ha := half_pos hρpos
  obtain ⟨F,hF,HF⟩ := HF a ha
  let B := 2+4*CM*tM
  have hB : B < ⊤ := by dsimp only [B]; finiteness
  refine ⟨F*(2*B).toReal,mul_nonneg hF ENNReal.toReal_nonneg,?_⟩
  intro i g L hL M q v pure x w z U mass lq cut hq hz hx hSmall hv hp hData hNext hLimit
  have hxFin := hx.trans_lt ENNReal.one_lt_top
  have hq0 (k : ℕ) (hk : k ≤ 0) : ‖q k‖ ≤ εS := by
    have hk' : k = 0 := by omega
    exact hk'.symm ▸ hq.trans (min_le_left ..)
  have hScale : stagedScale 0 = 1 := by simp [stagedScale]
  obtain ⟨hPureQ,hPureZ⟩ := HS i g L hL M 0 q pure κ ρ x hq0
    (fun k hk => hz k (hk.trans (by decide))) hκ (hκ₀.trans (min_le_left ..))
    hFloor (hWeight ΓS (le_max_left ..)) hxFin
    ((mul_le_mul' (show tS ≤ T from le_self_add) le_rfl).trans hSmall)
    (by simpa only [hScale] using hp) hData
  have hRoot := hWeight ΓM (le_max_right ..)
  have hGram : ΓM ≤ (ρ/4)^2 := by
    rw [← Real.sq_sqrt (zero_le_one.trans hΓM)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) _
  have hz₀ : ‖z 0‖ < 1/4 := (hz 0 (by decide)).trans_lt (by norm_num)
  have hSmallM : tM*(2*x) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [show tM*(2*x) = (2*tM)*x by ring, show (2 : ℝ≥0∞)⁻¹ = 1/2 by simp [one_div]]
    exact (mul_le_mul' (show 2*tM ≤ T from le_add_self) le_rfl).trans hSmall
  have hCutPrice (r : ∀ p : SectorWord 0, VM p.1 0) (h : mass r ≤ x) := by
    have hCut := HM i (z 0) κ a ρ 0 r x hκ.le (hκ₀.trans (min_le_right ..))
      hz₀ ha hρpos (by dsimp [a]; linarith) hGram (by dsimp [a]; linarith) hxFin hSmallM
      (by simpa only [hScale] using h)
    have hxx : x*x ≤ x := (mul_le_mul' (le_refl x) hx).trans_eq (mul_one x)
    refine hCut.trans (show 2*x+CM*tM*(2*x)^2 ≤ B*x from ?_)
    calc
      _ = 2*x+(4*CM*tM)*(x*x) := by ring
      _ ≤ 2*x+(4*CM*tM)*x := add_le_add le_rfl (mul_le_mul' le_rfl hxx)
      _ = B*x := by dsimp only [B]; ring
  have hSum := (add_le_add (hCutPrice v hv) (hCutPrice pure hp)).trans_eq
    (show B*x+B*x = 2*B*x by ring)
  have hFin : 2*B*x < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) hB) hxFin
  obtain ⟨hZ,hQ⟩ := HF i L hL M g κ hκ q U (finiteWindowOrdinaryAsPlaneWords pure) (2*B*x)
    (hq.trans (min_le_right ..)) hz hFin (by simpa only [hScale] using hSum)
    hNext hLimit hPureQ hPureZ
  rw [ENNReal.toReal_mul, ← mul_assoc] at hZ hQ
  exact ⟨hZ,hQ⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
