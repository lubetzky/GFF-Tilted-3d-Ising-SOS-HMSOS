-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCanonicalOrdinarySymbol
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSampledSeed
import TiltedIsing.Impl.RG.RouteBReferenceBulkReceivingFinite
import TiltedIsing.Impl.RG.RouteBReferenceBulkSupport
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonalZero

/-! # The ordinary native symbols at the compact Route B bulk prices -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

/-- The same sampled bulk caps used for the compact Route B run supply
all ordinary symbol inputs through the receiving history. -/
theorem routeB_selectedOrdinaryTrack_symbol_of_compactBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ cap a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < cap ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (κ A : ℝ)
      (C : JetFlowConstants), 0 < κ → κ ≤ cap → 0 < A →
      a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 → 50 * Real.sqrt C.cΓ ≤ C.ρ →
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let B := bulk D (selectedOrdinaryUVEndpoint P i) g
      let base := nativePositionOrdinaryTrackSeedLabels
      let L (j : ℕ) := (nativePositionTrackLabels base j).2
      let U := nativePositionPlaneTrack base D g 1 0 (selectedOrdinaryUVSeedWords P i g)
      let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
      (∀ j, let σ := infraredScale D.shell j
        ‖z j‖ ≤ 1/201 ∧ nativeDivisor D g j ≠ 0 ∧ ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
        SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D z true j) ∧
        (B j).FiniteAt C.κ C.ρ σ ∧ (C.c₁ / C.cΓ) * ((B j).normAt C.κ C.ρ σ).toReal ≤ 1/2) →
      (packet7C3SampledOrdinarySeed D (selectedOrdinaryUVEndpoint P i g) (1 + z 0)).ExactMomentumSupport
        (jetEnlargedSamplingRadius D 0) →
      (∀ j, let R := ((2 : ℝ)^j)⁻¹
        let E := nativeJetPlaneFamilyMass ((L j).degree 0) κ A R R ((L j).directions 0) (U j 0)
        E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
      (∀ j l, PlaneFlavourNeutral D ((L j).colors 0 l) ∨ U j 0 l = 0) →
      PlaneLeafSymbolInv D ((L 0).degree 0) ((L 0).colors 0) ((L 0).directions 0) (U 0 0) 0 c (B 0) →
      ∀ j, PlaneLeafSymbolInv D ((L j).degree 0) ((L j).colors 0) ((L j).directions 0) (U j 0) j c (B j) := by
  obtain ⟨θ, Γ, cap, a, hθ, hΓ, hcap, ha, hSymbol⟩ := routeB_selectedOrdinaryTrack_symbol_of_activity_and_bulkBounds P
  refine ⟨θ, Γ, cap, a, hθ, hΓ, hcap, ha, ?_⟩
  intro i g κ A C hκ hκCap hA haA hA4 hΓ4 hGram D z B base L U c hBounds hSeed hAct hNeutral hBase
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_, hSharp⟩ := compactDiagonal_gramReserves hρ hGram
  have hReserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    simpa only [norm_one, mul_one] using hSharp (1 : ℂ) (by simp)
  have hRad (j : ℕ) : ‖z j‖ ≤ 1/201 := (hBounds j).1
  have hShell (j : ℕ) := (hBounds j).2.2.2.1.1.2
  have hFinite (j : ℕ) := (hBounds j).2.2.2.2.1
  have hSmall (j : ℕ) := (hBounds j).2.2.2.2.2.trans (show (1/2 : ℝ) ≤ 1 by norm_num)
  let q := C.c₁ / C.cΓ
  have hq : 0 < q := div_pos C.c₁_pos C.cΓ_pos
  let x := (1/2)/q
  have hx : 0 ≤ x := div_nonneg (by norm_num) hq.le
  have hqX : q*x ≤ 1 := by
    dsimp only [x]
    rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    norm_num
  have hNorm (j : ℕ) : (B j).normAt C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_toReal (hFinite j).ne]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact (hBounds j).2.2.2.2.2)
  have hExact (j : ℕ) := (routeB_bulk_exactMomentumSupport_of_shellBounds D
    (selectedOrdinaryUVEndpoint P i) g C.κ_pos hρ hx hqX hSeed hRad hSharp hShell hNorm j).1
  refine hSymbol i g hκ hκCap hA haA hA4 hΓ4 C.κ_pos hρ hReserve
    (fun j => (hRad j).trans (by norm_num))
    (fun j => ⟨(hBounds (j+1)).2.1, (hBounds (j+1)).2.2.1.trans (by norm_num)⟩)
    hAct hShell (fun j => ⟨hExact j, hFinite j, hSmall j⟩) ?_ hNeutral hBase
  intro j
  exact routeB_bulk_integration_finiteAt_succ_of_bounds D (selectedOrdinaryUVEndpoint P i) g j
    C.κ C.ρ C.c₁ C.cΓ C.κ_pos hρ C.c₁_pos C.cΓ_pos ((hRad (j+1)).trans (by norm_num))
    hSharp (hShell j).some (hFinite j) (hFinite (j+1)) (hSmall j)

end TiltedIsing.Impl.Reference.Packet7R1
