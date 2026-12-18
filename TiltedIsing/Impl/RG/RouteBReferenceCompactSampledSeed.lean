-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
public import TiltedIsing.Impl.RG.RouteBReferenceCompactMatchedSeed
public import TiltedIsing.Impl.RG.DensitySampledSelectedBounds
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedDiscPrice
import TiltedIsing.Impl.RG.RouteBReferenceCompactUVReserve
import TiltedIsing.Impl.RG.RouteBReferenceRestoredTranslation
import TiltedIsing.Impl.RG.RouteBReferencePreparedSingletonLaw
import TiltedIsing.Impl.RG.JetKernelTrimAssembly
import TiltedIsing.Impl.Reference.W4UniformChartBounds
import TiltedIsing.Impl.Reference.JointStepGuards

/-! # One compact seed at the sampled shell-control prices -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The selected compact seed uses the spatial and degree prices of the
full ordinary prefix. Its signed marginal stays on the same UV orders. -/
theorem routeBSelectedOrientedMatchedSeed_at_sampledPrice_withAllUV_of_linearHistory
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (widthFloor bWide cap : ℝ) (hw : 0 < widthFloor) (hb : 0 < bWide)
    (hbπ : 2*bWide < Real.pi) (hcap : 0 < cap)
    (hWidth : ∀ w ∈ K, widthFloor ≤ w)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hLinear : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r → ∀ j,
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ M * ‖g‖ ∧ ‖packet7C3ComplexQuartic D j g‖ ≤ M * ‖g‖) :
    ∃ δ > 0, ∃ C : JetFlowConstants, ∃ V : K → RouteBReferenceOrders,
      C.κ ≤ cap ∧ 50 * Real.sqrt C.cΓ ≤ C.ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw' : packet7InitialRadius D / 2 ∈ K,
        let F := V ⟨_, hw'⟩
        F.PinnedViaUV D ∧ (
        ∀ (g : ℝ), ‖g‖ < δ → ∀ L₀, vacuumRatio D g L₀ →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        ∀ c : Fin 3 → Fin 2 → ℂ, ∃ hfin,
        let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
        let B := bulk D (selectedOrdinaryUVEndpoint P i) g
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ n, F f m hf χ α n = 0) ∧
        (∀ j, X.sourcePrepared j [] = (B j).value) ∧
        (∀ e t, X.sourceCarry 0 e t t = c e.2 t) ∧
        (∀ j,
          let σ := infraredScale D.shell j
          ‖nativeStepRatio D g j‖ ≤ 1/201 ∧ nativeDivisor D g j ≠ 0 ∧
          ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
          SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D (nativeStepRatio D g) true j) ∧
          (B j).FiniteAt C.κ C.ρ σ ∧ (C.c₁ / C.cΓ) * ((B j).normAt C.κ C.ρ σ).toReal ≤ 1 / 2) ∧
        ∀ e : Fin 3,
          let σ := infraredScale D.shell 0
          let u (χ : Bool) : ℤˣ := if χ then 1 else -1
          let weight (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
            packet9InitialDensity D g (u χ)
          let I := Bool × MarkedUVPositionIndex 1
          let deg (l : I) := (markedUVPositionLabels D (u l.1)).degree 1 l.2
          let col (l : I) := (markedUVPositionLabels D (u l.1)).colors 1 l.2
          let dirs (l : I) := (markedUVPositionLabels D (u l.1)).directions 1 l.2
          let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
            (markedUVPositionSeed D g (u l.1) 1 l.2).map (fermionRestrict (deg l) 1)
          (Summable fun z : HmsosSampledSourceCoefficient =>
            hmsosSampledSourceDiscWeight C.κ C.ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) ∧
          ∃ J : JetKernel D.shell.p,
            J.FiniteAt C.κ C.ρ σ ∧ J.ReferenceFlavorNeutral ∧
            J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) ∧
            (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n α x)
              (J.value n α x)) ∧
            PlaneLeafSymbolInv D deg col dirs U 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J) := by
  obtain ⟨η, hη, hUVMass⟩ := routeBReferenceOrders_oneSourceMass_of_compactUV K hK hpos
  obtain ⟨cap₀, hcap₀, hPrice⟩ := routeBSelected_seedDiscMass_of_compactRows_at_price
    P bWide η widthFloor hb hbπ hη hw
  obtain ⟨C, d₀, hd₀, hκ, hGram, hBulk⟩ :=
    packet8Density_selectedSampledBulkBounds_of_linearHistory P (lt_min hcap hcap₀) hr hM hLinear
  obtain ⟨a, ha, hDisc⟩ := hPrice C.κ C.ρ C.κ_pos.le (hκ.trans (min_le_right ..)) (zero_lt_one.trans_le C.rho_ge_one)
  obtain ⟨price, hp, γ, hγ, N, hN, hUV⟩ := hUVMass a ha
  obtain ⟨d₁, hd₁, V, hRun⟩ := routeBSelectedOrientedMatchedSeed_withAllUV_on_compactWidths
    P K hK hpos a (s.val^2) bWide ha (pow_pos s.property _) hb hbπ
  refine ⟨min d₀ (min d₁ (γ * s.val^2)), lt_min hd₀ (lt_min hd₁ (mul_pos hγ (pow_pos s.property _))),
    C, V, hκ.trans (min_le_left ..), hGram, ?_⟩
  intro i A D hw' F
  obtain ⟨hAllUV, hRunAt⟩ := hRun i hw'
  refine ⟨hAllUV, ?_⟩
  intro g hg L₀ hVac hRatio c
  have hNorm : ‖(g : ℂ)‖ < min d₀ (min d₁ (γ * s.val^2)) := by
    simpa only [Complex.norm_real] using hg
  have hBounds := hBulk i (g : ℂ) (hNorm.trans_le (min_le_left ..))
  have hz := (hBounds 0).1
  have hDet := packet7W4_selectedChart_discriminant_ge P i
  obtain ⟨hfin, hNeutral, hUV₁, hOrd, hCarry, κ, ρ, hκ', hρ', hMark⟩ :=
    hRunAt hDet g (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) L₀ hVac hz hRatio c
  refine ⟨hfin, hNeutral, hOrd, hCarry, hBounds, ?_⟩
  have hγ' : ‖(g : ℂ) / (packet7C3Parameters D).discriminant‖ ≤ γ := by
    have hDetPos := (pow_pos s.property 2).trans_le hDet
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hDetPos.le]
    exact (div_le_iff₀ hDetPos).mpr ((hg.le.trans ((min_le_right ..).trans (min_le_right ..))).trans
      (mul_le_mul_of_nonneg_left hDet hγ.le))
  have hDiv : ‖(1 + nativeStepRatio D g 0)⁻¹‖ ≤ 2 :=
    (norm_inv_one_add_le_of_small (hz.trans (by norm_num))).trans (by norm_num)
  have hUVmass := hUV D hw' F (fun f hf χ α k => (hUV₁ f hf χ α k).2)
  intro e σ u weight I deg col dirs U
  have hDisc' := hDisc i (hWidth _ hw') g c F hfin price γ hp hDiv hγ'
    (fun f hf χ α k => (hUV₁ f hf χ α k).1) (hUVmass.trans_lt ENNReal.ofReal_lt_top) e
  obtain ⟨_, J, _, hNeu, hSupp, hRead, hInv⟩ := hMark e
  let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
  have hCov := routeBRestoredInitialOrdinaryQuartic_prepared_covariant_of_orderSupport
    A bWide g c F hfin hNeutral hRatio 0
  have hLaw := routeBRestoredInitialOrdinaryQuartic_sourcePrepared_singleton_law A bWide g c F hfin 0
  have hσ : 0 < σ := div_pos D.shell.dStar.property (by positivity)
  obtain ⟨J', hJ', hRead'⟩ := routeB_zeroTransferKernel_exists_of_discMass
    (X.sourcePrepared 0) e hCov hLaw C.κ_pos.le (zero_lt_one.trans_le C.rho_ge_one) hσ hDisc'
  have hJJ : J' = J :=
    JetKernel.ext_value _ _ (funext fun n => funext fun α => funext fun x => (hRead' n α x).unique (hRead n α x))
  exact ⟨hDisc', J, hJJ ▸ hJ', hNeu, hSupp, hRead, hInv⟩

/-- The compact seed and its signed singleton marginal at the prescribed sample price. -/
theorem routeBSelectedOrientedMatchedSeed_at_sampledPrice_of_linearHistory
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    (widthFloor bWide cap : ℝ) (hw : 0 < widthFloor) (hb : 0 < bWide)
    (hbπ : 2*bWide < Real.pi) (hcap : 0 < cap)
    (hWidth : ∀ w ∈ K, widthFloor ≤ w)
    {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hLinear : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < r → ∀ j,
      let D := packet7C3SelectedChart P i
      ‖nativeStepRatio D g j‖ ≤ M * ‖g‖ ∧ ‖packet7C3ComplexQuartic D j g‖ ≤ M * ‖g‖) :
    ∃ δ > 0, ∃ C : JetFlowConstants, ∃ V : K → RouteBReferenceOrders,
      C.κ ≤ cap ∧ 50 * Real.sqrt C.cΓ ≤ C.ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b),
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ hw' : packet7InitialRadius D / 2 ∈ K,
        let F := V ⟨_, hw'⟩
        ∀ (g : ℝ), ‖g‖ < δ → ∀ L₀, vacuumRatio D g L₀ →
        (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
        ∀ c : Fin 3 → Fin 2 → ℂ, ∃ hfin,
        let X := (routeBRestoreInitialOrdinaryQuartic A g (routeBOrientedTaylorRun A bWide g c F hfin)).toPrimitive
        let B := bulk D (selectedOrdinaryUVEndpoint P i) g
        (∀ f m hf χ (α : Fin f → Bool × Bool) ω,
          (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
          ∀ n, F f m hf χ α n = 0) ∧
        (∀ j, X.sourcePrepared j [] = (B j).value) ∧
        (∀ e t, X.sourceCarry 0 e t t = c e.2 t) ∧
        (∀ j,
          let σ := infraredScale D.shell j
          ‖nativeStepRatio D g j‖ ≤ 1/201 ∧ nativeDivisor D g j ≠ 0 ∧
          ‖(nativeDivisor D g j)⁻¹‖ ≤ 17/16 ∧
          SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D (nativeStepRatio D g) true j) ∧
          (B j).FiniteAt C.κ C.ρ σ ∧ (C.c₁ / C.cΓ) * ((B j).normAt C.κ C.ρ σ).toReal ≤ 1 / 2) ∧
        ∀ e : Fin 3,
          let σ := infraredScale D.shell 0
          let u (χ : Bool) : ℤˣ := if χ then 1 else -1
          let weight (χ : Bool) := -c e (referenceLatticeOrientedFlavor D (if χ then 0 else 1)) /
            packet9InitialDensity D g (u χ)
          let I := Bool × MarkedUVPositionIndex 1
          let deg (l : I) := (markedUVPositionLabels D (u l.1)).degree 1 l.2
          let col (l : I) := (markedUVPositionLabels D (u l.1)).colors 1 l.2
          let dirs (l : I) := (markedUVPositionLabels D (u l.1)).directions 1 l.2
          let U (l : I) := (weight l.1 * (nativeDivisor D g 0)⁻¹^(deg l/2)) •
            (markedUVPositionSeed D g (u l.1) 1 l.2).map (fermionRestrict (deg l) 1)
          (Summable fun z : HmsosSampledSourceCoefficient =>
            hmsosSampledSourceDiscWeight C.κ C.ρ σ 0 z * ‖X.sourcePrepared 0 [(0,e)] z.1 z.2.1 z.2.2‖) ∧
          ∃ J : JetKernel D.shell.p,
            J.FiniteAt C.κ C.ρ σ ∧ J.ReferenceFlavorNeutral ∧
            J.ExactMomentumSupport (jetEnlargedSamplingRadius D 0) ∧
            (∀ n α x, HasSum (fun t : Pt => X.sourcePrepared 0 [(selectedPatchFourierCoord t,e)] n α x)
              (J.value n α x)) ∧
            PlaneLeafSymbolInv D deg col dirs U 0 (fun f => (packet7C3SeedPhysicalFactor D f : ℂ)) J := by
  obtain ⟨δ, hδ, C, V, hCap, hGram, hRun⟩ := routeBSelectedOrientedMatchedSeed_at_sampledPrice_withAllUV_of_linearHistory
    P K hK hpos widthFloor bWide cap hw hb hbπ hcap hWidth hr hM hLinear
  exact ⟨δ, hδ, C, V, hCap, hGram, fun i hw' => (hRun i hw').2⟩

end TiltedIsing.Impl.RG.Packet3
