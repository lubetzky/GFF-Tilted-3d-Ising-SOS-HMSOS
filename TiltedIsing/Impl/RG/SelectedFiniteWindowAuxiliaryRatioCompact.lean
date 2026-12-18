-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowKineticMeshError
public import TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticCompactMoment
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticReadout
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalRatioPlane
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume

/-! # Scale-zero comparison on the iterated period-cutoff tail -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1

/-- On the actual cutoff-first real-period tail, the scale-zero auxiliary
ratio agrees in the limit with the native scale-zero ratio. The compact
width supplies the common moment budget, and it pays all four auxiliary
pair-coordinate series used by the kinetic stencil. -/
theorem finiteWindow_zAt_zero_iteratedRatio_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      ∀ (g : ℝ), ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ →
      ∀ ε > 0, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        ‖zAt ⟨D,L,hL,N⟩ g 0 - nativeStepRatio D (g : ℂ) 0‖ < ε := by
  obtain ⟨γP, hγP, hPhysical⟩ := finiteWindow_physicalSeedRatio_iteratedLimit K hK hpos
  obtain ⟨γM, hγM, hMoment⟩ := finiteWindow_liftQuadraticMoment_tail_on_compact K hK hpos
  refine ⟨min γP γM, lt_min hγP hγM, ?_⟩
  intro D hWidth g hg ε hε
  obtain ⟨M, hM, hSum, hWin⟩ := hMoment D hWidth
  have hS := hSum g (hg.trans_le (min_le_right _ _))
  let c := packet7InitialRadius D
  let P := packet7C3Parameters D
  obtain ⟨hCut, hPlane⟩ := hPhysical D hWidth g (hg.trans_le (min_le_left _ _))
  let Z (L : ℝ) := P.scalarRatio (finiteLocalValues c L
    (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian (g : ℂ) L))
  let E := (Fintype.card (Fin 2 → Bool × Bool) : ℝ) * (6 * Real.pi) *
    (∑' r, ‖(g : ℂ)‖^r * M r) / ‖(P.sqrtDisc : ℂ)‖
  have hE : Tendsto (fun L : ℝ => E / L) atTop (𝓝 0) := tendsto_id.const_div_atTop E
  have hThird : 0 < ε/3 := by positivity
  have hErr : ∀ᶠ L : ℝ in atTop, E / L < ε/3 :=
    (Metric.tendsto_nhds.mp hE _ hThird).mono fun L h => by
      rw [Real.dist_eq, sub_zero] at h
      exact (le_abs_self (E / L)).trans_lt h
  have hOut : ∀ᶠ L : ℝ in atTop, ‖Z L - nativeStepRatio D (g : ℂ) 0‖ < ε/3 := by
    simpa only [dist_eq_norm] using Metric.tendsto_nhds.mp hPlane _ hThird
  have hc : 0 < c := by
    have h : 0 < packet7InitialRadius D / 2 := hpos hWidth
    unfold c
    linarith
  let modes : Finset (ℤ × ℤ) := {(0,0),(0,-1),(-1,0),(-1,-1)}
  have hModes : ∀ᶠ L : ℝ in atTop, ∀ n ∈ modes, n ∈ irModes c L :=
    (eventually_all.mpr (fun n : modes => wardKinetic_mode_eventually c hc n)).mono
      fun _ h n hn => h ⟨n, hn⟩
  filter_upwards [hCut, hWin, hErr, hOut, hModes, eventually_ge_atTop (1 : ℝ)]
    with L hCutL hWinL hErrL hOutL hMode hSide
  intro hL
  have hCut' := Metric.tendsto_nhds.mp (hCutL hL) _ hThird
  filter_upwards [hCut', hWinL hL] with N hNear hData
  let w : Window := ⟨D,L,hL,N⟩
  let Y := P.scalarRatio (finiteLocalValues c L (ordinary w g 0 L))
  change dist Y (Z L) < ε/3 at hNear
  have hfinite (r β) := quadraticLift_finite w r hSide β
  have hMass (r : ℕ) (β : Fin 2 → Bool × Bool) :
      let μ := (lift w r (Fin.elim0 : Fin 0 → Bool) β (.inl 0)).plane.map
        (fun x : Pos 2 0 => x (.inl 1) - x (.inl 0))
      (∫⁻ x, 1 + ENNReal.ofReal (‖x‖^2) ∂μ.variation) ≤ ENNReal.ofReal (M r) := hData r β (.inl 0)
  have hPair {B : ℝ} (hB : 0 < B) := finiteWindowSeed_pairSummable_of_displacementMass
    w g M hM hS hfinite hMass hB
  have hSeed : ∀ᶠ B : ℝ in atTop,
      ∀ (n : ℤ × ℤ) (hn : n ∈ irModes c B),
        let a := irEquiv c B (⟨n, hn⟩, (1 : ℤˣ))
        Summable (fun r : ℕ => (g : ℂ)^r * seedCoeff w B r {phiIdx a false, phiIdx a true}) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hB => hPair hB
  have h := finiteWindowSeed_zAt_zero_sub_physicalMesh_le_of_pairSums_and_displacementMass
    w g hSide M hM hS hSeed hMode (hPair hL) hMass
  have hMesh : ‖zAt w g 0 - Y‖ ≤ E / L := by
    refine h.trans_eq ?_
    unfold E
    change ((Fintype.card (Fin 2 → Bool × Bool) : ℝ) * (6 * Real.pi / L)) *
      (∑' r, ‖(g : ℂ)‖^r * M r) / ‖(P.sqrtDisc : ℂ)‖ = _
    ring
  have h₁ : ‖zAt w g 0 - Y‖ < ε/3 := hMesh.trans_lt hErrL
  have h₂ : ‖Y - Z L‖ < ε/3 := by simpa only [dist_eq_norm] using hNear
  have h₃ := norm_add_le (zAt w g 0 - Y) (Y - nativeStepRatio D (g : ℂ) 0)
  have h₄ := norm_add_le (Y - Z L) (Z L - nativeStepRatio D (g : ℂ) 0)
  simp only [sub_add_sub_cancel] at h₃ h₄
  change ‖zAt w g 0 - nativeStepRatio D (g : ℂ) 0‖ < ε
  linarith

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
