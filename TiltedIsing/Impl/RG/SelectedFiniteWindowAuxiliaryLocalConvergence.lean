-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrenceRegularity
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrence
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlaneContactSymmetry
import TiltedIsing.Impl.RG.SelectedFiniteWindowSeedSymmetryClosure
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryVacuumGuard
import TiltedIsing.Impl.RG.FiniteWindowSeedBaseCase
import all TiltedIsing.Impl.RG.SelectedFiniteWindowQuadraticReadout
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import all TiltedIsing.Impl.Reference.SelectedUVStart

/-! # Stopped auxiliary scalar regularity from the ordinary local limits -/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The seed symmetries give the mass and both chiral slopes at any
auxiliary depth once the plus second slope and quartic converge. -/
theorem finiteWindowOrdinary_localValuesConverge_of_slope_and_quartic
    (w : Window) (g : ℝ) (j : ℕ) (hL : 1 ≤ w.L) {a q : ℂ}
    (hSlope : Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D)
      B (ordinary w g j B)) atTop (𝓝 a))
    (hQuartic : Tendsto (fun B : ℝ => (finiteLocalValues (packet7InitialRadius w.D)
      B (ordinary w g j B)).quartic) atTop (𝓝 q)) :
    LocalValuesConverge (packet7InitialRadius w.D) (ordinary w g j) := by
  let c := packet7InitialRadius w.D
  let V := ordinary w g j
  let d (B : ℝ) := ((finiteLocalValues c B (V B)).grad 1).2
  have hd : Tendsto d atTop (𝓝 a) := by
    simpa only [nativeKineticTestTwo_eq_grad] using hSlope
  have hGrad (ω : ℤˣ) : ∀ᶠ B : ℝ in atTop,
      (finiteLocalValues c B (V B)).grad ω = (-Complex.I * d B, ((ω : ℤ) : ℂ) * d B) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    exact finiteWindowOrdinary_finiteGrad_eq_of_auxiliarySeedSymmetry w g B hB j ω
      (finiteWindowAuxiliarySeed_quarterTurn w hL g B hB)
      (finiteWindowAuxiliarySeed_reflection w hL g B hB)
  refine ⟨?_, ?_, ?_, ⟨q, hQuartic⟩⟩
  · intro ω
    refine ⟨0, tendsto_const_nhds.congr' ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with B hB
    have h := finiteWindowOrdinary_meshMass_eq_zero_of_seedQuarterTurn w g B hB j ω
      (finiteWindowAuxiliarySeed_quarterTurn w hL g B hB)
    simpa only [nativePositionQuadraticMeshRead_eq_finiteLocalValues] using h.symm
  · intro ω
    exact ⟨_, (hd.const_mul (-Complex.I)).congr' ((hGrad ω).mono fun _ h => (congrArg Prod.fst h).symm)⟩
  · intro ω
    exact ⟨_, (hd.const_mul ((ω : ℤ) : ℂ)).congr' ((hGrad ω).mono fun _ h => (congrArg Prod.snd h).symm)⟩

/-- The stopped kinetic order prices also provide the auxiliary vacuum
guards. At each positive depth the remaining local input is just the
quartic limit of the actual ordinary family. -/
theorem packet9_scalarHistoryRegularity_of_stoppedOrdinary
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℕ) (hL : 1 ≤ w.L)
    (hTelescope : Packet9TelescopeRegularity w g F H)
    (hDensity : ∀ ω : ℤˣ, packet9InitialDensity w.D g ω ≠ 0)
    (hSeed : ∀ᶠ B : ℝ in atTop, ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)),
      Summable (fun r : ℕ => (g : ℂ) ^ r * seedCoeff w B r S))
    (hSeedLocal : LocalValuesConverge (packet7InitialRadius w.D) (ordinary w g 0))
    (hSeedRatio : 0 < H → ‖zAt w g 0‖ < 1)
    (hStep : ∀ j < H, P267Step w g j)
    (hQuartic : ∀ j < H, ∃ q : ℂ,
      Tendsto (fun B : ℝ => (finiteLocalValues (packet7InitialRadius w.D)
        B (ordinary w g (j+1) B)).quartic) atTop (𝓝 q)) :
    ScalarHistoryRegularity w g F H := by
  refine packet9_scalarHistoryRegularity_of_telescope w g F H hTelescope hDensity hSeed ?_ ?_ ?_
  · intro j hj
    cases j with
    | zero => exact hSeedLocal
    | succ j =>
      have hlt := Nat.lt_of_succ_le hj
      obtain ⟨a, ha⟩ := (finiteWindow_kineticSuccessor_of_p267Step (hStep j hlt)).1
      obtain ⟨q, hq⟩ := hQuartic j hlt
      exact finiteWindowOrdinary_localValuesConverge_of_slope_and_quartic w g (j+1) hL ha hq
  · intro j hj
    have h := hStep j hj
    filter_upwards [h.1, h.2.1] with B hScalar hLog
    exact (finiteWindowAuxiliaryVacuum_ne_zero_of_vacuumLog w g B j hScalar hLog).1
  · intro j hj
    cases j with
    | zero => exact hSeedRatio hj
    | succ j =>
      exact (finiteWindow_kineticSuccessor_of_p267Step (hStep j (Nat.lt_of_succ_lt hj))).2.1.trans_lt (by norm_num)

/-- The lifted quadratic moment price gives the seed slope limit on a
coupling disc chosen before the selected chart. -/
theorem selectedFiniteWindowSeed_slope_tendsto
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∃ a : ℂ, Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D)
          B (ordinary w g 0 B)) atTop (𝓝 a) := by
  let K := Icc (s.val/(4*(1+b*s.val))) (1/2)
  have hK : IsCompact K := isCompact_Icc
  have hpos : K ⊆ Ioi 0 := fun _ hx => (div_pos s.property
    (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg one_pos (mul_nonneg P.hb.le s.property.le)))).trans_le hx.1
  obtain ⟨γ,hγ,H⟩ := finiteWindow_liftQuadraticMoment_tail_on_compact K hK hpos
  have hs : 0 < s.val^2 := pow_pos s.property 2
  refine ⟨γ*s.val^2,mul_pos hγ hs,?_⟩
  intro i g hg
  let D := packet7C3SelectedChart P i
  have hWidth : packet7InitialRadius D/2 ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  obtain ⟨M,hM,hSum,hBud⟩ := H D hWidth
  have hScaled : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ < γ := by
    have hNorm := norm_selected_div_discriminant_le P i (g : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs] at hNorm
    exact hNorm.trans_lt ((div_lt_iff₀ hs).mpr hg)
  filter_upwards [hBud,eventually_ge_atTop (1 : ℝ)] with L hBud hLarge
  intro hL
  filter_upwards [hBud hL] with N hBud
  obtain ⟨a,ha⟩ := finiteWindowSeed_gradTwo_tendsto_of_displacementMass ⟨D,L,hL,N⟩
    g M hM (hSum g hScaled) (fun r β => quadraticLift_finite ⟨D,L,hL,N⟩ r hLarge β)
    (fun r β => hBud r β (.inl 0))
  exact ⟨a,by simpa only [nativeKineticTestTwo_eq_grad] using ha⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
