-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticRestartLinear
import all TiltedIsing.Impl.Reference.C3WardUVKineticVolume
import all TiltedIsing.Impl.Reference.C3WardGuardedPrefix
import all TiltedIsing.Impl.Reference.C3WardEven
import all TiltedIsing.Impl.Reference.GMT20UVProjectedLog
import Mathlib.Analysis.Calculus.Deriv.Mul
import TiltedIsing.Impl.Reference.C3QuarticRestartDerivative
import TiltedIsing.Impl.Reference.C3QuarticNativeStep
import TiltedIsing.Impl.Reference.C3WardUVDiscGuard
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout
import Mathlib.Tactic

/-! # The whole linear coefficient of the native UV restart at fixed period -/

public section

open Filter Metric
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- At every sufficiently large period the actual UV restart has a common
linear coefficient for all its exterior readouts. It has degree at most
four and its raw quartic is one in physical coupling units. -/
theorem packet7C3WardUVRestart_hasDerivAt_on_large_periods (G : AdaptedInfraredCutoffData) :
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∀ᶠ L : ℝ in atTop, ∃ A : Alg (irDim c L),
      (∀ l : Alg (irDim c L) →ₗ[ℂ] ℂ, HasDerivAt (fun g =>
        l (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) (l A) 0) ∧
      (∀ u : Finset (Fin (4*irDim c L)), 4 < u.card → (basis _).coord u A = 0) ∧
      quarticKernel c L A = 1 := by
  classical
  intro c P
  let s := c/2
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  have hc : 0 < c := by dsimp only [s] at hs; linarith
  obtain ⟨R,hR,L₀,N₀,hVac⟩ := packet7C3WardUVVacuum_ne_zero_on_disc G
  filter_upwards [eventually_ge_atTop L₀, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (1/s), wardKinetic_mode_eventually c hc (0,0)] with L hL₀ hL hLen hMode
  have hSide : 1 ≤ s*L := by
    simpa only [mul_comm] using (div_le_iff₀ hs).mp hLen
  let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L
  have hEach (u : Finset (Fin (4*irDim c L))) : ∃ a : ℂ,
      HasDerivAt (fun g => (basis _).coord u (V g)) a 0 ∧ (4 < u.card → a = 0) := by
    by_cases hu : 2 ≤ u.card
    · exact packet7C3WardUVRestart_coord_hasDerivAt G L hL hSide u hu
    refine ⟨0, (hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ?_, fun _ => rfl⟩
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with g hg
    by_cases he : u = ∅
    · subst u
      exact wardRestart_scalar_zero_of_uvGuard P packet7C3UVProfile c packet7Gaussian g L
        ((eventually_ge_atTop N₀).mono fun N hN => hVac L hL₀ N hN g hg)
    have hc₁ : u.card = 1 := by
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
      omega
    have hsign := (wardSign_actualStart G g L 1 1 (fun _ => 0) (fun _ => 0)).1
    exact wardSign_even_coord hsign u (by simp [hc₁])
  choose a ha hDegree using hEach
  let A : Alg (irDim c L) := ∑ u, a u • basis _ u
  have hcoord (u : Finset (Fin (4*irDim c L))) : (basis _).coord u A = a u :=
    coord_sum_scaled_basis a u
  have hAll (l : Alg (irDim c L) →ₗ[ℂ] ℂ) :
      HasDerivAt (fun g => l (V g)) (l A) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun u _ =>
      (ha u).mul_const (l (basis _ u))
    have hexpand (Y : Alg (irDim c L)) :
        (∑ u, (basis _).coord u Y * l (basis _ u)) = l Y := by
      simp only [← smul_eq_mul, ← map_smul, ← map_sum, Module.Basis.coord_apply,
        Module.Basis.sum_repr]
    simpa only [hexpand, A, map_sum, map_smul, smul_eq_mul] using h
  refine ⟨A,hAll,fun u hu => (hcoord u).trans (hDegree u hu),?_⟩
  let u := (quadSet (irEquiv c L (⟨(0,0),hMode⟩,1))
    (irEquiv c L (⟨(0,0),hMode⟩,-1))).map (phiEmb _)
  let l : Alg (irDim c L) →ₗ[ℂ] ℂ := (((L : ℂ)^2)^u.card / (L : ℂ)^2) • (basis _).coord u
  have hread (Y : Alg (irDim c L)) : l Y = quarticKernel c L Y := by
    rw [quarticKernel_eq_weighted c Y hMode]
    simp only [l, u, LinearMap.smul_apply, smul_eq_mul, Finset.card_map]
  have hA := (hAll l).congr_of_eventuallyEq (Eventually.of_forall fun g => (hread (V g)).symm)
  exact (hread A).symm.trans
    (hA.unique (packet7C3WardUVRestart_quartic_hasDerivAt G L hL hSide hMode))

/-- On the selected C.3 chart, the raw quartic still has unit coupling
derivative after the first actual absorbed shell, at all sufficiently
large periods. The kinetic ratio is the native plane readout. -/
theorem packet7C3WardNativeDepthOne_quartic_hasDerivAt_on_large_periods
    (G : AdaptedInfraredCutoffData) :
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∀ᶠ L : ℝ in atTop, HasDerivAt (fun g => quarticKernel c L
      (gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g 1 L)) 1 0 := by
  intro c P
  let V (g : ℂ) := gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g
  let z (g : ℂ) := P.scalarRatio (limitLocalValues c (V g))
  obtain ⟨R,hR,J,_,hJ,hLim⟩ := packet7C3WardUVRestart_kinetic_tendsto_on_disc G
  have hz : AnalyticAt ℂ z 0 := by
    refine ((hJ 0 (mem_ball_self hR)).neg.div_const (c := (P.sqrtDisc : ℂ))).congr ?_
    filter_upwards [ball_mem_nhds (0 : ℂ) hR] with g hg
    change -J g / (P.sqrtDisc : ℂ) =
      -(limUnder atTop fun L : ℝ => ((finiteLocalValues c L (V g L)).grad 1).2) / (P.sqrtDisc : ℂ)
    rw [(hLim g hg).1.limUnder_eq]
  filter_upwards [packet7C3WardUVRestart_hasDerivAt_on_large_periods G] with L hL
  obtain ⟨A,hA,hDegree,hQuartic⟩ := hL
  rw [← hQuartic]
  exact packet7C3NativePotential_quartic_succ_hasDerivAt_of_input P packet7C3UVProfile c L
    packet7Gaussian 0 A (deriv z 0) hDegree hA hz.differentiableAt.hasDerivAt

end TiltedIsing.Impl.Reference
