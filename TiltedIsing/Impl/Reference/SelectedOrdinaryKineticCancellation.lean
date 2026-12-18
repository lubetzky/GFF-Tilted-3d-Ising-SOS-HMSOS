-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryKineticHistoryPointwise
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVKinetic
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.SelectedUVStart
import Mathlib.Tactic

/-! # Cancellation of the inherited kinetic jet in the shell-zero input -/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

private theorem nativeSourceProbe_rescaleEven_same
    (c L : ℝ) (n : ℤ × ℤ) (w : ℤˣ) (z : ℂ) (V : Alg (irDim c L)) :
    nativeSourceProbe c L n w w (rescaleEven z V) = z * nativeSourceProbe c L n w w V := by
  classical
  by_cases hn : n ∈ irModes c L
  · let a := irEquiv c L (⟨n,hn⟩,w)
    let u : Finset (Fin (4*irDim c L)) := {phiIdx a true, phiIdx a false}
    have hcard : u.card = 2 := by simp [u, (phiIdx_false_lt_true a).ne']
    have h := coord_rescaleEven z V u
    rw [hcard, show 2 / 2 = (1 : ℕ) by decide, pow_one] at h
    simp only [nativeSourceProbe, dite_eq_left hn, LinearMap.smul_apply, smul_eq_mul]
    rw [show (basis _).coord _ (rescaleEven z V) = z * (basis _).coord u V from h]
    ring
  · simp [nativeSourceProbe, hn]

/-- A two-leg kinetic test pays exactly one field rescaling. -/
theorem nativeKineticTestTwo_rescaleEven
    (c L : ℝ) (z : ℂ) (V : Alg (irDim c L)) :
    nativeKineticTestTwo c L (rescaleEven z V) = z * nativeKineticTestTwo c L V := by
  simp only [nativeKineticTestTwo, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.add_apply, smul_eq_mul, nativeSourceProbe_rescaleEven_same]
  ring

/-- On the selected complex disc the inherited term in the next kinetic
ratio cancels exactly in the plane. Any kinetic jet generated at the
first absorbed shell has to come from its Wick integration. -/
theorem selectedNativeInitialShellInput_kinetic_tendsto_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d : ℝ, 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
        let D := packet7C3SelectedChart P i
        let Q := packet7C3Parameters D
        let c := packet7InitialRadius D
        let z := nativeStepRatio D g 0
        Tendsto (fun L : ℝ => nativeKineticTestTwo c L (gmt20NativeShellInput Q c L z
          (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L))) atTop (𝓝 0) := by
  let l := s.val / (4 * (1+b*s.val))
  let K := Icc l (1/2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨d, C, hd, _, H⟩ := nativeOrdinaryUVRestart_kinetic_on_compact K isCompact_Icc hpos
  have hs : 0 < s.val ^ 2 := pow_pos s.property 2
  refine ⟨d * s.val^2, mul_pos hd hs, ?_⟩
  intro i g hg D Q c z
  obtain ⟨J, _, hJ⟩ := H D (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hu := norm_selected_div_discriminant_le P i g
  have hJlim := (hJ g (hu.trans_lt ((div_lt_iff₀ hs).mpr hg))).1
  let grad (w : ℤˣ) := (z * Complex.I * (Q.sqrtDisc : ℂ), -z * ((w : ℤ) : ℂ) * (Q.sqrtDisc : ℂ))
  have hRatio : z = -J g / (Q.sqrtDisc : ℂ) := by
    change -(limUnder atTop (fun L : ℝ => ((finiteLocalValues c L
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L)).grad 1).2)) /
        (Q.sqrtDisc : ℂ) = _
    rw [hJlim.limUnder_eq]
  have hKin : (grad 1).2 = J g := by
    change -z * (((1 : ℤˣ) : ℤ) : ℂ) * (Q.sqrtDisc : ℂ) = J g
    rw [hRatio]
    norm_num
    field_simp [Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne']
  have hSub : ∀ᶠ L : ℝ in atTop,
      nativeKineticTestTwo c L (localQuadratic c L (fun _ => 0) grad) = J g := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_nativeKineticModes D] with L hL hMode
    rw [nativeKineticTestTwo_eq_grad, (finiteLocalValues_localQuadratic c hL (fun _ => 0) grad
      (hMode _ (by simp)) (hMode _ (by simp)) (hMode _ (by simp)) (hMode _ (by simp)) 1).2, hKin]
  have hLim : Tendsto (fun L : ℝ => nativeKineticTestTwo c L
      (gmt20NativeUVRestart Q packet7C3UVProfile c packet7Gaussian g L)) atTop (𝓝 (J g)) := by
    simpa only [nativeKineticTestTwo_eq_grad] using hJlim
  have h := (hLim.sub (tendsto_const_nhds (x := J g) :
    Tendsto (fun _ : ℝ => J g) atTop (𝓝 (J g)))).const_mul ((1+z)⁻¹)
  rw [sub_self, mul_zero] at h
  apply h.congr'
  filter_upwards [hSub] with L hL
  rw [gmt20NativeShellInput, nativeKineticTestTwo_rescaleEven, map_sub]
  change _ = (1+z)⁻¹ * (_ - nativeKineticTestTwo c L (localQuadratic c L (fun _ => 0) grad))
  rw [hL]

end TiltedIsing.Impl.Reference.Packet7R1
