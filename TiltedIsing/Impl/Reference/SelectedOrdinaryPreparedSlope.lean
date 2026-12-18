-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.C3SelectedFamily
import TiltedIsing.Impl.Reference.SelectedFirstCenteredReadout
import all TiltedIsing.Impl.Reference.ReceivingContractions
import all TiltedIsing.Impl.Reference.FreeRun
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRetainedReadout
import Mathlib.Tactic

/-! # The quadratic slopes after native kinetic absorption -/

public section

open Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

private theorem prepared_twoPointKernel (P : GMT20Parameters) {c L : ℝ}
    (hL : 0 < L) (z : ℂ) (V : Alg (irDim c L))
    {n : ℤ × ℤ} (hn : n ∈ irModes c L) (w : ℤˣ) :
    twoPointKernel c L (gmt20NativeShellInput P c L z V) n w =
      (1 + z)⁻¹ * (twoPointKernel c L V n w -
        ((adaptedMode L n).1 * (z * Complex.I * P.sqrtDisc) +
          (adaptedMode L n).2 * (-z * ((w : ℤ) : ℂ) * P.sqrtDisc))) := by
  classical
  let a := (1+z)⁻¹
  let K := localQuadratic c L (fun _ => 0) (fun w =>
    (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
  let i := irEquiv c L (⟨n, hn⟩, w)
  have hcard : ({phiIdx i false, phiIdx i true} : Finset _).card = 2 := by
    simp [ne_of_lt (phiIdx_false_lt_true i)]
  have hscale (Y : Alg (irDim c L)) :
      twoPointKernel c L (rescaleEven a Y) n w = a * twoPointKernel c L Y n w := by
    rw [twoPointKernel, dite_eq_left hn, twoPointKernel, dite_eq_left hn]
    change (L : ℂ)^2 * -((basis _).coord _ (rescaleEven a Y)) =
      a * ((L : ℂ)^2 * -((basis _).coord _ Y))
    rw [coord_rescaleEven, show irEquiv c L (⟨n,hn⟩,w) = i from rfl, hcard]
    norm_num
    ring
  change twoPointKernel c L (rescaleEven a (V-K)) n w = _
  rw [hscale, sub_eq_add_neg, ← neg_one_smul ℂ K, twoPointKernel_add_smul,
    twoPointKernel_localQuadratic c hL _ _ hn]
  dsimp [a]
  ring

/-- The two native prepared slopes are the original four-mode slopes
minus the scalar kinetic jet, followed by one inverse field divisor. -/
theorem nativeShellInput_finiteGrad_eq (P : GMT20Parameters) {c L : ℝ}
    (hc : 0 < c) (hL : 0 < L) (hsize : 2 * Real.pi / c ≤ L)
    (z : ℂ) (V : Alg (irDim c L)) (w : ℤˣ) :
    (finiteLocalValues c L (gmt20NativeShellInput P c L z V)).grad w =
      ((1+z)⁻¹ * ((finiteLocalValues c L V).grad w).1 -
        (1+z)⁻¹ * (z * Complex.I * P.sqrtDisc),
       (1+z)⁻¹ * (((finiteLocalValues c L V).grad w).2 +
        z * ((w : ℤ) : ℂ) * P.sqrtDisc)) := by
  have hcorner := minimalModes_mem_lowShellModes_of_dyadic_size c hc hL 0
    (by simpa using hsize)
  have h00 := (hcorner (0,0) (by simp)).choose
  have h10 := (hcorner (-1,0) (by simp)).choose
  have h01 := (hcorner (0,-1) (by simp)).choose
  have h11 := (hcorner (-1,-1) (by simp)).choose
  let a := (1+z)⁻¹
  let G (w : ℤˣ) : ℂ × ℂ := (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc)
  let K := localQuadratic c L (fun _ => 0) G
  have hk := (finiteLocalValues_localQuadratic c hL (fun _ => 0) G h00 h10 h01 h11 w).2
  have hpoint (n : ℤ × ℤ) (hn : n ∈ irModes c L) :
      twoPointKernel c L (gmt20NativeShellInput P c L z V) n w =
        a * (twoPointKernel c L V n w - twoPointKernel c L K n w) := by
    rw [prepared_twoPointKernel P hL z V hn w, twoPointKernel_localQuadratic c hL _ _ hn]
    simp [G, a]
  have he :
      (finiteLocalValues c L (gmt20NativeShellInput P c L z V)).grad w =
        (a * (((finiteLocalValues c L V).grad w).1 - ((finiteLocalValues c L K).grad w).1),
         a * (((finiteLocalValues c L V).grad w).2 - ((finiteLocalValues c L K).grad w).2)) := by
    simp only [finiteLocalValues, hpoint (0,0) h00, hpoint (-1,0) h10,
      hpoint (0,-1) h01, hpoint (-1,-1) h11]
    apply Prod.ext <;> dsimp <;> ring
  rw [he, hk]
  simp [G, a, mul_sub, sub_neg_eq_add]

/-- The native absorption cancels the plus second slope whenever that
component has a thermodynamic limit. This uses the limit defining the
actual ratio and holds at every receiving depth. -/
theorem nativeShellInput_preparedGradTwo_tendsto_zero_of_rawLimit
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {J : ℂ} :
    let c := packet7InitialRadius D
    let Q := packet7C3Parameters D
    let z := nativeStepRatio D g j
    let V := gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g j
    Tendsto (fun L : ℝ => ((finiteLocalValues c L (V L)).grad 1).2) atTop (𝓝 J) →
      Tendsto (fun L : ℝ => ((finiteLocalValues c L (gmt20NativeShellInput Q c L z
        (V L))).grad 1).2) atTop (𝓝 0) := by
  intro c Q z V hlim
  have hz : z = -J / (Q.sqrtDisc : ℂ) := by
    change -(limUnder atTop (fun L : ℝ => ((finiteLocalValues c L (V L)).grad 1).2)) /
      (Q.sqrtDisc : ℂ) = _
    rw [hlim.limUnder_eq]
  have hcancel : J + z * (Q.sqrtDisc : ℂ) = 0 := by
    have hΔ : (Q.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Q.sqrtDisc_pos.ne'
    rw [hz, div_mul_cancel₀ _ hΔ, add_neg_cancel]
  have Hlim := (hlim.add_const (z * (Q.sqrtDisc : ℂ))).const_mul ((1+z)⁻¹)
  rw [hcancel, mul_zero] at Hlim
  apply Hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (2 * Real.pi / c)] with L hL hsize
  rw [nativeShellInput_finiteGrad_eq Q (packet7Radius_pos D) hL hsize]
  norm_num only [Units.val_one, Int.cast_one, mul_one]
  rfl

/-- The prepared plus second slope at depth one vanishes in the plane
on the common disc of the selected first-successor kinetic limit. -/
theorem selectedNativeFirstSuccessor_preparedGradTwo_tendsto_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let z := nativeStepRatio D g 1
      Tendsto (fun L : ℝ => ((finiteLocalValues c L (gmt20NativeShellInput Q c L z
        (gmt20NativePotential Q packet7C3UVProfile c packet7Gaussian g 1 L))).grad 1).2)
        atTop (𝓝 0) := by
  obtain ⟨d, C, hd, hC, H⟩ := selectedNativeFirstSuccessor_kinetic_limit P
  refine ⟨d, hd, ?_⟩
  intro i g hg
  obtain ⟨v, hv, _⟩ := H i g hg
  apply nativeShellInput_preparedGradTwo_tendsto_zero_of_rawLimit (J := v)
  simpa only [nativeKineticTestTwo_eq_grad] using hv

end TiltedIsing.Impl.Reference.Packet7R1
