-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticMeshLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryMovingCut

/-! # Signed kinetic comparison for moving auxiliary cuts -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- Weighted variation convergence of moving raw rows transfers to the
undivided signed kinetic read at their plane limit. -/
theorem NativePositionTrim.rawKinetic_tendsto_planeContact_of_weightedVariation
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ : ℝ) (hκ : 0 < κ)
    {f : ℕ} (hf : 0 < f) (he : Even f) {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f 0 dirs) (β : Fin f → Bool × Bool)
    (U : {B : ℝ // 0 < B} → VM f 0) (V : VM f 0)
    [∀ B, IsFiniteMeasure (U B).variation] [IsFiniteMeasure V.variation] :
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^j)⁻¹
    let Δ := (packet7C3Parameters D).sqrtDisc
    let a : ℂ := ((Real.sqrt ((c/2)^3 * Δ))⁻¹ : ℝ)
    let T (B : {B : ℝ // 0 < B}) := c/2*B.val
    let hT (B : {B : ℝ // 0 < B}) : Fact (0 < T B) :=
      ⟨mul_pos (packet7InitialRadius_half_pos D) B.property⟩
    let l : Filter {B : ℝ // 0 < B} := comap Subtype.val atTop
    (∫⁻ x, referencePlanar_steinerWeight κ (R • x) ∂V.variation) < ⊤ →
    Tendsto (fun B =>
      letI : Fact (0 < R*T B) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _)) (hT B).out⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T B) κ (R • x) ∂(U B - V).variation) l (𝓝 0) →
    Tendsto (fun B =>
      letI := hT B
      nativeKineticTestTwo c B.val (nativeSuccessorPairedJetWord c B.val (T B) a β dirs (U B))) l
      (𝓝 ((Δ : ℂ) * (Complex.I * nativePositionContactAmplitude trim
        nativePositionTrimGeometryP β 1 V (nativePositionKineticLabel true 1)))) := by
  intro c R Δ a T hT l hV hLim
  have hSub := nativePositionRawKinetic_sub_tendsto_of_weightedVariation D j κ hκ hf he trim β U
    (fun _ => V) hLim
  have hPlane := trim.rawKinetic_tendsto_planeContact D j κ hκ hf β V hV
  simpa only [sub_add_cancel, zero_add] using hSub.add hPlane

end TiltedIsing.Impl.Reference.Packet7R1
