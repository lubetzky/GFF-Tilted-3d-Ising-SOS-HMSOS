-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLocalSeed

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic

/-! # Fréchet chain rule for the actual quartic beta readout -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open ContinuousLinearMap

/-- Differentiate the quartic division in the chart's readout. The
outgoing slope and the incoming quartic each supply a separate term. -/
theorem quarticIncrement_hasFDerivAt_of_readouts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {l z qIn : E → ℂ} {dl dz dq : E →L[ℂ] ℂ} {x : E}
    (hl : HasFDerivAt l dl x) (hz : HasFDerivAt z dz x)
    (hq : HasFDerivAt qIn dq x) (hn : 1 + z x ≠ 0) :
    HasFDerivAt (fun y => quarticIncrement (l y) (z y) (qIn y))
      (((1 + z x) ^ 2)⁻¹ • dl - ((2 * l x) / (1 + z x) ^ 3) • dz - dq) x := by
  let w (y : E) := 1 + z y
  have hw : HasFDerivAt w dz x := hz.const_add 1
  have hi := (hasFDerivAt_inv hn).comp x hw
  have hs := hi.pow 2
  have ht := (hl.mul hs).sub hq
  convert ht using 1
  · ext y
    simp [quarticIncrement, w, div_eq_mul_inv, inv_pow]
  · ext y
    have hne : w x ≠ 0 := hn
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, toSpanSingleton_apply,
      smul_eq_mul, Function.comp_apply, Nat.reduceSub, pow_one, two_nsmul, w] at *
    field_simp
    <;> ring

/-- Coordinate-level transport into the beta field of `D.read`. The action
expansion supplies the derivatives of the two readout coordinates, and
the prescribed history supplies the incoming quartic.

This is the full-slope convention. A residual physical slope parallel to
`D.unitJet` changes the full-slope divisor relative to the divisor.
For physical readouts and derivatives, use `betaAtReferenceRatio` and
`item4_prescribed_hasFDerivAt`. -/
theorem KernelChart.read_beta_hasFDerivAt_of_coordinates
    (D : KernelChart) {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (H : E → Hist j) (B : E → JetKernel D.p) (x : E)
    (dl dz dq : E →L[ℂ] ℂ) :
    let s := infraredScale D.shell (j + 1)
    let l y := (B y).localReadout s |>.quartic
    let z y := ((B y).localReadout s).slope 0 0 / D.unitJet 0 0
    let qIn y := (H y (Fin.last j)).1.2.2
    HasFDerivAt l dl x → HasFDerivAt z dz x → HasFDerivAt qIn dq x → 1 + z x ≠ 0 →
    HasFDerivAt (fun y => (D.read (H y) (B y)).2.2)
      (((1 + z x) ^ 2)⁻¹ • dl - ((2 * l x) / (1 + z x) ^ 3) • dz - dq) x := by
  intro s l z qIn hl hz hq hn
  exact quarticIncrement_hasFDerivAt_of_readouts hl hz hq hn

/-- The running local carry has an exact signed readout at the outgoing
shell, even when its raw position norm grows at low scales. -/
theorem KernelChart.sineLocalMark_carry_localReadout
    (D : KernelChart) (hD : D.loc = .sine) {j : ℕ} (H : Hist (j + 1))
    (m : SineLocalMark) (c : ℂ) :
    let ζ := 1 + KernelChart.z H
    let s := infraredScale D.shell (j + 1)
    let t := infraredScale D.shell (j + 2)
    let v := sineLocalMarkCoordinates ζ m c
    ((D.sineLocalMarkKernel H m c).normalize ζ).localReadout t =
      ⟨fun w => (↑(s / t) : ℂ) * (ζ⁻¹ * v.nu w), fun w a => ζ⁻¹ * v.slope w a,
        ζ⁻¹ ^ 2 * v.quartic⟩ := by
  intro ζ s t v
  rw [D.sineLocalMarkKernel_eq_embed hD, D.sineEmbed_normalize_shift hD,
    D.sineEmbed_localReadout hD]

end TiltedIsing.Impl.RG.Packet3
