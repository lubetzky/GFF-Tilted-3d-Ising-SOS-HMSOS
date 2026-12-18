-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensitySelectedEnvelopeCaps
public import TiltedIsing.Impl.RG.DensitySingletonValueEnvelope
import TiltedIsing.Impl.RG.CriticalFlowNativeOuterCaps

/-! # Corrected value envelopes on the selected native shell -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51
open scoped NNReal

/-- The selected germ and the exact first native scale give the uniform
source radius and the value envelope at the counted weights. -/
theorem P188.Selection.CorrectedDensityEnvelope.singletonEnvelopeAlong
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {support : P188.Pos} {P : P188.Selection F W support} {C : JetFlowConstants}
    (H : P.CorrectedDensityEnvelope C)
    {κ : ℝ} (hκ : 0 ≤ κ) (hκC : κ ≤ C.κ / 8) :
    ∃ (a K : P188.Pos) (R : ℝ≥0), 0 < R ∧
      P188.Along P fun _ T =>
        P188.Corrected T a ⟨1, one_pos⟩ K R ∧
        ∀ r : Fin 3, HmsosSampledSourceValueEnvelope
          (fun t => T.sourceField (E := {(0, r)}) (fun _ => t)) ((R : ℝ) / 4)
          (hmsosSampledSourceDiscWeight κ C.ρ (infraredScale T.native.shell 0) 0) := by
  obtain ⟨hDegree, a, K, R, hR, hSpace, hAt⟩ := H
  have hRoot := (le_mul_of_one_le_left (Real.sqrt_nonneg (P.s.val / 2)) C.rho_ge_one).trans hDegree
  have hScale : P.s.val / 2 ≤ 1 := by
    simpa only [one_pow] using (Real.sqrt_le_iff.mp hRoot).2
  refine ⟨a, K, R, hR, ?_⟩
  unfold P188.Along at hAt ⊢
  filter_upwards [hAt] with β hAt
  intro hb ξ i sites
  let T := P188.run P β hb ξ i sites
  have hs : infraredScale T.native.shell 0 = P.s.val / 2 := T.nativeScale_zero_eq
  have hadd : κ * Real.sqrt (P.s.val / 2) ≤ a.val :=
    (mul_le_mul_of_nonneg_right hκC (Real.sqrt_nonneg _)).trans hSpace
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  refine ⟨hAt hb ξ i sites, fun r => ?_⟩
  rw [hs]
  exact T.singletonValueEnvelope_of_corrected hR (hAt hb ξ i sites) hκ hρ
    (half_pos P.s.property) hScale hadd hDegree r

end TiltedIsing.Impl.RG
