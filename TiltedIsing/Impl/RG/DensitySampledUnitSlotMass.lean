-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityOuterBranchingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource

import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceLocalReindex

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The incoming marked disc mass gives absolute summability over both
retained positions and the colours of a fixed marked branching slot.
This is the row needed to move the marked vertex to the native root. -/
theorem sourceRGRawMarkedSlot_summable_norm_of_discMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ ρ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hρ : 0 < ρ)
    (hReserve : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (hSmall : (c₁ / cΓ) * (V.normAt κ ρ s).toReal ≤ 1 / 2)
    (U : Raw) (hU : Summable fun z : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 z * ‖U z.1 z.2.1 z.2.2‖)
    (w w' : Fin 2) (e : CoefficientRgEdge) (r : ℕ) (v : Fin (r + 2)) :
    Summable fun z : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r + 2) =>
      ‖sourceRGRawColorContraction g (r + 2) z.2
        (Function.update (fun _ => V.value) v U) 2
        ![(jetBlackLabel w, JetMultiIndex.zero), (jetWhiteLabel w', JetMultiIndex.zero)]
        (fun t => z.1 t + anchor e)‖ := by
  obtain ⟨hMass, _⟩ := sourceRGRawLocalSeries_le_of_correctionMass G hρ 1
    (by simpa only [inv_one, norm_one] using hReserve) V hV hSmall U w w' hU
  obtain ⟨hJoint, _⟩ :=
    sourceRGRawCanonicalLocalTerm_summable_of_countedMass g 1 V.value U w w' hMass
  let E (z : (Fin 2 → Pt) × JetKernelOneStepColorDatum (r + 2)) :
      (Σ t : ℕ, Σ _ : JetKernelOneStepColorDatum (t + 2), Fin (t + 2)) × (Fin 2 → Pt) :=
    (⟨r, z.2, v⟩, fun t => z.1 t + anchor e)
  have hE : Function.Injective E := by
    intro x y h
    have hSlot : (⟨x.2, v⟩ : Σ _ : JetKernelOneStepColorDatum (r + 2), Fin (r + 2)) =
        ⟨y.2, v⟩ := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst h)).2
    apply Prod.ext
    · funext t
      exact add_right_cancel (congrFun (congrArg Prod.snd h) t)
    · exact congrArg Sigma.fst hSlot
  have hFactor : ‖((r + 2).factorial : ℂ)⁻¹‖ ≠ 0 := by
    simp [Nat.factorial_ne_zero]
  refine (summable_mul_left_iff hFactor).mp ((hJoint.comp_injective hE).congr ?_)
  intro z
  change ‖sourceRGRawCanonicalLocalTerm g 1 V.value U w w' (E z)‖ = _
  simp only [sourceRGRawCanonicalLocalTerm, E, inv_one, one_mul, norm_mul]

end TiltedIsing.Impl.RG.Packet3
