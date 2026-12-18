-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedMarkedSectorMass
public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYMixedMass
import TiltedIsing.Impl.Transfer.HmsosSampledExteriorComparisonNorm

/-! # Absolute occurrence mass for multiple marked children -/

public section

namespace TiltedIsing.Impl.RG

/-- The complete occurrence series only reads one degree from each marked child.
Absolute position mass at those degrees therefore suffices for the mixed
majorant. One marked child is the anchor and ordinary children retain their
pinned masses. -/
theorem sourceRGRawCompleteMajorant_of_markedPositionMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ i, 2 ≤ (a.words i).length)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → SourceRGRawKernel) (marked : Finset (Fin (r + 1)))
    (root : Fin (r + 1)) (hroot : root ∈ marked)
    (hordinary : ∀ i, i ∉ marked → ∃ V : JetKernel p, V.FiniteAt κ ρ s ∧ K i = V.value)
    (hmarked : ∀ i, i ∈ marked → Summable (fun y :
      Fin (a.words i).length → JetLeg × (ℤ × ℤ) =>
        ‖K i (a.words i).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖))
    (C : ℝ) (hC : 0 ≤ C) :
    Summable (jetKernelOneStepCompleteMajorant a g.value
      (sourceRGRawMaskedInput a mask K) C (fun _ _ => 1)) := by
  let L (i : Fin (r + 1)) :=
    if i ∈ marked then sourceRGRawSector (K i (a.words i).length) else K i
  have hInputs : sourceRGRawMaskedInput a mask L = sourceRGRawMaskedInput a mask K := by
    funext i α x
    by_cases hi : i ∈ marked
    · simp only [sourceRGRawMaskedInput, L, if_pos hi, sourceRGRawSector, dite_true]
    · simp only [sourceRGRawMaskedInput, L, if_neg hi]
  rw [← hInputs]
  apply sourceRGRawCompleteMajorant_of_mixed_discMass
    (G.lowerRate le_rfl G.kappa_nonneg) hs hρ a hlen mask L marked root hroot _ _ C hC
  · intro i hi
    obtain ⟨V, hV, he⟩ := hordinary i hi
    exact ⟨V, hV.of_smallerWeights G.scale_pos.le G.kappa_nonneg hρ.le le_rfl,
      (if_neg hi).trans he⟩
  · intro i hi
    simpa only [L, if_pos hi] using
      sourceRGRawSector_zeroRateDiscMass_of_positionMass (K i) _ hρ G.scale_pos (hmarked i hi)

end TiltedIsing.Impl.RG
