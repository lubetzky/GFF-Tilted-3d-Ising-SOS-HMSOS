-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardZeroStopCarrier
public import TiltedIsing.Impl.Reference.C3WardFourierPair
import all TiltedIsing.Impl.Reference.C3WardFourierPair
import all TiltedIsing.Impl.Reference.C3WardNativeInteraction
import all TiltedIsing.Impl.RG.ReferenceLatticeWardFourierInversion
import Mathlib.Tactic

/-! # Tested Fourier form of the guarded finite C.3 logarithm

The proof of Proposition 5.50 [`thm:sharp-source-flow`]. Each label keeps its chirality and its
density calibration. Paired transfers use opposite periodic momenta.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem wardTransferSet_neg_mem {L : ℝ} {N : ℤ} {k : ℤ × ℤ}
    (hk : k ∈ packet7C3WardTransferSet L N) : -k ∈ packet7C3WardTransferSet L N := by
  obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp hk
  obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
  exact Finset.mem_image.mpr ⟨(b,a), Finset.mem_product.mpr ⟨hb,ha⟩, by simp⟩

private theorem wardCarrierDifferenceSet_subset_native
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (L : ℝ) (hL : 0 < L) (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    referenceLatticeCarrierDifferenceSet
        (referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N) ⊆
      packet7C3WardTransferSet L N := by
  intro k hk
  obtain ⟨⟨a,b⟩,_,rfl⟩ := Finset.mem_image.mp hk
  have ha := ((packet7C3WardActiveMode_mem_irModes G hχ L hL N a.val).mp a.property).1
  have hb := ((packet7C3WardActiveMode_mem_irModes G hχ L hL N b.val).mp b.property).1
  exact Finset.mem_image.mpr ⟨(b.val,a.val), Finset.mem_product.mpr ⟨hb,ha⟩, rfl⟩

private theorem wardTransferCoefficient_eq_zero_of_not_mem
    (D : ReferenceLatticeCarrierDatum) (u : ℂ) (v : (ℤ × ℤ) → ℂ)
    (ω₁ ω₂ : Bool) (k : ℤ × ℤ) (hk : k ∉ referenceLatticeCarrierDifferenceSet D) :
    packet7C3WardTransferCoefficient D u v ω₁ ω₂ k = 0 := by
  rw [← wardPair_densityFourier_opposite, wardCarrier_density_eq_zero_of_not_mem D ω₁ k hk]
  simp only [referenceLatticeWardPairing, zero_mul, map_zero, zero_div, sub_zero]

/-- The sum of the finite UV and zero-stop terminal scalars, in the native
normalization, is the calibrated single sum of connected Fourier transfers.
The finite transfer set may be extended to the full periodic grid. -/
theorem packet7C3WardFiniteZeroStop_eq_transferSum_of_guards
    (G : AdaptedInfraredCutoffData)
    (hχ : ∀ q, G.shell.chi q = GMT17Native.chartProfile (momentumNorm q))
    (g : ℂ) (L : ℝ) (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (ω₁ ω₂ : ℤˣ) (Jhat₁ Jhat₂ : (ℝ × ℝ) → ℂ) :
    let P := packet7C3Parameters G
    let D := referenceLatticeDatum G.shell.referenceLatticeProfile (L • 1) hB N
    let u := g / (P.discriminant : ℂ)
    let v := gmt20NativeUVTransfer packet7Gaussian L
    let p k := P.chart (packet7C3WardPeriodicMode L k)
    let a₁ := packet7C3WardPeriodizedFourier G L Jhat₁
    let a₂ := packet7C3WardPeriodizedFourier G L Jhat₂
    let W := packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂
    let T := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L 0)
      (logNormalized W.ordinary) W.normalizedMarks
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 →
      scalarPart W.mixedLog + scalarPart T.mixedLog =
        packet7C3WardLabelCalibration G g ω₁ * packet7C3WardLabelCalibration G g ω₂ *
          ∑' k, (Jhat₁ (p k) * Jhat₂ (p (-k))) *
            packet7C3WardTransferCoefficient D u v (decide (ω₁ = 1)) (decide (ω₂ = 1)) k := by
  intro P D u v p a₁ a₂ W T hW hT
  have h := packet7C3WardFiniteZeroStop_eq_carrier_of_guards G hχ g L hL hB N ω₁ ω₂ Jhat₁ Jhat₂ hW hT
  rw [h]
  let S := packet7C3WardTransferSet L N
  let c₁ := packet7C3WardLabelCalibration G g ω₁
  let c₂ := packet7C3WardLabelCalibration G g ω₂
  let a k := Jhat₁ (p k)
  let b k := Jhat₂ (p k)
  let A := referenceLatticeCarrierDensityFourier D (decide (ω₁ = 1))
  let B := referenceLatticeCarrierDensityFourier D (decide (ω₂ = 1))
  let X := ∑ k ∈ S, a k • A k
  let Y := ∑ k ∈ S, b k • B k
  let q := referenceLatticeCarrierWardInsertion D u v
  let K := packet7C3WardTransferCoefficient D u v (decide (ω₁ = 1)) (decide (ω₂ = 1))
  change q ((c₁ • X) * (c₂ • Y)) / q 1 -
    (q (c₁ • X) / q 1) * (q (c₂ • Y) / q 1) = c₁ * c₂ * ∑' k, (a k * b (-k)) * K k
  have hscale (c : ℂ) (Z : Algebra (Fintype.card (ReferenceLatticeCarrierFieldMode D))) :
      q (c • Z) = c * q Z := by
    simp only [q, referenceLatticeCarrierWardInsertion, mul_smul_comm,
      ← gaussianExpectationLinearMap_apply, map_smul, smul_eq_mul]
  have hpair := packet7C3WardConnectedPair_eq_transferSum D u v
    (decide (ω₁ = 1)) (decide (ω₂ = 1)) S (fun _ => wardTransferSet_neg_mem) a b
  have hs : (∑' k, (a k * b (-k)) * K k) = ∑ k ∈ S, (a k * b (-k)) * K k := by
    apply tsum_eq_sum
    intro k hk
    have hd : k ∉ referenceLatticeCarrierDifferenceSet D :=
      fun hd => hk (wardCarrierDifferenceSet_subset_native G hχ L hL hB N hd)
    exact mul_eq_zero_of_right _ (wardTransferCoefficient_eq_zero_of_not_mem D u v _ _ k hd)
  change q (X * Y) / q 1 - q X / q 1 * (q Y / q 1) = _ at hpair
  rw [hs, ← hpair, smul_mul_smul_comm, hscale, hscale, hscale]
  ring

end TiltedIsing.Impl.Reference
