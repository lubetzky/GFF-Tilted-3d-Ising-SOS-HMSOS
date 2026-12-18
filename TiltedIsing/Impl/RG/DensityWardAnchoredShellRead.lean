-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityWardAnchoredShellProfile
public import TiltedIsing.Impl.RG.DensityWardAnchoredPeriodicSum
import TiltedIsing.Impl.RG.DensityWardUVTransferSum
import all TiltedIsing.Impl.Reference.C3WardZeroStopLimit

public section

open Finset MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference GMT20Parameters Packet7R1

/-- The opposite-transfer shell expansion gives the anchored periodic
pairing when its singleton scalar per unit area is the indexed read of
the same anchored row. The two periodized tests each supply one inverse
area factor, leaving one inverse area in the momentum sum. -/
theorem wardTestedShellScalar_eq_anchoredPeriodicPair_of_singletonRead
    (D : AdaptedInfraredCutoffData) (g : ℂ) {L : ℝ} (hL : 0 < L)
    (w : ℤˣ) (j : ℕ) (J₁ J₂ : (ℝ × ℝ) → ℂ)
    (φ : (ℝ × ℝ) → ℝ) (hc : HasCompactSupport φ)
    (hφ : ∀ p, J₁ (-p) * J₂ p = (φ p : ℂ))
    (μ : VectorMeasure (Pos 0 2) ℂ) [IsFiniteMeasure μ.variation]
    (S : Finset (ℤ × ℤ)) :
    let P := packet7C3Parameters D
    let s := packet7InitialRadius D / 2
    let a₁ := packet7C3WardPeriodizedFourier D L (J₁ ∘ P.chartInv)
    let a₂ := packet7C3WardPeriodizedFourier D L (J₂ ∘ P.chartInv)
    let shell := packet7C3WardTestedShellScalar D g L w w
    let z (p : ℤ × ℤ) := shell (Pi.single p 1) (Pi.single (-p) 1) j
    (∀ p ∉ S, a₁ p = 0) →
    shell a₁ a₂ j = (∑ p ∈ S, a₁ p * a₂ (-p) * z p) →
    (∀ q, φ (packet7C3WardPeriodicMode L q) ≠ 0 →
      ((L : ℂ)^2)⁻¹ * z (-q) =
        p8IndexedFourierChildReadout μ (Sum.elim Fin.elim0 fun l =>
          let p := packet7C3WardPeriodicMode (s * L) q
          if l = 0 then -p else p)) →
    shell a₁ a₂ j = ∫ᵛ x,
      packet8PeriodicShellTest s L (fun p => (φ p : ℂ)) (x (.inr 1) - x (.inr 0))
      ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  classical
  intro P s a₁ a₂ shell z hSupport hSum hRead
  let φ' (p : ℝ × ℝ) := (φ (-p) : ℂ)
  have hc' : HasCompactSupport φ' :=
    (hc.comp_homeomorph (Homeomorph.neg (ℝ × ℝ))).comp_left Complex.ofReal_zero
  have hTest (x : Pos 0 2) :
      packet8PeriodicShellTest s L (fun p => (φ p : ℂ)) (x (.inr 1) - x (.inr 0)) =
      packet8PeriodicShellTest s L φ' (x (.inr 0) - x (.inr 1)) := by
    unfold packet8PeriodicShellTest
    congr 1
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq]
    apply tsum_congr
    intro q
    simp only [Equiv.neg_apply, wardPeriodicMode_neg, φ']
    congr 2
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    ring
  simp_rw [hTest]
  rw [packet8_anchoredPeriodicPair_eq_indexedFourierSum D hL φ' hc' μ, hSum]
  have hCoeff (p : ℤ × ℤ) :
      a₁ p * a₂ (-p) = ((L : ℂ)^2)⁻¹ * (((L : ℂ)^2)⁻¹ * φ' (packet7C3WardPeriodicMode L p)) := by
    simp only [a₁, a₂, packet7C3WardPeriodizedFourier, Function.comp_apply, P, chartInv_chart,
      wardPeriodicMode_neg, φ']
    rw [← hφ (-packet7C3WardPeriodicMode L p), neg_neg]
    ring
  have hTsum : (∑' p : ℤ × ℤ, a₁ p * a₂ (-p) * z p) =
      ∑ p ∈ S, a₁ p * a₂ (-p) * z p :=
    tsum_eq_sum fun p hp => by rw [hSupport p hp, zero_mul, zero_mul]
  rw [← hTsum]
  simp_rw [hCoeff, mul_assoc]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro q
  by_cases h : φ (-packet7C3WardPeriodicMode L q) = 0
  · simp [φ', h]
  · have hq := hRead (-q) (by simpa only [wardPeriodicMode_neg] using h)
    rw [neg_neg] at hq
    rw [← hq]
    ring

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
