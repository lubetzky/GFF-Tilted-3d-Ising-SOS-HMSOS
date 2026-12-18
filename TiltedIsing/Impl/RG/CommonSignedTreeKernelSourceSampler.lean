-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeKernelSource
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceSamplerProjection

/-! # Source coefficients and symbol exactness for a shared chart sampler -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The production source trim uses the chart's own alternating spatial
representative at every scale. -/
theorem KernelChart.sourceGraph_sampler (D : KernelChart) (k : ℕ)
    (e : CoefficientRgEdge) (K : Raw) :
    bilinear e (D.sourceR k e K) =
      @sourceBilinearSamplerRemainder D.sampler D.shell k (bilinear e K) := by
  funext a m x
  simp [KernelChart.sourceR, bilinear, liftBilinear, sourceBilinearSamplerRemainder,
    sourceRGRawSector, sourceRGRawAdd, sourceRGRawSub]

/-- On each tested ball the actual production trim realizes the local
subtraction. The one-step scale gain is uniform in the shell and radius. -/
theorem KernelChart.sourceStepCert_of_valid (D : KernelChart)
    (hValid : ∀ j, D.sampler.Valid D.shell (j + 1)) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ → ∃ C : ℝ, 0 < C ∧
      ∀ j (e : CoefficientRgEdge) (K : Raw),
        let W := bilinear e K
        (∀ a m x (π : Equiv.Perm (Fin 2)), W (a ∘ π) (m ∘ π) (x ∘ π) =
          (Equiv.Perm.sign π : ℂ) * W a m x) →
        sourceBilinearMass κ (infraredScale D.shell j) W < ⊤ →
        let R := bilinear e (D.sourceR (j + 1) e K)
        (∀ a, (a 0).val % 2 ≠ (a 1).val % 2 →
          ∀ radius : ℝ, radius ≤ D.sampler.plateau D.shell (j + 1) → radius ≤ Real.pi →
          ∀ q, (∀ i, momentumNorm (q i) ≤ radius) →
          sourceBilinearSymbol a (R a) q =
            D.loc.remainder (m := 1) a (sourceBilinearSymbol a (W a)) q) ∧
        sourceBilinearMass κ (infraredScale D.shell (j + 1)) R ≤
          ENNReal.ofReal (C / 2) * sourceBilinearMass κ (infraredScale D.shell j) W := by
  obtain ⟨κ₀, h₀, hSpec⟩ := @sourceBilinearSamplerRemainder_spec D.sampler D.shell hValid
  refine ⟨κ₀, h₀, ?_⟩
  intro κ hκ hκ₀
  obtain ⟨C, hC, hStep⟩ := hSpec κ hκ hκ₀
  refine ⟨C, hC, ?_⟩
  intro j e K W halt hMass R
  dsimp only [R]
  rw [D.sourceGraph_sampler]
  simpa only [pow_one] using hStep j 1 le_rfl D.loc W halt hMass

/-- Charts satisfy the shared outgoing-sampler validity hypothesis. -/
theorem KernelChart.sourceSamplerValid_of_f54 (D : KernelChart) (A : AdaptedInfraredCutoffData)
    (hS : D.sampler = jetF54SamplingKernel A) (hD : D.shell = A.shell) :
    ∀ j, D.sampler.Valid D.shell (j + 1) := by
  intro j
  rw [hS, hD]
  exact jetF54SamplingKernel_valid A (j + 1)

end TiltedIsing.Impl.RG.Packet3
