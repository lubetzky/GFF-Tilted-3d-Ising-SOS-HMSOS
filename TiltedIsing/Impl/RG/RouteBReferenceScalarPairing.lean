-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.F54ReferenceRun
public import TiltedIsing.Impl.RG.MarkedBudgetFullReadout
import Mathlib.Tactic

/-! # UV-first scalar matching from the tested pair limit and band readout -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.RG.Packet3
open scoped SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

/-- Once the UV-first torus scalar converges to the tested pair
measure, the signed Fourier readout on the Ward band identifies the
scalar of the prescribed run. The factor two converts the pair
measure's Taylor convention back to the mixed derivative. -/
theorem packet8F54PlaneIdentity_of_pairPeriodLimit_and_fullReadout
    {D : AdaptedInfraredCutoffData} {g r : ℝ}
    {c : Fin 3 → Bool → ℂ} {V : PlaneContract.State} {K : KernelChart}
    (v : ℂ) (X : Item5PrescribedExpansion K)
    (hfin : ∀ j (col : Fin 2 → Fin 3), IsFiniteMeasure (V j 0 2 Fin.elim0 col).variation)
    (hperiod : ∀ (j : ℕ) (i t : Fin 3) (ψ : ℝ × ℝ → ℝ)
      (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
        Tendsto (packet9ShellScalarAt D g (packet8CoupledProfiles (c i) (c t) J₁ J₂) j) atTop
          (𝓝 (2 * ∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z)
            ∂[ContinuousLinearMap.mul ℝ ℂ; p180PairPush D (V j 0 2 Fin.elim0 ![i,t])])))
    (hread : P180FullReadout D V r (p180Item5Plane v X)) :
    Packet8F54PlaneIdentity D g r c v X := by
  apply packet8F54PlaneIdentity_of_torusLimit v X
  intro j i t ψ J₁ J₂ ht
  let μ := V j 0 2 Fin.elim0 ![i,t]
  haveI : IsFiniteMeasure μ.variation := hfin j ![i,t]
  haveI := isFiniteMeasure_pairPush_variation D μ
  have hp := hperiod j i t ψ J₁ J₂ ht
  change Tendsto _ _ (𝓝 (2 * ∫ᵛ y, (∫ z, J₁ (z + y) * J₂ z)
    ∂[ContinuousLinearMap.mul ℝ ℂ; p180PairPush D μ])) at hp
  rw [vectorPair_test (p180PairPush D μ) ht] at hp
  let M (k : ℝ × ℝ) :=
    ∫ᵛ x, packet8ForwardPhase (WithLp.toLp 2 ![k.1, k.2]) x
      ∂[ContinuousLinearMap.mul ℝ ℂ; p180PairPush D μ]
  have hpair : 2 * packet8PlanePairing ψ M =
      packet8PlanePairing ψ (p180Item5Plane v X j i t) := by
    unfold packet8PlanePairing
    rw [← mul_assoc, mul_comm (2 : ℂ), mul_assoc, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    by_cases hk : ψ k = 0
    · simp [hk]
    · have hkt : k ∈ packet8NativeBall r :=
        (ht.2.2.1 (subset_tsupport ψ (Function.mem_support.mpr hk))).1
      have h := hread j i t (packet8ReflInv k) hkt
      rw [packet8Refl_packet8ReflInv] at h
      change p180Read id (p180PairPush D μ) (WithLp.toLp 2 ![k.1, k.2]) =
        p180Item5Plane v X j i t k at h
      change (2 : ℂ) * ((ψ k : ℂ) * M k) = (ψ k : ℂ) * p180Item5Plane v X j i t k
      rw [← h, p180Read]
      change (2 : ℂ) * ((ψ k : ℂ) * M k) = (ψ k : ℂ) * (2 * M k)
      ring
  rw [← hpair]
  exact hp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
