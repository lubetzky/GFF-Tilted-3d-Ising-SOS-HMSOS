-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalSosInvariantRatio
public import TiltedIsing.Impl.Transfer.PhysicalSosMatchingFibers

/-! # Matching, history, and uniform physical-root sampling.
Sampling a matching with its complete
fiber weight and then its history is disintegration of the sigma sum below.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
noncomputable section
open scoped Classical BigOperators

/-- The physical expectation on the actual SOS Gibbs atoms. -/
def physicalSosExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' S, physicalSosAtomWeight β n Θ₁ Θ₂ S * f S) /
    physicalSosAtomPartition β n Θ₁ Θ₂

/-- Matching-then-complete-history-then-uniform-square sampling. The sigma carrier is proved equivalent to the strip. -/
def physicalSosDiagonalRootExpectation (β : ℝ) {n Θ₁ Θ₂ : ℕ+}
    (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ) : ℝ :=
  (∑' p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂, PhysicalSosMatchingFiber n Θ₁ Θ₂ M),
    physicalSosHeightWeight β p.2.1 *
      physicalSosRootAverage f (physicalSosRootOfHeight p.2.1)) /
    physicalSosDiagonalPartition β n Θ₁ Θ₂

@[simp] theorem physicalSosRootOfHeight_root {n Θ₁ Θ₂ : ℕ+}
    (S : PhysicalSosRoot n Θ₁ Θ₂) : physicalSosRootOfHeight ⟨S.1,S.2.2⟩ = S := by
  apply Subtype.ext
  funext x
  have hz : S.1 0 = 0 := S.2.1
  simp [physicalSosRootOfHeight,physicalSosHeightAction,physicalHmsosTranslate,hz]

/-- The complete physical sampling rule, as an equality of expectations for
every bounded observable with absolute convergence. -/
theorem physicalSos_sampling (β : ℝ) (hβ : 0 < β) (n Θ₁ Θ₂ : ℕ+)
    (f : PhysicalSosRoot n Θ₁ Θ₂ → ℝ) (hf : ∃ B : ℝ, ∀ S, ‖f S‖ ≤ B) :
    Summable (fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
        PhysicalSosMatchingFiber n Θ₁ Θ₂ M) => physicalSosHeightWeight β p.2.1 *
      physicalSosRootAverage f (physicalSosRootOfHeight p.2.1)) ∧
    physicalSosDiagonalRootExpectation β f = physicalSosExpectation β f := by
  let w := fun S : PhysicalSosHeightClass n Θ₁ Θ₂ => physicalSosHeightWeight β S *
    physicalSosRootAverage f (physicalSosRootOfHeight S)
  have hw (v S) : w (physicalSosHeightAction v S) = w S := by
    dsimp [w]
    rw [physicalSosHeightWeight_action]
    congr 1
    exact physicalSosRootAverage_translate f S v
  have hsv : Summable (fun S : PhysicalSosRoot n Θ₁ Θ₂ => w ⟨S.1,S.2.2⟩) := by
    simpa only [w,physicalSosRootOfHeight_root,physicalSosAtomWeight,physicalSosHeightWeight] using
      physicalSosRootObservable_summable β hβ (physicalSosRootAverage f)
        (physicalSosRootAverage_bounded f hf)
  obtain ⟨B,hB⟩ := physicalSosRootAverage_bounded f hf
  have hsd : Summable (fun S : PhysicalSosDiagonalStrip n Θ₁ Θ₂ => w S.1) := by
    apply (((physicalSos_strip_ratio β hβ n Θ₁ Θ₂).1).mul_right B).of_norm_bounded
    intro S
    dsimp [w]
    unfold physicalSosHeightWeight
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hB _) (Real.exp_pos _).le
  let e := physicalSosMatchingFiberEquiv n Θ₁ Θ₂
  have hss : Summable (fun p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      PhysicalSosMatchingFiber n Θ₁ Θ₂ M) => w p.2.1) :=
    e.summable_iff.mp hsd
  have hsum : (∑' p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      PhysicalSosMatchingFiber n Θ₁ Θ₂ M), w p.2.1) =
      ∑' S : PhysicalSosDiagonalStrip n Θ₁ Θ₂, w S.1 :=
    (e.tsum_eq (fun p => w p.2.1)).symm
  have hr := physicalSosInvariant_windowRatio n Θ₁ Θ₂ w hw hsv hsd
  have ha := physicalSosRootAverage_expectation β hβ f hf
  have hr' : (∑' S : PhysicalSosRoot n Θ₁ Θ₂, physicalSosAtomWeight β n Θ₁ Θ₂ S * f S) =
      (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) *
      ∑' S : PhysicalSosDiagonalStrip n Θ₁ Θ₂, w S.1 := by
    rw [← ha]
    simpa only [w,physicalSosRootOfHeight_root,physicalSosAtomWeight,physicalSosHeightWeight] using hr
  have hc : (((n : ℕ) : ℝ)^2 / ((n : ℕ) * ((n : ℕ)+(Θ₁ : ℕ)+(Θ₂ : ℕ)) : ℕ)) ≠ 0 := by positivity
  refine ⟨hss,?_⟩
  unfold physicalSosDiagonalRootExpectation physicalSosExpectation
  change (∑' p : (Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
      PhysicalSosMatchingFiber n Θ₁ Θ₂ M), w p.2.1) / _ = _
  rw [hsum,hr',(physicalSos_strip_ratio β hβ n Θ₁ Θ₂).2,mul_div_mul_left _ _ hc]

end
end TiltedIsing.Impl.Transfer
