-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PeriodicFiberPressureBound

/-! # The actual constrained periodic HMSOS partition series

The outer fiber in Proposition 3.8 [`prop:periodic-fiber`] retains both coordinate monotonicities
and the original tilted carrier. Its embedding in the unrestricted quotient
fiber transfers upper bounds without enlarging any constant.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The quotient states satisfying precisely the original HMSOS carrier,
monotonicities and charges (the proof of Proposition 3.8 [`prop:periodic-fiber`]). -/
abbrev PeriodicHmsosRestrictedQuotientFiber (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :=
  {q : QuotientOneStepFiber (periodicHmsosFiberQuotient n Θ₁ Θ₂)
      (periodicHmsosFiberReferenceHeight n Θ₁ Θ₂ M φ) //
    PeriodicHmsosFiberLocalConstraints n Θ₁ Θ₂ M φ.1
      (fun c => q.val (axisRotateCube 0 c))}

/-- Exact identification of the original outer fiber with the constrained
quotient states; no unconstrained states are added (Proposition 3.8 [`prop:periodic-fiber`]). -/
def periodicFiber_hmsosEquiv (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    HmsosOuterFiber n Θ₁ Θ₂ M φ.1 ≃
      PeriodicHmsosRestrictedQuotientFiber n Θ₁ Θ₂ M φ := by
  let forward (H : HmsosOuterFiber n Θ₁ Θ₂ M φ.1) :
      PeriodicHmsosRestrictedQuotientFiber n Θ₁ Θ₂ M φ :=
    ⟨periodicFiber_toQuotient n Θ₁ Θ₂ M φ H, by
      obtain ⟨Q, h, _, _, hc, _⟩ := periodicFiber_constraintDischarge n Θ₁ Θ₂ M φ
      simpa [periodicFiber_toQuotient, axisRotatedConfig,
        axisUnrotateCube_axisRotateCube] using hc H⟩
  apply Equiv.ofBijective forward
  constructor
  · intro H K he
    exact periodicFiber_toQuotient_injective n Θ₁ Θ₂ M φ (congrArg Subtype.val he)
  · intro q
    obtain ⟨Q, h, _, _, _, hu, _⟩ := periodicFiber_constraintDischarge n Θ₁ Θ₂ M φ
    obtain ⟨H, hH, _⟩ := hu _ q.2
    refine ⟨H, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    funext c
    have he := congrFun hH (axisUnrotateCube 0 c)
    simpa [forward, periodicFiber_toQuotient, axisRotatedConfig,
      axisRotateCube_axisUnrotateCube] using he

/-- Boltzmann weight of an actual HMSOS state, counted on its sorting
quotient with each vertex and labelled edge orbit once (eq. (3.5) [`eq:periodic-fiber-pressure`]).
The separate identification with the original rectangular Ising energy is
not part of this definition. -/
def periodicHmsosFiberBoltzmannWeight (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M)
    (H : HmsosOuterFiber n Θ₁ Θ₂ M φ.1) : ℝ :=
  quotientFiberBoltzmannWeight β _ _ (periodicFiber_toQuotient n Θ₁ Θ₂ M φ H)

/-- The series over actual outer-fiber states, with extended nonnegative
values so that no summability is implicit (eq. (3.5) [`eq:periodic-fiber-pressure`]). -/
def periodicHmsosFiberPartition (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) : ENNReal :=
  ∑' H : HmsosOuterFiber n Θ₁ Θ₂ M φ.1,
    ENNReal.ofReal (periodicHmsosFiberBoltzmannWeight β n Θ₁ Θ₂ M φ H)

/-- Exact constrained-state partition identity, the proof of Proposition 3.8 [`prop:periodic-fiber`]. This is a
state identity, before the connected-support product factorization. -/
theorem periodicHmsosFiberPartition_eq_restricted (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    periodicHmsosFiberPartition β n Θ₁ Θ₂ M φ =
      ∑' q : PeriodicHmsosRestrictedQuotientFiber n Θ₁ Θ₂ M φ,
        ENNReal.ofReal (quotientFiberBoltzmannWeight β _ _ q.1) := by
  change (∑' H, ENNReal.ofReal (quotientFiberBoltzmannWeight β _ _
    (periodicFiber_toQuotient n Θ₁ Θ₂ M φ H))) = _
  exact (periodicFiber_hmsosEquiv n Θ₁ Θ₂ M φ).tsum_eq
    (fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight β _ _ q.1))

/-- Forgetting the monotonicity and slab restrictions can only increase
the partition series (Proposition 3.8 [`prop:periodic-fiber`]). -/
theorem periodicHmsosFiberPartition_le_unrestricted (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    periodicHmsosFiberPartition β n Θ₁ Θ₂ M φ ≤
      periodicFiberPressurePartition β n Θ₁ Θ₂ M φ := by
  exact ENNReal.tsum_comp_le_tsum_of_injective
    (periodicFiber_toQuotient_injective n Θ₁ Θ₂ M φ)
    (fun q => ENNReal.ofReal (quotientFiberBoltzmannWeight β _ _ q))

/-- The reference has empty support and Boltzmann weight one at every
inverse temperature (eq. (3.5) [`eq:periodic-fiber-pressure`]). -/
theorem periodicHmsosFiberBoltzmannWeight_reference (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    periodicHmsosFiberBoltzmannWeight β n Θ₁ Θ₂ M φ
      (periodicFiber_referenceState n Θ₁ Θ₂ M φ) = 1 := by
  let q := periodicFiber_toQuotient n Θ₁ Θ₂ M φ
    (periodicFiber_referenceState n Θ₁ Θ₂ M φ)
  have hq : q.val = sosSpin (t1SortingFiberHeight φ.1) := by
    simpa [q, periodicFiber_toQuotient, periodicFiber_referenceState_val] using
      periodicFiber_rotated_reference n Θ₁ Θ₂ M φ
  have hs : quotientFiberDefectSupport _ _ q = ∅ := by
    ext v
    simp [quotientFiberDefectSupport, hq, PlaneDiffSupport,
      periodicHmsosFiberReferenceHeight]
  change Real.exp (-β * (quotientFiberExcess _ _ q : ℝ)) = 1
  simp [quotientFiberExcess, hs, quotientPreimageExcessOn, quotientEdgeTouchesSupport]

/-- The empty family is a genuine HMSOS state and contributes one,
eq. (3.5) [`eq:periodic-fiber-pressure`]. -/
theorem periodicHmsosFiberPartition_one_le (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) :
    1 ≤ periodicHmsosFiberPartition β n Θ₁ Θ₂ M φ := by
  have h := ENNReal.le_tsum (f := fun H : HmsosOuterFiber n Θ₁ Θ₂ M φ.1 =>
    ENNReal.ofReal (periodicHmsosFiberBoltzmannWeight β n Θ₁ Θ₂ M φ H))
    (periodicFiber_referenceState n Θ₁ Θ₂ M φ)
  simpa [periodicHmsosFiberPartition, periodicHmsosFiberBoltzmannWeight_reference] using h

/-- The same absolute pressure constant bounds the constrained HMSOS
outer fiber. The threshold precedes every quotient and reference datum
(eq. (3.5) [`eq:periodic-fiber-pressure`]). -/
theorem periodicHmsosFiberPartition_pressureBound :
    ∃ C β₀ : ℝ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
      (φ : SosPeriodicMonotoneReference n Θ₁ Θ₂ M) (β : ℝ), β₀ ≤ β →
      1 ≤ periodicHmsosFiberPartition β n Θ₁ Θ₂ M φ ∧
        periodicHmsosFiberPartition β n Θ₁ Θ₂ M φ ≤
          ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) *
            (periodicFiberPressureArea n Θ₁ Θ₂ : ℝ))) := by
  obtain ⟨C, β₀, hC, hbound⟩ := periodicFiber_pressureBound
  refine ⟨C, β₀, hC, ?_⟩
  intro n Θ₁ Θ₂ M φ β hβ
  exact ⟨periodicHmsosFiberPartition_one_le β n Θ₁ Θ₂ M φ,
    (periodicHmsosFiberPartition_le_unrestricted β n Θ₁ Θ₂ M φ).trans
      (hbound n Θ₁ Θ₂ M φ β hβ).2.2.2.2.2⟩

end
end TiltedIsing.Impl.Sos
