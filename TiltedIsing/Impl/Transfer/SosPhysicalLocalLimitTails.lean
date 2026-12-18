-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitLaw
public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitComponentSize
import TiltedIsing.Impl.Transfer.PhysicalPalmLimit

/-! # Passage of the physical SOS tails to a local limit

§6.4 [`sec:sos-physical-limit`]. The event is a cylinder on the three heights at the
root. At each fixed threshold the finite-volume bound is eventually
available, even if it only holds below a fixed fraction of the period.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The event in `eq:sos-displacement-tail` on the common-rooted triple. -/
def sosPhysicalDisplacementTailEvent (z : HexCoord) (r : ℕ) : Set SosPhysicalTriple :=
  {p | r ≤ (p 1 z - p 2 z).natAbs + (p 0 z - p 1 z).natAbs}

/-- Source right-hand side of the physical displacement bound, eq. (6.17) [`eq:sos-displacement-tail`]. -/
def sosPhysicalDisplacementTailBound (β C c : ℝ) (r : ℕ) : ℝ :=
  C * Real.exp (-c * β ^ ((2 : ℝ) / 5) * r) +
    C * Real.exp (-c * max (Real.sqrt β) r)

/-- Restricting the finite-volume range to `r ≤ cstar * n` gives the full
integer tail of the limiting law, once the physical local limit and
finite-volume estimate are available. -/
theorem sosPhysicalDisplacementTail_limit_of_finiteVolume
    (β θ₁ θ₂ C c cstar : ℝ) (hβ : 0 < β) (hcstar : 0 < cstar)
    (n Θ₁ Θ₂ : ℕ → ℕ+) (hw : HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂)
    (μ : ProbabilityMeasure SosPhysicalTriple) (hlocal : SosPhysicalTripleLocalLimit β θ₁ θ₂ μ)
    (hfinite : ∀ᶠ k in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ cstar * (n k : ℕ) →
      (sosPhysicalTripleMeasure β (n k) (Θ₁ k) (Θ₂ k)) (sosPhysicalDisplacementTailEvent 0 r) ≤
        ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r))
    (r : ℕ) (hr : 1 ≤ r) :
    (μ : Measure SosPhysicalTriple) (sosPhysicalDisplacementTailEvent 0 r) ≤
      ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r) := by
  let F : Finset HexCoord := {0}
  let zero : F := ⟨0, Finset.mem_singleton_self _⟩
  let E : Set (F → ℤ × ℤ × ℤ) :=
    {p | r ≤ ((p zero).2.1 - (p zero).2.2).natAbs + ((p zero).1 - (p zero).2.1).natAbs}
  have hE : IsClopen E := isClopen_discrete _
  have happly (ν : ProbabilityMeasure SosPhysicalTriple) :
      ((ν.map (sosPhysicalTripleWindow F)) :
        Measure (F → ℤ × ℤ × ℤ)) E =
        (ν : Measure SosPhysicalTriple) (sosPhysicalDisplacementTailEvent 0 r) := by
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_apply (sosPhysicalTripleWindow_continuous F).measurable hE.2.measurableSet]
    rfl
  have hconv := (ENNReal.continuous_coe.tendsto _).comp
    (physicalPalm_tendsto_measure_clopen (hlocal hβ n Θ₁ Θ₂ hw F) E hE)
  simp only [Function.comp_def, ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, happly] at hconv
  apply le_of_tendsto hconv
  filter_upwards [hfinite, (tendsto_atTop.mp hw.1) ⌈(r : ℝ) / cstar⌉₊] with k hk hn
  apply hk r hr
  have hn' : (r : ℝ) / cstar ≤ (n k : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  simpa [mul_comm] using (div_le_iff₀ hcstar).mp hn'

end
end TiltedIsing.Impl.Transfer
end
