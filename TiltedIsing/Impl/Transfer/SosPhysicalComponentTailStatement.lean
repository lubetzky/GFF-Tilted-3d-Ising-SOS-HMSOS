-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityImageReference
public import TiltedIsing.Impl.Sos.RestrictedHistoryKernel
import TiltedIsing.Impl.Sos.FiberPressureTVLimit
import TiltedIsing.Impl.Transfer.PhysicalSosPalmWeights

/-! # Component-tail input to the SOS physical limit

The statement uses the joint Boltzmann sum over complete histories above
each volume-selected matching.  includes all enlarged
components, including components that wrap around a tilted period.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical BigOperators
noncomputable section

/-- The event at a fixed diagonal triangle in eq. (6.14) [`eq:history-group-tail`]. -/
def sosPhysicalComponentTailEvent {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : TiltedIsing.Impl.Tetris.IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : Prop :=
  ∃ A : (sosEnlargedOverlapGraph B h).ConnectedComponent,
    x ∈ periodicPatternSupport n Θ₁ Θ₂ (sosReconstructionPattern B h A) ∧
      s ≤ (sosReconstructionPattern B h A).card

/-- The joint diagonal atom consists of a compatible reference matching
and one entire two-stage history in its selected lift. -/
abbrev SosPhysicalDiagonalHistory (n Θ₁ Θ₂ : ℕ+) :=
  Σ M : RootingVolumeTorusTiling n Θ₁ Θ₂,
    twoStepHistory n Θ₁ Θ₂ (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M)

/-- The actual component-size probability in the joint history expansion.
The numerator selects entire histories by the event on their enlarged pattern. -/
def sosPhysicalComponentTailProbability {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ) : ℝ :=
  (∑' a : SosPhysicalDiagonalHistory n Θ₁ Θ₂,
    if sosPhysicalComponentTailEvent B a.2 x s then Real.exp (-β * a.2.excess) else 0) /
    (∑' a : SosPhysicalDiagonalHistory n Θ₁ Θ₂, Real.exp (-β * a.2.excess))

/-- The exact diagonal-history normalizer is finite and strictly positive
in the source's large-inverse-temperature regime. -/
theorem sosPhysicalComponentTailPartition_summable_pos :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ n Θ₁ Θ₂ : ℕ+,
      Summable (fun a : SosPhysicalDiagonalHistory n Θ₁ Θ₂ => Real.exp (-β * a.2.excess)) ∧
      0 < ∑' a : SosPhysicalDiagonalHistory n Θ₁ Θ₂, Real.exp (-β * a.2.excess) := by
  classical
  obtain ⟨C, β₀, _, hbound⟩ := sosFiberPressure_pressureBound
  refine ⟨β₀, ?_⟩
  intro β hβ n Θ₁ Θ₂
  let w (a : SosPhysicalDiagonalHistory n Θ₁ Θ₂) := Real.exp (-β * a.2.excess)
  letI : Finite (HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) :=
    honeycombTorusMatching_finite n Θ₁ Θ₂
  letI : Fintype (RootingVolumeTorusTiling n Θ₁ Θ₂) := Fintype.ofFinite _
  have hw : Summable w := by
    apply (summable_sigma_of_nonneg (fun _ => (Real.exp_pos _).le)).mpr
    refine ⟨fun M => ?_, (hasSum_fintype _).summable⟩
    let φ := sosPhysicalImageReference M
    have hφ := sosPhysicalImageReference_monotone M
    have hfin : (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      ENNReal.ofReal (Real.exp (-β * h.excess))) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound β hβ n Θ₁ Θ₂ φ hφ).2
    exact (ENNReal.summable_toReal hfin).congr fun h =>
      ENNReal.toReal_ofReal (Real.exp_nonneg _)
  obtain ⟨S, hS⟩ := TiltedIsing.sosHeights_nonempty n Θ₁ Θ₂
  let q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ := Quotient.mk _ ⟨S, hS.2⟩
  let M := (physicalSosMatchingFiberEquiv n Θ₁ Θ₂ ((physicalSosDiagonalStripEquiv n Θ₁ Θ₂).symm q)).1
  let a : SosPhysicalDiagonalHistory n Θ₁ Θ₂ :=
    ⟨M, sosExpansionEmptyHistory _ (sosPhysicalImageReference_monotone M)⟩
  exact ⟨hw, (Real.exp_pos _).trans_le (hw.le_tsum a (fun _ _ => (Real.exp_pos _).le))⟩

/-- Statement for eq. (6.14) [`eq:history-group-tail`]
in the standing large inverse-temperature SOS regime. Constants are uniform
throughout a compact slope range, at all triangles and integer thresholds. -/
def SosComponentTailStatement : Prop :=
  ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ) / (n : ℝ), (Θ₂ : ℝ) / (n : ℝ)) ∈ K →
      ∀ (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
        (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ), 1 ≤ s →
      sosPhysicalComponentTailProbability B x s ≤
        C * Real.exp (-c * β ^ ((2 : ℝ) / 5) * s) +
        C * Real.exp (-c * max (Real.sqrt β) s)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement

```lean
def SosComponentTailStatement: Prop :=
 ∀ (K: Set (ℝ × ℝ)), CompactPositiveSlopes K →
 ∃ C c: ℝ, 0 < C ∧ 0 < c ∧
 ∀ᶠ β : ℝ in atTop, ∃ N: ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n: ℕ) →
 ((Θ₁ : ℝ) / (n: ℝ), (Θ₂ : ℝ) / (n: ℝ)) ∈ K →
 ∀ (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (x: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ), 1 ≤ s →
 sosPhysicalComponentTailProbability B x s ≤
 C * Real.exp (-c * β ^ ((2 : ℝ) / 5) * s) +
 C * Real.exp (-c * max (Real.sqrt β) s)
```

- and: the compact positive slope range is fixed first.
 The constants then precede the inverse temperature, volume and triangle.
-: the numerator is the weight of histories having an
 enlarged component through `x` of size at least `s`. The denominator
 is the whole joint partition. Both terms of the bound occur verbatim.
-: the sum ranges over every actual complete quotient history.
 The event imposes no size or contractibility requirement beyond `s`.
- §3.2.5 [`sec:sos-mixed-coefficients`]; §6.4 [`sec:sos-physical-limit`]: the SOS enlarged-history budget in this display is
 represented by `Real.sqrt β`.
- The large inverse-temperature convention follows. The bridge from
 this joint Boltzmann sum to physical SOS height atoms is a separate proof.
-/
