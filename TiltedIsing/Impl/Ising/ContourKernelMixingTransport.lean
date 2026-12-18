-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedGas
public import TiltedIsing.Impl.Ising.ContourKernelMixingCovariance
public import TiltedIsing.Impl.Ising.RestrictedGasTransport
public import TiltedIsing.Impl.Ising.ContourKernelLocalLimitExistence
public import TiltedIsing.Impl.Ising.ContourKernelExhaustionCarrier
public import TiltedIsing.Impl.Ising.ContourKernelRestrictedGasTV

import Mathlib.Tactic

/-! # Cofinal transport from finite-height gases to the cylinder limit

The physical height carriers and the coordinate exhaustion are cofinal restrictions of the
same matching-cylinder contour carrier. This module records the local-family cofinality needed
to transfer window laws between those exhaustions (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).
-/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Ising.MatchingCylinder
open TiltedIsing.Impl.Ising.ContourGas
open scoped BigOperators ENNReal
attribute [local instance] Classical.propDecidable

/-- Common-carrier types admitted by the physical height-`H` cutoff and compatible with a fixed
matching-cylinder reference. -/
@[expose] def matchingSectorFiniteHeightReferenceCutoff
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool) :
    Finset (MatchingSectorContour n Θ₁ Θ₂ M) := by
  classical
  letI : Finite (IsingContour n Θ₁ Θ₂ H) := isingContours_finite n Θ₁ Θ₂ H
  let e := isingFiniteHeightContourEquiv M hM H
  letI : Finite (MatchingSectorFiniteHeightContour M H) :=
    Finite.of_injective e.symm e.symm.injective
  letI : Fintype (MatchingSectorFiniteHeightContour M H) := Fintype.ofFinite _
  exact ((Finset.univ : Finset (MatchingSectorFiniteHeightContour M H)).filter
    (fun γ => matchingSectorContourCompatibleWithReference reference γ.1)).map
      (Function.Embedding.subtype _)

/- Statement — `matchingSectorFiniteHeightReferenceCutoff`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
@[expose] def matchingSectorFiniteHeightReferenceCutoff
 {n Θ₁ Θ₂ : ℕ+}
 (M: HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
 (hM: M ∈ gammaCompatible n Θ₁ Θ₂) (H: ℕ)
 (reference: CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool):
 Finset (MatchingSectorContour n Θ₁ Θ₂ M)
```

- `H` is the physical finite-height cutoff.
- `hM` supplies the equivalence between the finite-height contour carrier and its common
 matching-cylinder image.
- The resulting finite set consists exactly of height-`H` contours compatible with
 `reference`, viewed in the common contour carrier.
-/

private theorem matchingSectorFiniteHeightReferenceCutoff_mem_compatible
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    {γ : MatchingSectorContour n Θ₁ Θ₂ M}
    (hγ : γ ∈ matchingSectorFiniteHeightReferenceCutoff M hM H reference) :
    matchingSectorContourCompatibleWithReference reference γ := by
  classical
  obtain ⟨η, hη, rfl⟩ := Finset.mem_map.mp hγ
  exact (Finset.mem_filter.mp hη).2

/-- Every fixed compatible local contour belongs to the physical finite-height carrier for all
sufficiently large heights. The proof uses the finite-height admission theorem for its
singleton tuple. -/
private theorem matchingSectorFiniteHeightReferenceCutoff_eventually_contains_contour
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (hcompat : matchingSectorContourCompatibleWithReference reference γ) :
    ∀ᶠ H : ℕ in atTop,
      γ ∈ matchingSectorFiniteHeightReferenceCutoff M hM H reference := by
  classical
  let K : MatchingSectorUrsellTuple n Θ₁ Θ₂ M := ⟨0, fun _ => γ⟩
  have hAdmit : ∀ᶠ H : ℕ in atTop,
      matchingSectorUrsellTupleAdmitted M H K = true :=
    matchingSectorUrsellTuple_eventually_admitted M hM K
  filter_upwards [hAdmit] with H hH
  have hvanish := (matchingSectorUrsellTupleAdmitted_iff M H K).mp hH
  letI : Finite (IsingContour n Θ₁ Θ₂ H) := isingContours_finite n Θ₁ Θ₂ H
  let e := isingFiniteHeightContourEquiv M hM H
  letI : Finite (MatchingSectorFiniteHeightContour M H) :=
    Finite.of_injective e.symm e.symm.injective
  letI : Fintype (MatchingSectorFiniteHeightContour M H) := Fintype.ofFinite _
  let η : MatchingSectorFiniteHeightContour M H := by
    refine ⟨γ, ?_⟩
    constructor
    · intro c hc
      exact hvanish 0 c (Or.inl hc)
    · intro c hc
      exact hvanish 0 c (Or.inr hc)
  change γ ∈ matchingSectorFiniteHeightReferenceCutoff M hM H reference
  unfold matchingSectorFiniteHeightReferenceCutoff
  apply Finset.mem_map.mpr
  refine ⟨η, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  simpa using hcompat

/- Statement — `matchingSectorFiniteHeightReferenceCutoff_eventually_contains_contour`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
private theorem matchingSectorFiniteHeightReferenceCutoff_eventually_contains_contour
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (γ : MatchingSectorContour n Θ₁ Θ₂ M)
    (hcompat : matchingSectorContourCompatibleWithReference reference γ) :
    ∀ᶠ H : ℕ in atTop,
      γ ∈ matchingSectorFiniteHeightReferenceCutoff M hM H reference
```

- `γ` is a fixed common-carrier contour and `hcompat` is its reference-interface condition.
- The `atTop` conclusion is cofinality of the physical height cutoffs for that contour.
- The proof applies `matchingSectorUrsellTuple_eventually_admitted` to the singleton tuple.
-/

/-- The local contour family for a finite window is eventually contained in the physical
finite-height cutoff. This is the cofinality step for transporting its local gas to the unique
matching-cylinder limit. -/
theorem matchingSectorFiniteHeightReferenceCutoff_eventually_contains_local
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
        matchingSectorFiniteHeightReferenceCutoff M hM H reference := by
  classical
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  change ∀ᶠ H : ℕ in atTop,
    ∀ γ ∈ U,
      γ ∈ matchingSectorFiniteHeightReferenceCutoff M hM H reference
  apply (Filter.eventually_all_finset U).2
  intro γ hγ
  have hγ' : γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r := by
    simpa [U] using hγ
  have hcompat : matchingSectorContourCompatibleWithReference reference γ := by
    exact (Finset.mem_filter.mp (by
      simpa [matchingSectorFixedInterfaceLocalContours] using hγ')).2
  exact matchingSectorFiniteHeightReferenceCutoff_eventually_contains_contour
    M hM reference γ hcompat

/- Statement — `matchingSectorFiniteHeightReferenceCutoff_eventually_contains_local`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFiniteHeightReferenceCutoff_eventually_contains_local
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ) :
    ∀ᶠ H : ℕ in atTop,
      matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
        matchingSectorFiniteHeightReferenceCutoff M hM H reference
```

- `A` and `r` determine the common local contour family.
- The conclusion says every member of that finite local family occurs at all sufficiently large
  physical heights.
- `hM` is used only to identify each height-admitted contour with its physical Ising contour.
-/

/-- The spin-window law of the common-carrier gas admitted by the physical height cutoff.
The carrier agrees with the finite-height image under `isingFiniteHeightContourEquiv`.
Source: §6.6.1 [`sec:ising-bubbles`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
@[expose] def matchingSectorFiniteHeightReferenceWindowPMF
    {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) : PMF (A → Bool) :=
  matchingSectorFiniteGasWindowPMF
    (ContourGas.finiteLaw
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M))
      (contourBoltzmannActivity β)
      (matchingSectorFiniteHeightReferenceCutoff M hM H reference))
    reference A

/- Statement — `matchingSectorFiniteHeightReferenceWindowPMF`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
@[expose] def matchingSectorFiniteHeightReferenceWindowPMF
    {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) : PMF (A → Bool)
```

- `H` is the physical finite-height cutoff, transported to the common contour carrier using
  `hM`.
- `reference` enforces the fixed-interface compatibility condition.
- `A` is the finite spin window, and the law is the normalized gas followed by filling parity.
-/

theorem matchingSectorContoursNear_finiteHeightReferenceCutoff_eq
    {n Θ₁ Θ₂ : ℕ+}
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hlocal : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
      reference A r ⊆ matchingSectorFiniteHeightReferenceCutoff M hM H reference) :
    matchingSectorContoursNear n Θ₁ Θ₂ M
      (matchingSectorFiniteHeightReferenceCutoff M hM H reference) A r =
        matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r := by
  classical
  ext γ
  rw [matchingSectorContoursNear, Finset.mem_filter,
    matchingSectorFixedInterfaceLocalContours, Finset.mem_filter]
  constructor
  · rintro ⟨hcut, hnear⟩
    refine ⟨(mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r γ).2 hnear, ?_⟩
    change γ ∈ matchingSectorFiniteHeightReferenceCutoff M hM H reference at hcut
    unfold matchingSectorFiniteHeightReferenceCutoff at hcut
    rcases Finset.mem_map.mp hcut with ⟨η, hη, hval⟩
    have hval' : (η : MatchingSectorContour n Θ₁ Θ₂ M) = γ := hval
    subst γ
    exact (Finset.mem_filter.mp hη).2
  · rintro ⟨hlocalγ, hcompat⟩
    refine ⟨?_, (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M A r γ).1 hlocalγ⟩
    have hlocalU : γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
        reference A r := Finset.mem_filter.mpr ⟨hlocalγ, hcompat⟩
    exact hlocal hlocalU

/-- Uniform switching estimate for a physical-height cutoff against the common local gas.
The constant is independent of the physical height, just as in the box cutoffs
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteHeightReferenceWindowTV_local :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFiniteHeightReferenceCutoff M hM H reference →
            jointLimitTV
              (matchingSectorFiniteHeightReferenceWindowPMF
                β M hM H reference A).toMeasure
              (matchingSectorFixedReferenceLocalWindowMeasure
                β n Θ₁ Θ₂ M reference A r) ≤
              (Fintype.card (A → Bool) : ℝ) *
                (C * (A.card : ℝ) * Real.exp (-c * β * r)) := by
  obtain ⟨β₀, C, c, hβ₀, hC, hc, hrestricted⟩ := isingContourKernel_restrictedGasTV
  refine ⟨β₀, C, c, hβ₀, hC, hc, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM H reference A r hlocal
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  let Carrier := ContourGasCarrier.Carrier G
  letI : DecidableEq G.Carrier :=
    (inferInstance : DecidableEq (MatchingSectorContour n Θ₁ Θ₂ M))
  let z : (cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)).Carrier → NNReal :=
    contourBoltzmannActivity β
  let S := matchingSectorFiniteHeightReferenceCutoff M hM H reference
  let U := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
  have hnear : matchingSectorContoursNear n Θ₁ Θ₂ M S A r = U :=
    matchingSectorContoursNear_finiteHeightReferenceCutoff_eq
      M hM H reference A r hlocal
  have hgas := hrestricted β hβ n Θ₁ Θ₂ M S r A reference
  have htv := matchingSectorFiniteGasWindowTV_le_jointLimitTV
    (ContourGas.finiteLaw (G := G) z S) (ContourGas.finiteLaw (G := G) z U)
    reference A
  unfold matchingSectorFixedReferenceLocalWindowMeasure
  rw [matchingSectorFixedReferenceLocalWindowPMF_eq_finiteGas]
  change jointLimitTV
      (finiteGasObservablePMF (ContourGas.finiteLaw (G := G) z S)
        (contourWindowSpins reference A)).toMeasure
      (finiteGasObservablePMF (ContourGas.finiteLaw (G := G) z U)
        (contourWindowSpins reference A)).toMeasure ≤ _
  have hbound : contourWindowTV
      (ContourGas.finiteLaw (G := G) z S)
      (ContourGas.finiteLaw (G := G) z U) reference A ≤
        C * (A.card : ℝ) * Real.exp (-c * β * r) := by
    simpa [G, z, S, U, hnear] using hgas
  exact htv.trans (mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _))

/- Statement — `matchingSectorFiniteHeightReferenceWindowTV_local`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFiniteHeightReferenceWindowTV_local :
    ∃ β₀ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂) (H : ℕ)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ),
            matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r ⊆
              matchingSectorFiniteHeightReferenceCutoff M hM H reference →
            jointLimitTV
              (matchingSectorFiniteHeightReferenceWindowPMF
                β M hM H reference A).toMeasure
              (matchingSectorFixedReferenceLocalWindowMeasure
                β n Θ₁ Θ₂ M reference A r) ≤
              (Fintype.card (A → Bool) : ℝ) *
                (C * (A.card : ℝ) * Real.exp (-c * β * r))
```

- `β₀,C,c` are uniform switching constants; `H` is the physical-height cutoff, and `hlocal`
  identifies its window law with the common local gas uniformly in height.
-/

private theorem mixingTransport_jointLimitTV_triangle
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν ξ : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ξ] :
    jointLimitTV μ ξ ≤ jointLimitTV μ ν + jointLimitTV ν ξ := by
  classical
  unfold jointLimitTV
  rw [tsum_fintype, tsum_fintype, tsum_fintype]
  calc
    _ ≤ ∑ x : Ω, (|μ.real {x} - ν.real {x}| + |ν.real {x} - ξ.real {x}|) :=
      Finset.sum_le_sum fun x hx => abs_sub_le
        (μ.real {x}) (ν.real {x}) (ξ.real {x})
    _ = _ := Finset.sum_add_distrib

/-- Covariance is continuous under full total-variation convergence on a finite observable
window. The estimate is the sum of the three bounded-integral errors for `f`, `g`, and `fg`;
it is used to pass uniform finite-height covariance estimates to the local-limit kernel. -/
theorem jointLimit_covariance_sub_le_tv
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : Ω → ℝ) (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg) :
    |jointLimitCovariance μ f g - jointLimitCovariance ν f g| ≤
      3 * Bf * Bg * jointLimitTV μ ν := by
  have hfg : ∀ x, |f x * g x| ≤ Bf * Bg := by
    intro x
    rw [abs_mul]
    exact mul_le_mul (hf x) (hg x) (abs_nonneg _) hBf
  have hIf := jointLimit_integral_sub_le_tv μ ν f hBf hf
  have hIg := jointLimit_integral_sub_le_tv μ ν g hBg hg
  have hIfg := jointLimit_integral_sub_le_tv μ ν (fun x => f x * g x)
    (mul_nonneg hBf hBg) hfg
  have hmeanF : |∫ x, f x ∂μ| ≤ Bf := jointLimit_integral_bound μ f Bf hf
  have hmeanG : |∫ x, g x ∂μ| ≤ Bg := jointLimit_integral_bound μ g Bg hg
  have hmeanF' : |∫ x, f x ∂ν| ≤ Bf := jointLimit_integral_bound ν f Bf hf
  have hmeanG' : |∫ x, g x ∂ν| ≤ Bg := jointLimit_integral_bound ν g Bg hg
  have hprod := jointLimit_product_error
    (∫ x, f x ∂μ) (∫ x, g x ∂μ) (∫ x, f x ∂ν) (∫ x, g x ∂ν)
    Bf Bg hmeanF' hmeanG
  unfold jointLimitCovariance
  calc
    _ = |((∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν) -
        ((∫ x, f x ∂μ) * ∫ x, g x ∂μ -
          (∫ x, f x ∂ν) * ∫ x, g x ∂ν)| := by congr 1 <;> ring
    _ ≤ |(∫ x, f x * g x ∂μ) - ∫ x, f x * g x ∂ν| +
        |(∫ x, f x ∂μ) * ∫ x, g x ∂μ -
          (∫ x, f x ∂ν) * ∫ x, g x ∂ν| := abs_sub _ _
    _ ≤ Bf * Bg * jointLimitTV μ ν +
        (Bg * (Bf * jointLimitTV μ ν) + Bf * (Bg * jointLimitTV μ ν)) :=
      add_le_add hIfg (hprod.trans (add_le_add
        (mul_le_mul_of_nonneg_left hIf hBg)
        (mul_le_mul_of_nonneg_left hIg hBf)))
    _ = 3 * Bf * Bg * jointLimitTV μ ν := by ring

/- Statement — `jointLimit_covariance_sub_le_tv`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem jointLimit_covariance_sub_le_tv
    {Ω : Type*} [Countable Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (f g : Ω → ℝ) (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg) :
    |jointLimitCovariance μ f g - jointLimitCovariance ν f g| ≤
      3 * Bf * Bg * jointLimitTV μ ν
```

- `μ,ν` are the two joint-window laws, and `f,g` are bounded observables on that same window.
- The result follows from the full `ℓ¹` total-variation convention and boundedness of `f,g,fg`.
-/

/-- A uniform eventual covariance bound passes through finite-state total-variation convergence.
The pointwise estimate `jointLimit_covariance_sub_le_tv` makes covariance converge, so the
closed order interval `[-K,K]` contains the limit whenever it contains the tail. -/
theorem jointLimit_covariance_bound_of_tendsto_tv
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hTV : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (f g : Ω → ℝ) (Bf Bg K : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg)
    (hbound : ∀ᶠ n : ℕ in atTop,
      |jointLimitCovariance (μ n) f g| ≤ K) :
    |jointLimitCovariance ν f g| ≤ K := by
  have herror (n : ℕ) := jointLimit_covariance_sub_le_tv
    (μ n) ν f g Bf Bg hBf hBg hf hg
  have herrorLim : Tendsto
      (fun n => |jointLimitCovariance (μ n) f g - jointLimitCovariance ν f g|)
      atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => abs_nonneg _)
      (fun n => herror n)
    simpa using hTV.const_mul (3 * Bf * Bg)
  have hcov : Tendsto (fun n => jointLimitCovariance (μ n) f g) atTop
      (𝓝 (jointLimitCovariance ν f g)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs] using herrorLim
  exact le_of_tendsto_of_tendsto hcov.abs tendsto_const_nhds hbound

/- Statement — `jointLimit_covariance_bound_of_tendsto_tv`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem jointLimit_covariance_bound_of_tendsto_tv
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (hTV : Tendsto (fun n => jointLimitTV (μ n) ν) atTop (𝓝 0))
    (f g : Ω → ℝ) (Bf Bg K : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
    (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg)
    (hbound : ∀ᶠ n : ℕ in atTop,
      |jointLimitCovariance (μ n) f g| ≤ K) :
    |jointLimitCovariance ν f g| ≤ K
```

- `hTV` is convergence of the joint observable window laws in full total variation.
- `hbound` is the finite-height separated-window covariance estimate, uniform on the tail.
- The conclusion is its bound for the selected limiting window law.
-/

private theorem mixingTransportGasAllowedFamily_finite {G : ContourGasCarrier}
    (S : Finset G.Carrier) :
    Finite (ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier)) := by
  let enc : ContourGas.GasAllowedFamily (G := G) (S : Set G.Carrier) → S.powerset :=
    fun F => ⟨F.val.val, Finset.mem_powerset.mpr F.property⟩
  have henc : Function.Injective enc := by
    intro X Y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun T : S.powerset => T.val) h
  exact Finite.of_injective enc henc

private theorem mixingTransport_expectation_one {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {S : Set G.Carrier}
    (π : ContourGas.Law z S) :
    ContourGas.expectation π (fun _ => (1 : ℝ)) = 1 := by
  unfold ContourGas.expectation
  simpa only [mul_one] using ContourGas.probability_sum π

private theorem mixingTransportDistanceWithin_symm
    {L : AddSubgroup HexCoord} {P : PeriodicHoneycombMatching L}
    {x y : MatchingCylinderCube P} {r : ℕ}
    (h : matchingCylinderDistanceWithin x y r) :
    matchingCylinderDistanceWithin y x r := by
  rcases h with ⟨d, hd, h₁, h₂, h₃⟩
  refine ⟨-d, ?_, ?_, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_neg, hd]
    abel
  · simpa using h₁
  · simpa using h₂
  · simpa using h₃

private theorem matchingSectorLocalGas_noForeignFilling_transport
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ matchingCylinderDistanceWithin a b (2 * r + 2))
    {γ : MatchingSectorContour n Θ₁ Θ₂ M}
    (hγ : γ ∈ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r)
    {v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)} (hv : v ∈ A) :
    filling γ v = false := by
  by_contra hfill
  have htrue : filling γ v = true := by
    cases hval : filling γ v with
    | false => exact False.elim (hfill hval)
    | true => rfl
  have hlocal : γ ∈ matchingSectorLocalContours n Θ₁ Θ₂ M B r :=
    (mem_matchingSectorLocalContourFinset n Θ₁ Θ₂ M B r γ).mp
      (Finset.mem_filter.mp hγ).1
  have hregion : v ∈ matchingCylinderContourRegion
      (matchingSectorGeometricContour n Θ₁ Θ₂ M γ) := Or.inl htrue
  have hhat : v ∈ matchingSectorContourHat n Θ₁ Θ₂ M γ := by
    refine ⟨v, hregion, ?_⟩
    refine ⟨0, ?_, ?_, ?_, ?_⟩
    · calc
        QuotientAddGroup.mk 0 = 0 := by simp
        _ = v - v := by simp
    · simp
    · simp
    · simp
  obtain ⟨b, hb, hvb⟩ := hlocal hhat
  exact hsep v hv b hb (matchingCylinderDistanceWithin_mono hvb (by omega))

private theorem matchingSectorReconstructSpin_union_left_transport
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ matchingCylinderDistanceWithin a b (2 * r + 2))
    (X : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hX : X ⊆ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r)
    (Y : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hY : Y ⊆ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r)
    {v : CubeClass (contourSectorLattice n Θ₁ Θ₂ M)} (hv : v ∈ A) :
    matchingSectorReconstructSpin reference (X ∪ Y) v =
      matchingSectorReconstructSpin reference X v := by
  have hfilter :
      (X ∪ Y).filter (fun γ => filling γ v = true) =
        X.filter (fun γ => filling γ v = true) := by
    ext γ
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hγ | hγ, hfill⟩
      · exact ⟨hγ, hfill⟩
      · have hfalse := matchingSectorLocalGas_noForeignFilling_transport
          n Θ₁ Θ₂ M reference A B r hsep (hY hγ) hv
        rw [hfalse] at hfill
        cases hfill
    · rintro ⟨hγ, hfill⟩
      exact ⟨Or.inl hγ, hfill⟩
  simp [matchingSectorReconstructSpin, hfilter]

private theorem mixingTransportFinsetUnion_eq_of_decidableEq
    {α : Type*} (d₁ d₂ : DecidableEq α) (S T : Finset α) :
    @Union.union (Finset α) (@Finset.instUnion α d₁) S T =
      @Union.union (Finset α) (@Finset.instUnion α d₂) S T := by
  apply Finset.ext
  intro a
  have h₁ : a ∈ @Union.union (Finset α) (@Finset.instUnion α d₁) S T ↔
      a ∈ S ∨ a ∈ T := by
    letI : DecidableEq α := d₁
    exact Finset.mem_union
  have h₂ : a ∈ @Union.union (Finset α) (@Finset.instUnion α d₂) S T ↔
      a ∈ S ∨ a ∈ T := by
    letI : DecidableEq α := d₂
    exact Finset.mem_union
  exact h₁.trans h₂.symm

/-- The gas restricted to the two separated local contour classes has zero covariance between
observables on the two windows. It is the product-law step of the source mixing argument. -/
theorem matchingSectorFixedReferenceLocalUnion_covariance_eq_zero
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (β : ℝ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B,
      ¬ matchingCylinderDistanceWithin a b (2 * r + 2))
    (X Y : Finset (MatchingSectorContour n Θ₁ Θ₂ M))
    (hX : X ⊆ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r)
    (hY : Y ⊆ matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r)
    (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ) :
    let W := A ∪ B
    let UA := X
    let UB := Y
    let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)
    let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
    let T : Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
      @Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
        (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
          Subtype.instDecidableEq) UA UB
    let π := ContourGas.finiteLaw (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) z T
    let μ := (finiteGasObservablePMF π (contourWindowSpins reference W)).toMeasure
    jointLimitCovariance μ
      (fun s : W → Bool => f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩))
      (fun s : W → Bool => g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩)) = 0 := by
  classical
  let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
    (contourSectorHeight n Θ₁ Θ₂ M)
  letI : DecidableEq (MatchingSectorContour n Θ₁ Θ₂ M) := Subtype.instDecidableEq
  let W := A ∪ B
  let UA := X
  let UB := Y
  let T : Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
    @Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
      (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
        Subtype.instDecidableEq) UA UB
  let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal := contourBoltzmannActivity β
  let U : Finset (MatchingSectorContour n Θ₁ Θ₂ M) :=
    @Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
      (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
        (fun a b => Classical.propDecidable (a = b))) UA UB
  let πT := ContourGas.finiteLaw (G := G) z T
  let πA := ContourGas.finiteLaw
    (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) z UA
  let πB := ContourGas.finiteLaw
    (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)) z UB
  let obsW : Finset (MatchingSectorContour n Θ₁ Θ₂ M) → W → Bool :=
    contourWindowSpins reference W
  let obsA (X : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) : A → Bool :=
    fun a => matchingSectorReconstructSpin reference X a.val
  let obsB (X : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) : B → Bool :=
    fun b => matchingSectorReconstructSpin reference X b.val
  let projA : (W → Bool) → A → Bool := fun s a =>
    s ⟨a.val, Finset.mem_union_left B a.property⟩
  let projB : (W → Bool) → B → Bool := fun s b =>
    s ⟨b.val, Finset.mem_union_right A b.property⟩
  let fW : (W → Bool) → ℝ := fun s => f (projA s)
  let gW : (W → Bool) → ℝ := fun s => g (projB s)
  let μT := (finiteGasObservablePMF πT obsW).toMeasure
  have hobsA (X : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
      projA (obsW X) = obsA X := by
    funext a
    rfl
  have hobsB (X : Finset (MatchingSectorContour n Θ₁ Θ₂ M)) :
      projB (obsW X) = obsB X := by
    funext b
    rfl
  obtain ⟨hdis₀, hcross₀⟩ := matchingSectorFixedInterfaceLocalContours_separated
    n Θ₁ Θ₂ M reference A B r hsep
  have hdis : Disjoint UA UB := by
    apply Finset.disjoint_left.mpr
    intro γ hγX hγY
    exact (Finset.disjoint_left.mp hdis₀) (hX hγX) (hY hγY)
  have hcross : ∀ a ∈ UA, ∀ b ∈ UB, Compatible G a b := by
    intro a ha b hb
    exact hcross₀ a (hX ha) b (hY hb)
  let fObs : Finset (MatchingSectorContour n Θ₁ Θ₂ M) → ℝ := fun X =>
    f (fun v => matchingSectorReconstructSpin reference X v.val)
  let gObs : Finset (MatchingSectorContour n Θ₁ Θ₂ M) → ℝ := fun X =>
    g (fun v => matchingSectorReconstructSpin reference X v.val)
  have hUT : T = U := by
    ext γ
    simp [T, U]
  let Tset : Set (MatchingSectorContour n Θ₁ Θ₂ M) := ↑T
  letI : Finite (ContourGas.GasAllowedFamily (G := G) Tset) :=
    mixingTransportGasAllowedFamily_finite (G := G) T
  letI : Fintype (ContourGas.GasAllowedFamily (G := G) Tset) :=
    Fintype.ofFinite _
  letI : MeasurableSpace (ContourGas.GasAllowedFamily (G := G) Tset) := ⊤
  letI : MeasurableSingletonClass (ContourGas.GasAllowedFamily (G := G) Tset) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (A → Bool) := inferInstance
  letI : MeasurableSpace (B → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (B → Bool) := inferInstance
  have hobs : Measurable (fun X : ContourGas.GasAllowedFamily (G := G)
      Tset => obsW X.val.val) :=
    measurable_of_countable _
  have hfW : Measurable fW := measurable_of_countable _
  have hgW : Measurable gW := measurable_of_countable _
  have hfgW : Measurable (fun s => fW s * gW s) := measurable_of_countable _
  have hIntF : (∫ s, fW s ∂μT) =
      ContourGas.expectation πT (fun X => f (obsA X)) := by
    have h := @finiteGasObservable_finiteLaw_integral_eq_expectation
      G z T πT (W → Bool) MeasurableSpace.pi inferInstance
      (inferInstance : MeasurableSpace (ContourGas.GasAllowedFamily (G := G) Tset))
      (inferInstance : MeasurableSingletonClass
        (ContourGas.GasAllowedFamily (G := G) Tset)) obsW fW hobs hfW
    calc
      _ = ∫ s, fW s ∂(finiteGasObservablePMF πT obsW).toMeasure := by rfl
      _ = ContourGas.expectation πT (fun X => f (projA (obsW X))) := by
        simpa only [fW] using h
      _ = _ := congrArg (ContourGas.expectation πT) (by
        funext X
        change f (projA (obsW X)) = f (obsA X)
        exact congrArg f (hobsA X))
  have hIntG : (∫ s, gW s ∂μT) =
      ContourGas.expectation πT (fun X => g (obsB X)) := by
    have h := @finiteGasObservable_finiteLaw_integral_eq_expectation
      G z T πT (W → Bool) MeasurableSpace.pi inferInstance
      (inferInstance : MeasurableSpace (ContourGas.GasAllowedFamily (G := G) Tset))
      (inferInstance : MeasurableSingletonClass
        (ContourGas.GasAllowedFamily (G := G) Tset)) obsW gW hobs hgW
    calc
      _ = ∫ s, gW s ∂(finiteGasObservablePMF πT obsW).toMeasure := by rfl
      _ = ContourGas.expectation πT (fun X => g (projB (obsW X))) := by
        simpa only [gW] using h
      _ = _ := congrArg (ContourGas.expectation πT) (by
        funext X
        change g (projB (obsW X)) = g (obsB X)
        exact congrArg g (hobsB X))
  have hIntFG : (∫ s, fW s * gW s ∂μT) =
      ContourGas.expectation πT (fun X => f (obsA X) * g (obsB X)) := by
    have h := @finiteGasObservable_finiteLaw_integral_eq_expectation
      G z T πT (W → Bool) MeasurableSpace.pi inferInstance
      (inferInstance : MeasurableSpace (ContourGas.GasAllowedFamily (G := G) Tset))
      (inferInstance : MeasurableSingletonClass
        (ContourGas.GasAllowedFamily (G := G) Tset)) obsW
      (fun s => fW s * gW s) hobs hfgW
    calc
      _ = ∫ s, (fun s => fW s * gW s) s ∂
          (finiteGasObservablePMF πT obsW).toMeasure := by rfl
      _ = ContourGas.expectation πT (fun X =>
          fW (obsW X) * gW (obsW X)) := h
      _ = _ := congrArg (ContourGas.expectation πT) (by
        funext X
        change f (projA (obsW X)) * g (projB (obsW X)) =
          f (obsA X) * g (obsB X)
        rw [hobsA X, hobsB X])
  have hfactor : ContourGas.expectation πT
      (fun X => fObs X * gObs X) =
      ContourGas.expectation πA fObs * ContourGas.expectation πB gObs := by
    have hprod := @splitGasFamily_expectation_mul G UA UB hdis hcross z fObs gObs
        (by
          intro X' hX' Y' hY'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at X'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at Y'
          dsimp [fObs]
          congr 1
          funext v
          have hleft := matchingSectorReconstructSpin_union_left_transport
            n Θ₁ Θ₂ M reference A B r hsep X' (Finset.Subset.trans hX' hX)
            Y' (Finset.Subset.trans hY' hY) v.property
          change matchingSectorReconstructSpin reference
            (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
              (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                (fun a b => Classical.propDecidable (a = b))) X' Y') v.val =
            matchingSectorReconstructSpin reference X' v.val
          have hUnion :
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) X' Y') =
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  Subtype.instDecidableEq) X' Y') := by
            exact mixingTransportFinsetUnion_eq_of_decidableEq
              (fun a b => Classical.propDecidable (a = b))
              Subtype.instDecidableEq X' Y'
          rw [← hUnion] at hleft
          exact hleft)
        (by
          intro X' hX' Y' hY'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at X'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at Y'
          dsimp [gObs]
          congr 1
          funext v
          have hleft := matchingSectorReconstructSpin_union_left_transport
            n Θ₁ Θ₂ M reference B A r
            (fun b hb a ha hdist =>
              hsep a ha b hb (mixingTransportDistanceWithin_symm hdist))
            Y' (Finset.Subset.trans hY' hY) X' (Finset.Subset.trans hX' hX)
            v.property
          have hcomm :
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) X' Y') =
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) Y' X') := by
            letI : DecidableEq (MatchingSectorContour n Θ₁ Θ₂ M) :=
              fun a b => Classical.propDecidable (a = b)
            exact Finset.union_comm _ _
          change matchingSectorReconstructSpin reference
            (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
              (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                (fun a b => Classical.propDecidable (a = b))) X' Y') v.val =
            matchingSectorReconstructSpin reference Y' v.val
          rw [hcomm]
          have hUnion :
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) Y' X') =
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  Subtype.instDecidableEq) Y' X') := by
            exact mixingTransportFinsetUnion_eq_of_decidableEq
              (fun a b => Classical.propDecidable (a = b))
              Subtype.instDecidableEq Y' X'
          rw [← hUnion] at hleft
          exact hleft)
    calc
      ContourGas.expectation πT (fun X => fObs X * gObs X) =
          ContourGas.expectation (ContourGas.finiteLaw (G := G) z U)
            (fun X => fObs X * gObs X) := by
        exact congrArg (fun S => ContourGas.expectation
          (ContourGas.finiteLaw (G := G) z S)
          (fun X => fObs X * gObs X)) hUT
      _ = ContourGas.expectation πA fObs * ContourGas.expectation πB gObs := by
        change ContourGas.expectation (ContourGas.finiteLaw (G := G) z U)
            (fun X => fObs X * gObs X) =
          ContourGas.expectation (ContourGas.finiteLaw (G := G) z UA) fObs *
            ContourGas.expectation (ContourGas.finiteLaw (G := G) z UB) gObs
        exact hprod
  have hmeanF : ContourGas.expectation πT fObs =
      ContourGas.expectation πA fObs := by
    have hunit : ContourGas.expectation πB (fun _ => (1 : ℝ)) = 1 :=
      mixingTransport_expectation_one πB
    have hprod := @splitGasFamily_expectation_mul G UA UB hdis hcross z fObs
        (fun _ => (1 : ℝ))
        (by
          intro X' hX' Y' hY'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at X'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at Y'
          dsimp [fObs]
          congr 1
          funext v
          have hleft := matchingSectorReconstructSpin_union_left_transport
            n Θ₁ Θ₂ M reference A B r hsep X' (Finset.Subset.trans hX' hX)
            Y' (Finset.Subset.trans hY' hY) v.property
          change matchingSectorReconstructSpin reference
            (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
              (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                (fun a b => Classical.propDecidable (a = b))) X' Y') v.val =
            matchingSectorReconstructSpin reference X' v.val
          have hUnion :
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) X' Y') =
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  Subtype.instDecidableEq) X' Y') := by
            exact mixingTransportFinsetUnion_eq_of_decidableEq
              (fun a b => Classical.propDecidable (a = b))
              Subtype.instDecidableEq X' Y'
          rw [← hUnion] at hleft
          exact hleft)
        (by intro X' hX' Y' hY'; simp)
    calc
      ContourGas.expectation πT fObs =
          ContourGas.expectation πT (fun X => fObs X * (1 : ℝ)) := by simp
      _ = ContourGas.expectation πA fObs *
          ContourGas.expectation πB (fun _ => (1 : ℝ)) := by
        calc
          ContourGas.expectation πT (fun X => fObs X * (1 : ℝ)) =
              ContourGas.expectation
                (ContourGas.finiteLaw (G := G) z U)
                (fun X => fObs X * (1 : ℝ)) := by
                  exact congrArg (fun S => ContourGas.expectation
                    (ContourGas.finiteLaw (G := G) z S)
                    (fun X => fObs X * (1 : ℝ))) hUT
          _ = ContourGas.expectation πA fObs *
              ContourGas.expectation πB (fun _ => (1 : ℝ)) := by
                change ContourGas.expectation (ContourGas.finiteLaw (G := G) z U)
                    (fun X => fObs X * (1 : ℝ)) =
                  ContourGas.expectation (ContourGas.finiteLaw (G := G) z UA) fObs *
                    ContourGas.expectation (ContourGas.finiteLaw (G := G) z UB)
                      (fun _ => (1 : ℝ))
                exact hprod
      _ = ContourGas.expectation πA fObs := by rw [hunit, mul_one]
  have hmeanG : ContourGas.expectation πT gObs =
      ContourGas.expectation πB gObs := by
    have hunit : ContourGas.expectation πA (fun _ => (1 : ℝ)) = 1 :=
      mixingTransport_expectation_one πA
    have hprod := @splitGasFamily_expectation_mul G UA UB hdis hcross z
        (fun _ => (1 : ℝ)) gObs
        (by intro X' hX' Y' hY'; simp)
        (by
          intro X' hX' Y' hY'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at X'
          change Finset (MatchingSectorContour n Θ₁ Θ₂ M) at Y'
          dsimp [gObs]
          congr 1
          funext v
          have hleft := matchingSectorReconstructSpin_union_left_transport
            n Θ₁ Θ₂ M reference B A r
            (fun b hb a ha hdist =>
              hsep a ha b hb (mixingTransportDistanceWithin_symm hdist))
            Y' (Finset.Subset.trans hY' hY) X' (Finset.Subset.trans hX' hX)
            v.property
          have hcomm :
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) X' Y') =
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) Y' X') := by
            letI : DecidableEq (MatchingSectorContour n Θ₁ Θ₂ M) :=
              fun a b => Classical.propDecidable (a = b)
            exact Finset.union_comm _ _
          change matchingSectorReconstructSpin reference
            (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
              (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                (fun a b => Classical.propDecidable (a = b))) X' Y') v.val =
            matchingSectorReconstructSpin reference Y' v.val
          rw [hcomm]
          have hUnion :
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  (fun a b => Classical.propDecidable (a = b))) Y' X') =
              (@Union.union (Finset (MatchingSectorContour n Θ₁ Θ₂ M))
                (@Finset.instUnion (MatchingSectorContour n Θ₁ Θ₂ M)
                  Subtype.instDecidableEq) Y' X') := by
            exact mixingTransportFinsetUnion_eq_of_decidableEq
              (fun a b => Classical.propDecidable (a = b))
              Subtype.instDecidableEq Y' X'
          rw [← hUnion] at hleft
          exact hleft)
    calc
      ContourGas.expectation πT gObs =
          ContourGas.expectation πT (fun X => (1 : ℝ) * gObs X) := by simp
      _ = ContourGas.expectation πA (fun _ => (1 : ℝ)) *
          ContourGas.expectation πB gObs := by
        calc
          ContourGas.expectation πT (fun X => (1 : ℝ) * gObs X) =
              ContourGas.expectation
                (ContourGas.finiteLaw (G := G) z U)
                (fun X => (1 : ℝ) * gObs X) := by
                  exact congrArg (fun S => ContourGas.expectation
                    (ContourGas.finiteLaw (G := G) z S)
                    (fun X => (1 : ℝ) * gObs X)) hUT
          _ = ContourGas.expectation πA (fun _ => (1 : ℝ)) *
              ContourGas.expectation πB gObs := by
                change ContourGas.expectation (ContourGas.finiteLaw (G := G) z U)
                    (fun X => (1 : ℝ) * gObs X) =
                  ContourGas.expectation (ContourGas.finiteLaw (G := G) z UA)
                    (fun _ => (1 : ℝ)) *
                  ContourGas.expectation (ContourGas.finiteLaw (G := G) z UB) gObs
                exact hprod
      _ = ContourGas.expectation πB gObs := by rw [hunit, one_mul]
  have hcov : jointLimitCovariance μT fW gW = 0 := by
    unfold jointLimitCovariance
    rw [hIntFG, hIntF, hIntG]
    change ContourGas.expectation πT (fun X => fObs X * gObs X) -
        ContourGas.expectation πT fObs * ContourGas.expectation πT gObs = 0
    rw [hfactor, hmeanF, hmeanG]
    ring
  have hμ : μT = (finiteGasObservablePMF
      (ContourGas.finiteLaw (G := G) z T) obsW).toMeasure := by
    change (finiteGasObservablePMF (ContourGas.finiteLaw (G := G) z T) obsW).toMeasure = _
    rfl
  rw [hμ] at hcov
  simpa [W, G, UA, UB, z, πT, obsW, μT, projA, projB, fW, gW,
    MatchingSectorContour, Contour, cylinderContourGas] using hcov

/- Statement — `matchingSectorFixedReferenceLocalUnion_covariance_eq_zero`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]): for separated windows `A,B`, arbitrary subfamilies
`X ⊆ local(A)` and `Y ⊆ local(B)`, and bounded observables `f,g`, the covariance of their
restrictions under the finite gas on `X ∪ Y` is zero. This extends the source product-law step
to the subfamilies admitted by each finite-height cutoff. -/

/-- The first coordinate of the spin/empty-base window is its ordinary cutoff spin window.
This identifies the finite-law window carrier used in the cofinal transport. -/
theorem matchingSectorFixedReferenceCutoffWindow_eq_jointLimitWindow_fst
    (β : ℝ) (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂)) (m : ℕ)
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    (jointLimitWindowLaw
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map Prod.fst =
      (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure := by
  classical
  have hrestr : Measurable
      (fun s : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool => A.restrict s) :=
    Finset.measurable_restrict A
  calc
    (jointLimitWindowLaw
      (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅).map Prod.fst =
        (matchingSectorFixedReferenceSpinMeasure β n Θ₁ Θ₂ M m reference).map A.restrict := by
          unfold jointLimitWindowLaw matchingSectorFixedReferenceJointMeasure
          rw [Measure.map_map measurable_fst (jointLimitProjection_measurable A ∅)]
          rw [Measure.map_map
            (Measurable.comp measurable_fst (jointLimitProjection_measurable A ∅))
            measurable_prodMk_right]
          simp [jointLimitProjection, Function.comp_def]
    _ = (matchingSectorFixedReferenceCutoffWindowPMF
        β n Θ₁ Θ₂ M m reference A).toMeasure := by
          rw [matchingSectorFixedReferenceSpinMeasure]
          rw [PMF.toMeasure_map A.restrict
            (matchingSectorFixedReferenceSpinPMF β n Θ₁ Θ₂ M m reference) hrestr]
          rfl

@[expose] def matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
    (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) : Measure (A → Bool) :=
  (jointLimitWindowLaw
    (matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference)
    A ∅).map Prod.fst

instance matchingSectorFixedReferenceLocalLimitSpinWindowMeasure_probability
    (β : ℝ) (hβ : matchingSectorFixedReferenceLocalLimitThreshold ≤ β)
    (n Θ₁ Θ₂ : ℕ+)
    (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
    (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
    (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) :
    IsProbabilityMeasure
      (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
        β hβ n Θ₁ Θ₂ M reference A) := by
  letI : IsProbabilityMeasure
      (matchingSectorFixedReferenceLocalLimitJointMeasure β hβ n Θ₁ Θ₂ M reference) :=
    matchingSectorFixedReferenceLocalLimitJointMeasure_probability
      β hβ n Θ₁ Θ₂ M reference
  unfold matchingSectorFixedReferenceLocalLimitSpinWindowMeasure jointLimitWindowLaw
  infer_instance

private theorem mixingTransport_jointLimitTV_symm
    {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ ν : Measure Ω) : jointLimitTV μ ν = jointLimitTV ν μ := by
  classical
  unfold jointLimitTV
  rw [tsum_fintype, tsum_fintype]
  apply Finset.sum_congr rfl
  intro x hx
  exact abs_sub_comm _ _

/-- The physical-height cutoff laws converge in total variation on every finite spin window to
the selected fixed-reference local-limit kernel. The proof fixes one local contour family,
uses uniform switching on each cofinal cutoff, and then sends the matching-cylinder cutoff to
the selected limit (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFiniteHeightReferenceWindow_tendsto_localLimit :
    ∃ β₀ : ℝ, ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
      0 < β₀ ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
          Tendsto
            (fun H => jointLimitTV
              (matchingSectorFiniteHeightReferenceWindowPMF
                β M hM H reference A).toMeasure
              (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference A)) atTop (𝓝 0) := by
  obtain ⟨βS, CS, cS, hβS, hCS, hcS, hS⟩ :=
    matchingSectorFiniteHeightReferenceWindowTV_local
  obtain ⟨βR, CR, cR, hβR, hCR, hcR, hR⟩ :=
    matchingSectorFixedReferenceCutoffWindowTV_local
  let β₀ := max βS (max βR matchingSectorFixedReferenceLocalLimitThreshold)
  have hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨β₀, hβ₀L,
    lt_of_lt_of_le hβS (le_max_left _ _), ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM reference A
  have hβL : matchingSectorFixedReferenceLocalLimitThreshold ≤ β :=
    le_trans hβ₀L hβ
  change max βS (max βR matchingSectorFixedReferenceLocalLimitThreshold) ≤ β at hβ
  have hβS' : βS ≤ β := le_trans (le_max_left βS _) hβ
  have hβR' : βR ≤ β :=
    le_trans (le_trans (le_max_left βR _) (le_max_right βS _)) hβ
  let Q := matchingSectorFixedReferenceLocalLimitJointMeasure β hβL n Θ₁ Θ₂ M reference
  let νlim := matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
    β hβL n Θ₁ Θ₂ M reference A
  let νlocal (r : ℕ) :=
    matchingSectorFixedReferenceLocalWindowMeasure β n Θ₁ Θ₂ M reference A r
  let μheight (H : ℕ) :=
    (matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference A).toMeasure
  let μbox (m : ℕ) :=
    (matchingSectorFixedReferenceCutoffWindowPMF β n Θ₁ Θ₂ M m reference A).toMeasure
  letI : IsProbabilityMeasure Q :=
    matchingSectorFixedReferenceLocalLimitJointMeasure_probability
      β hβL n Θ₁ Θ₂ M reference
  have hμheight (H : ℕ) : IsProbabilityMeasure (μheight H) := by
    dsimp [μheight, matchingSectorFiniteHeightReferenceWindowPMF]
    infer_instance
  have hμbox (m : ℕ) : IsProbabilityMeasure (μbox m) := by
    dsimp [μbox]
    infer_instance
  have hνlocal (r : ℕ) : IsProbabilityMeasure (νlocal r) := by
    dsimp [νlocal]
    infer_instance
  letI : ∀ H, IsProbabilityMeasure (μheight H) := hμheight
  letI : ∀ m, IsProbabilityMeasure (μbox m) := hμbox
  letI : ∀ r, IsProbabilityMeasure (νlocal r) := hνlocal
  letI : IsProbabilityMeasure νlim := by
    dsimp [νlim]
    infer_instance
  letI : Countable (CubeClass (contourSectorLattice n Θ₁ Θ₂ M)) :=
    QuotientAddGroup.mk_surjective.countable
  have hpairLimit := matchingSectorFixedReferenceLocalLimitKernel_windowConverges
    β hβL n Θ₁ Θ₂ M reference A
  have hcontract (m : ℕ) : jointLimitTV (μbox m) νlim ≤
      jointLimitTV
        (jointLimitWindowLaw
          (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
        (jointLimitWindowLaw Q A ∅) := by
    have h := jointLimitTV_kernel_contraction
      (jointLimitWindowLaw
        (matchingSectorFixedReferenceJointMeasure β n Θ₁ Θ₂ M m reference) A ∅)
      (jointLimitWindowLaw Q A ∅)
      (ProbabilityTheory.Kernel.deterministic
        (fun x : (A → Bool) ×
          (↥(∅ : Finset Empty) → Bool) => x.1)
        measurable_fst)
    simp only [Measure.deterministic_comp_eq_map measurable_fst] at h
    simpa [μbox, νlim, Q, matchingSectorFixedReferenceLocalLimitSpinWindowMeasure,
      matchingSectorFixedReferenceCutoffWindow_eq_jointLimitWindow_fst] using h
  have hboxLimit : Tendsto (fun m => jointLimitTV (μbox m) νlim) atTop (𝓝 0) :=
    squeeze_zero (fun m => by
      unfold jointLimitTV
      exact tsum_nonneg (fun _ => abs_nonneg _)) hcontract hpairLimit
  letI : Fintype (A → Bool) := inferInstance
  letI : MeasurableSpace (A → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (A → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (A → Bool) := inferInstance
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  let N : ℝ := (Fintype.card (A → Bool) : ℝ)
  let eS : ℕ → ℝ := fun r => N * (CS * (A.card : ℝ) *
    Real.exp (-cS * β * (r : ℝ)))
  let eR : ℕ → ℝ := fun r => N * (CR * (A.card : ℝ) *
    Real.exp (-cR * β * (r : ℝ)))
  let qS : ℝ := cS * β
  let qR : ℝ := cR * β
  have hqS : 0 < qS := mul_pos hcS (lt_of_lt_of_le hβS hβS')
  have hqR : 0 < qR := mul_pos hcR (lt_of_lt_of_le hβR hβR')
  have hlinS : Tendsto (fun r : ℕ => qS * (r : ℝ)) atTop atTop := by
    simpa [qS] using (tendsto_natCast_atTop_atTop.const_mul_atTop hqS)
  have hlinR : Tendsto (fun r : ℕ => qR * (r : ℝ)) atTop atTop := by
    simpa [qR] using (tendsto_natCast_atTop_atTop.const_mul_atTop hqR)
  have hexpS : Tendsto (fun r : ℕ => Real.exp (-qS * (r : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinS
  have hexpR : Tendsto (fun r : ℕ => Real.exp (-qR * (r : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlinR
  let DS : ℝ := N * (CS * (A.card : ℝ))
  let DR : ℝ := N * (CR * (A.card : ℝ))
  have heS : eS = fun (r : ℕ) => DS * Real.exp (-qS * (r : ℝ)) := by
    funext r
    dsimp [eS, DS, qS]
    ring
  have heR : eR = fun (r : ℕ) => DR * Real.exp (-qR * (r : ℝ)) := by
    funext r
    dsimp [eR, DR, qR]
    ring
  have hdecS : Tendsto eS atTop (𝓝 0) := by
    rw [heS]
    simpa using hexpS.const_mul DS
  have hdecR : Tendsto eR atTop (𝓝 0) := by
    rw [heR]
    simpa using hexpR.const_mul DR
  have hdec : Tendsto (fun r => eS r + eR r) atTop (𝓝 0) := by
    simpa using hdecS.add hdecR
  obtain ⟨r, hr⟩ := (hdec.eventually
    (Iio_mem_nhds (show 0 < ε / 3 by linarith))).exists
  have hHcofinal := matchingSectorFiniteHeightReferenceCutoff_eventually_contains_local
    M hM reference A r
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.1 hHcofinal
  obtain ⟨m₀, hm₀r, hm₀local⟩ :=
    matchingSectorFixedInterfaceLocalContours_eventually_subset
      n Θ₁ Θ₂ M reference A r
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.1 (hboxLimit.eventually
    (Iio_mem_nhds (show 0 < ε / 3 by linarith)))
  let m := max m₀ m₁
  have hmlocal : matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M
      reference A r ⊆ matchingSectorFixedInterfaceCutoff n Θ₁ Θ₂ M m reference := by
    exact hm₀local.trans (matchingSectorFixedInterfaceCutoff_mono
      n Θ₁ Θ₂ M reference (Nat.le_max_left m₀ m₁))
  have hmlimit : jointLimitTV (μbox m) νlim < ε / 3 := hm₁ m (Nat.le_max_right m₀ m₁)
  have hsmall : ∀ᶠ H : ℕ in atTop,
      jointLimitTV (μheight H) νlim < ε := by
    filter_upwards [eventually_atTop.2 ⟨H₀, hH₀⟩] with H hH
    have hheightLocal : jointLimitTV (μheight H) (νlocal r) ≤ eS r := by
      simpa [μheight, νlocal, eS, N] using
        hS β hβS' n Θ₁ Θ₂ M hM H reference A r hH
    have hboxLocal : jointLimitTV (μbox m) (νlocal r) ≤ eR r := by
      simpa [μbox, νlocal, eR, N] using
        hR β hβR' n Θ₁ Θ₂ M reference A r m hmlocal
    have htri₁ := mixingTransport_jointLimitTV_triangle (μheight H) (νlocal r) (μbox m)
    have htri₂ := mixingTransport_jointLimitTV_triangle (μheight H) (μbox m) νlim
    have hlocalBox : jointLimitTV (νlocal r) (μbox m) ≤ eR r := by
      rw [mixingTransport_jointLimitTV_symm]
      exact hboxLocal
    have htotal : jointLimitTV (μheight H) νlim ≤
        eS r + eR r + jointLimitTV (μbox m) νlim := by
      calc
        _ ≤ jointLimitTV (μheight H) (μbox m) + jointLimitTV (μbox m) νlim := htri₂
        _ ≤ (jointLimitTV (μheight H) (νlocal r) +
            jointLimitTV (νlocal r) (μbox m)) + jointLimitTV (μbox m) νlim :=
          add_le_add htri₁ le_rfl
        _ ≤ eS r + eR r + jointLimitTV (μbox m) νlim := by
          nlinarith [hheightLocal, hlocalBox]
    have hstrict : eS r + eR r + jointLimitTV (μbox m) νlim < ε := by
      linarith
    exact lt_of_le_of_lt htotal hstrict
  have hsmallDist : ∀ᶠ H : ℕ in atTop,
      dist (jointLimitTV (μheight H) νlim) 0 < ε := by
    filter_upwards [hsmall] with H hh
    have hnonneg : 0 ≤ jointLimitTV (μheight H) νlim := by
      unfold jointLimitTV
      exact tsum_nonneg (fun _ => abs_nonneg _)
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hh
  exact Filter.eventually_atTop.1 hsmallDist

/- Statement — `matchingSectorFiniteHeightReferenceWindow_tendsto_localLimit`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem matchingSectorFiniteHeightReferenceWindow_tendsto_localLimit :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        0 < β₀ ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))),
          Tendsto
            (fun H => jointLimitTV
              (matchingSectorFiniteHeightReferenceWindowPMF
                β M hM H reference A).toMeasure
              (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
                β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference A)) atTop (𝓝 0)
```

- `β₀` exceeds the construction threshold, and the limit is the fixed-reference law.
- `H` exhausts physical height; cofinality and cutoff-uniform switching give full-window TV
  convergence to the selected law.
-/

/-- The selected fixed-reference spin kernel has exponential covariance decay by passing the
uniform finite-height bound through the full-window TV convergence (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem matchingSectorFixedReferenceLocalLimit_mixing_bound :
    ∃ β₀ : ℝ, ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
      ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
          (hsep : ∀ a ∈ A, ∀ b ∈ B,
            ¬ matchingCylinderDistanceWithin a b (2 * r + 2))
          (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          let W := A ∪ B
          |jointLimitCovariance
            (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
              β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference W)
            (fun s : W → Bool =>
              f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : W → Bool =>
              g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
              Real.exp (-c * β * r) := by
  obtain ⟨βS, CS, cS, hβS, hCS, hcS, hswitch⟩ :=
    matchingSectorFiniteHeightUnionLocalGasTV
  obtain ⟨βT, hβT₀L, hβT, htransport⟩ :=
    matchingSectorFiniteHeightReferenceWindow_tendsto_localLimit
  let β₀ := max (max βS βT) matchingSectorFixedReferenceLocalLimitThreshold
  let C := 6 * CS
  have hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀ :=
    le_max_right _ _
  refine ⟨β₀, hβ₀L, C, cS, lt_of_lt_of_le hβS
      (le_trans (le_max_left _ _) (le_max_left _ _)), by positivity,
    hcS, ?_⟩
  intro β hβ n Θ₁ Θ₂ M hM reference A B r hsep f g Bf Bg hBf hBg hf hg
  have hβL : matchingSectorFixedReferenceLocalLimitThreshold ≤ β :=
    le_trans hβ₀L hβ
  have hβS' : βS ≤ β :=
    le_trans (le_max_left βS _) (le_trans (le_max_left _ _) hβ)
  have hβT' : βT ≤ β :=
    le_trans (le_max_right βS βT) (le_trans (le_max_left _ _) hβ)
  let W := A ∪ B
  let fW : (W → Bool) → ℝ := fun s =>
    f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩)
  let gW : (W → Bool) → ℝ := fun s =>
    g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩)
  have hW : W ⊆ A ∪ B := by simp [W]
  let μheight (H : ℕ) :=
    (matchingSectorFiniteHeightReferenceWindowPMF β M hM H reference W).toMeasure
  let ν := matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
    β hβL n Θ₁ Θ₂ M reference W
  let K := C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
    Real.exp (-cS * β * r)
  letI : Fintype (W → Bool) := inferInstance
  letI : MeasurableSpace (W → Bool) := MeasurableSpace.pi
  letI : MeasurableSingletonClass (W → Bool) := inferInstance
  letI : DiscreteMeasurableSpace (W → Bool) := inferInstance
  have hμheight (H : ℕ) : IsProbabilityMeasure (μheight H) := by
    dsimp [μheight, matchingSectorFiniteHeightReferenceWindowPMF]
    infer_instance
  have hν : IsProbabilityMeasure ν := by
    dsimp [ν]
    infer_instance
  letI : ∀ H, IsProbabilityMeasure (μheight H) := hμheight
  letI : IsProbabilityMeasure ν := hν
  have hcutoffCovariance (H : ℕ) :
      |jointLimitCovariance (μheight H) fW gW| ≤ K := by
    let S := matchingSectorFiniteHeightReferenceCutoff M hM H reference
    let UA₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference A r
    let UB₀ := matchingSectorFixedInterfaceLocalContours n Θ₁ Θ₂ M reference B r
    let UA := S.filter fun γ => γ ∈ UA₀
    let UB := S.filter fun γ => γ ∈ UB₀
    let T : Finset (MatchingSectorContour n Θ₁ Θ₂ M) := UA ∪ UB
    let G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
      (contourSectorHeight n Θ₁ Θ₂ M)
    let z : MatchingSectorContour n Θ₁ Θ₂ M → NNReal :=
      fun γ => contourBoltzmannActivity β γ
    let πT := ContourGas.finiteLaw (G := G) z T
    let obsW : Finset (MatchingSectorContour n Θ₁ Θ₂ M) → W → Bool :=
      contourWindowSpins reference W
    let μlocal := (finiteGasObservablePMF πT obsW).toMeasure
    have hμlocalProb : IsProbabilityMeasure μlocal := by
      dsimp [μlocal]
      infer_instance
    letI : IsProbabilityMeasure μlocal := hμlocalProb
    have hμlocal : μlocal = (finiteGasObservablePMF
        (ContourGas.finiteLaw (G := G) z T) obsW).toMeasure := by
      rfl
    have hAU : UA ⊆ UA₀ := by
      intro γ hγ
      exact (Finset.mem_filter.mp hγ).2
    have hBU : UB ⊆ UB₀ := by
      intro γ hγ
      exact (Finset.mem_filter.mp hγ).2
    have hlocalCov : jointLimitCovariance μlocal fW gW = 0 := by
      rw [hμlocal]
      simpa [W, obsW, fW, gW, UA₀, UB₀] using
        matchingSectorFixedReferenceLocalUnion_covariance_eq_zero
          n Θ₁ Θ₂ M β reference A B r hsep UA UB hAU hBU f g
    have hScompat : ∀ γ ∈ S,
        matchingSectorContourCompatibleWithReference reference γ := by
      intro γ hγ
      exact matchingSectorFiniteHeightReferenceCutoff_mem_compatible
        M hM H reference hγ
    have hswitchH := hswitch β hβS' n Θ₁ Θ₂ M reference A B W hW r S hScompat
    let πS := ContourGas.finiteLaw
      (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
        (contourSectorHeight n Θ₁ Θ₂ M)) z S
    have htv' : jointLimitTV (μheight H) μlocal ≤
        2 * (CS * (W.card : ℝ) * Real.exp (-cS * β * r)) := by
      have hEvent (E : Set (W → Bool)) :
          |(μheight H).real E - μlocal.real E| ≤
            contourWindowTV πS πT reference W := by
        have hleft : ContourGas.expectation πS
            (ContourGas.eventObservable
              (finiteGasObservableEvent (contourWindowSpins reference W) E)) =
            (μheight H).real E := by
          have hπS : πS = ContourGas.finiteLaw
              (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M)) z S := rfl
          rw [hπS]
          change ContourGas.expectation
              (ContourGas.finiteLaw
                (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                  (contourSectorHeight n Θ₁ Θ₂ M)) z S)
              (ContourGas.eventObservable
                (finiteGasObservableEvent (contourWindowSpins reference W) E)) =
            (finiteGasObservablePMF
              (ContourGas.finiteLaw
                (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                  (contourSectorHeight n Θ₁ Θ₂ M)) z S)
              (contourWindowSpins reference W)).toMeasure.real E
          exact finiteGasObservable_finiteLaw_eventExpectation_eq_measure
            (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
              (contourSectorHeight n Θ₁ Θ₂ M)) z S
            (contourWindowSpins reference W) E
        have hright : ContourGas.expectation πT
            (ContourGas.eventObservable
              (finiteGasObservableEvent (contourWindowSpins reference W) E)) =
            μlocal.real E := by
          simpa [μlocal, πT, T, z] using
            finiteGasObservable_finiteLaw_eventExpectation_eq_measure
              (G := cylinderContourGas (contourSectorLattice n Θ₁ Θ₂ M)
                (contourSectorHeight n Θ₁ Θ₂ M)) z T
              (contourWindowSpins reference W) E
        rw [← hleft, ← hright]
        change |ContourGas.expectation πS
            (ContourGas.eventObservable (contourSpinEvent reference W E)) -
          ContourGas.expectation πT
            (ContourGas.eventObservable (contourSpinEvent reference W E))| ≤
          contourWindowTV πS πT reference W
        exact matchingSectorContourWindowTV_event_le πS πT reference W E
      have htvCore := jointLimitTV_le_two_eventSup (μheight H) μlocal
        (contourWindowTV πS πT reference W) hEvent
      have hswitchBound : contourWindowTV πS πT reference W ≤
          CS * (W.card : ℝ) * Real.exp (-cS * β * r) := by
        simpa [S, UA₀, UB₀, UA, UB, T, πS, πT, G, z] using hswitchH
      calc
        jointLimitTV (μheight H) μlocal ≤
            2 * contourWindowTV πS πT reference W := htvCore
        _ ≤ 2 * (CS * (W.card : ℝ) * Real.exp (-cS * β * r)) := by
          exact mul_le_mul_of_nonneg_left hswitchBound (by norm_num)
    have hlocalZero : jointLimitCovariance μlocal fW gW = 0 := hlocalCov
    have hdiff := jointLimit_covariance_sub_le_tv
      (μheight H) μlocal fW gW Bf Bg hBf hBg
      (by intro s; exact hf (fun a => s ⟨a.val,
        Finset.mem_union_left B a.property⟩))
      (by intro s; exact hg (fun b => s ⟨b.val,
        Finset.mem_union_right A b.property⟩))
    have hcardNat : W.card ≤ A.card + B.card := by
      simpa [W] using (Finset.card_union_le A B)
    have hcard : (W.card : ℝ) ≤ (A.card : ℝ) + (B.card : ℝ) := by
      exact_mod_cast hcardNat
    have hcoeff : 0 ≤ 3 * Bf * Bg := by positivity
    have hexp : 0 ≤ Real.exp (-cS * β * r) := (Real.exp_pos _).le
    calc
      |jointLimitCovariance (μheight H) fW gW| =
          |jointLimitCovariance (μheight H) fW gW -
            jointLimitCovariance μlocal fW gW| := by rw [hlocalZero]; simp
      _ ≤ 3 * Bf * Bg * jointLimitTV (μheight H) μlocal := hdiff
      _ ≤ 3 * Bf * Bg *
          (2 * (CS * (W.card : ℝ) * Real.exp (-cS * β * r))) :=
        mul_le_mul_of_nonneg_left htv' hcoeff
      _ = (6 * CS * Bf * Bg * Real.exp (-cS * β * r)) * (W.card : ℝ) := by ring
      _ ≤ (6 * CS * Bf * Bg * Real.exp (-cS * β * r)) *
          ((A.card : ℝ) + B.card) := mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = K := by simp [K, C]; ring
  have hTV := htransport β hβT' n Θ₁ Θ₂ M hM reference W
  have hbound : ∀ᶠ H : ℕ in atTop,
      |jointLimitCovariance (μheight H) fW gW| ≤ K :=
    Filter.Eventually.of_forall hcutoffCovariance
  have hlimit := jointLimit_covariance_bound_of_tendsto_tv
    μheight ν hTV fW gW Bf Bg K hBf hBg
    (by intro s; exact hf (fun a => s ⟨a.val, Finset.mem_union_left B a.property⟩))
    (by intro s; exact hg (fun b => s ⟨b.val, Finset.mem_union_right A b.property⟩))
    hbound
  simpa [ν, W, fW, gW, C, K] using hlimit

/- Statement — `matchingSectorFixedReferenceLocalLimit_mixing_bound`
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]; node `prop:ising-contour-kernel#mixing`).

Verbatim Lean statement:

```lean
theorem matchingSectorFixedReferenceLocalLimit_mixing_bound :
    ∃ β₀ : ℝ,
      ∃ hβ₀L : matchingSectorFixedReferenceLocalLimitThreshold ≤ β₀,
        ∃ C c : ℝ, 0 < β₀ ∧ 0 < C ∧ 0 < c ∧
      ∀ (β : ℝ) (hβ : β₀ ≤ β),
        ∀ (n Θ₁ Θ₂ : ℕ+)
          (M : HoneycombTorusMatching (diagonalLattice n Θ₁ Θ₂))
          (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
          (reference : CubeClass (contourSectorLattice n Θ₁ Θ₂ M) → Bool)
          (A B : Finset (CubeClass (contourSectorLattice n Θ₁ Θ₂ M))) (r : ℕ)
          (hsep : ∀ a ∈ A, ∀ b ∈ B,
            ¬ matchingCylinderDistanceWithin a b (2 * r + 2))
          (f : (A → Bool) → ℝ) (g : (B → Bool) → ℝ)
          (Bf Bg : ℝ) (hBf : 0 ≤ Bf) (hBg : 0 ≤ Bg)
          (hf : ∀ x, |f x| ≤ Bf) (hg : ∀ x, |g x| ≤ Bg),
          |jointLimitCovariance
            (matchingSectorFixedReferenceLocalLimitSpinWindowMeasure
              β (le_trans hβ₀L hβ) n Θ₁ Θ₂ M reference (A ∪ B))
            (fun s : (A ∪ B) → Bool =>
              f (fun a : A => s ⟨a.val, Finset.mem_union_left B a.property⟩))
            (fun s : (A ∪ B) → Bool =>
              g (fun b : B => s ⟨b.val, Finset.mem_union_right A b.property⟩))|
            ≤ C * Bf * Bg * ((A.card + B.card : ℕ) : ℝ) *
              Real.exp (-c * β * r)
```

Source-clause map:

The witnesses `β₀,C,c` are uniform before all sector, reference, window, and observable data.
The binders `M,hM,reference,A,B,r,hsep,f,g,Bf,Bg,hBf,hBg,hf,hg` record the compatible reference,
separated windows, and bounded observables. The conclusion is the covariance inequality with the
`|A|+|B|` factor and exponential decay; the proof passes the all-height cutoff bound to the
selected limit by full-window TV convergence.
-/

end TiltedIsing.Impl.Ising
end
