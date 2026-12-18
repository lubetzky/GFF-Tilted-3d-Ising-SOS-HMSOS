-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityDiagonalTranslation
public import TiltedIsing.Impl.Sos.MixedEnvelopesNode

/-! # Reference independence without a common-lift premise

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. First align the two full physical face windows with
the single shift supplied by intrinsic lifting. Then reindex the actual
atom families, preserving the selected patterns, weights and high-excess
mass. No diameter or nonwinding restriction is used.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance refIndTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance refIndAtomEq {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
    {hφ : IsMonotoneSurface φ.1} : DecidableEq (SosEnlargedBaseAtom φ hφ) := Classical.decEq _
variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1} {β : ℝ}

/-- Full, thin and fat coefficient series are insensitive to the common
diagonal ambiguity of the physical surface lift. -/
theorem sosSmallLocality_enlargedParts_diagonalShift
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (K : ℤ)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    let ψ := sosLocalitySurfaceShift (K,K,K) φ
    let hψ := sosLocalitySurfaceShift_monotone (K,K,K) φ hφ
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S P := by
  let e := sosLocalityAtomShiftEquiv (φ := φ) (hφ := hφ) (K,K,K)
  have hb := sosLocalityAtomShiftEquiv_footprint (φ := φ) (hφ := hφ) K
  have hQ := sosLocalityAtomShiftEquiv_pattern (φ := φ) (hφ := hφ) S K
  have hw (a : SosEnlargedBaseAtom φ hφ) :
      ENNReal.ofReal (Real.exp (-β * (e a).1.excess)) =
        ENNReal.ofReal (Real.exp (-β * a.1.excess)) := by
    rw [sosLocalityAtomShiftEquiv_excess]
  have hm (a : SosEnlargedBaseAtom φ hφ) : sosBaseAtomHighMass β (e a) = sosBaseAtomHighMass β a := by
    unfold sosBaseAtomHighMass
    rw [hb,sosLocalityAtomShiftEquiv_excess]
  refine ⟨?_,?_,?_⟩
  · rw [sosEnlargedCoefficients_eq_atomCoefficient,sosEnlargedCoefficients_eq_atomCoefficient]
    exact EnlargedGas.coefficient_eq_of_atomEquiv e _ _ _ _ hb hQ _ _ hw P
  · rw [sosEnlargedThinCoefficient_eq_atoms,sosEnlargedThinCoefficient_eq_atoms]
    exact EnlargedGas.massTestCoefficient_eq_of_atomEquiv e _ _ _ _ hb hQ _ _ hw _ _ hm _ P
  · rw [sosEnlargedFatCoefficient_eq_atoms,sosEnlargedFatCoefficient_eq_atoms]
    exact EnlargedGas.massTestCoefficient_eq_of_atomEquiv e _ _ _ _ hb hQ _ _ hw _ _ hm _ P

/-- `lem:sos-small-locality#large-pattern-independence`: the actual periodic
full, thin and fat enlarged SOS coefficients do not depend on the compatible
containing tiling. Patterns may wrap and have arbitrary diameter. -/
theorem sosSmallLocality_largePatternIndependence
    (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hPφ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1)
    (hPψ : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1)
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S P := by
  obtain ⟨K,hfull,hthin,hfat⟩ :=
    sosSmallLocality_enlargedParts_eq_alignedReference S φ ψ hφ hψ P hPφ hPψ hconn
  obtain ⟨hfull',hthin',hfat'⟩ :=
    sosSmallLocality_enlargedParts_diagonalShift (φ := ψ) (hφ := hψ) S K P
  exact ⟨hfull.trans hfull'.symm,hthin.trans hthin'.symm,hfat.trans hfat'.symm⟩

/-- The full reference-independence input of the mixed-envelope proposition,
now discharged for the actual three coefficient series. -/
theorem sosSmallLocality_enlargedCoefficientLocality : SosEnlargedCoefficientLocality := by
  intro β n Θ₁ Θ₂ S φ ψ hφ hψ P hPφ hPψ hconn
  exact sosSmallLocality_largePatternIndependence S φ ψ hφ hψ P hPφ hPψ hconn

/-- The periodic SOS mixed-envelope proposition, with reference independence
and all numerical and geometric clauses discharged. -/
theorem sosMixedEnvelopes_node : SosMixedEnvelopesStatement :=
  sosMixedEnvelopes_of_locality sosSmallLocality_enlargedCoefficientLocality

end
end TiltedIsing.Impl.Sos
end

/-!
## `sosMixedEnvelopes_node` 

Lean statement, verbatim (namespace `TiltedIsing.Impl.Sos`):

```lean
theorem sosMixedEnvelopes_node: SosMixedEnvelopesStatement
```

The expanded statement is `SosMixedEnvelopesStatement` in
`MixedEnvelopesNode.lean`; its complete verbatim statement is in that module.

* Monotone references (Proposition 3.22 [`prop:sos-mixed-envelopes`]): the universally quantified `φ ψ`,
 `hφ hψ` in `SosEnlargedCoefficientLocality` are actual monotone torus
 references with the same `n Θ₁ Θ₂`. The source history carrier retains
 the physical period offsets, including on winding patterns.
* A common connected pattern (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): `P`, its two containment
 premises and `hconn` in `sosSmallLocality_largePatternIndependence`.
 These premises also apply when the two references contain the same
 oriented physical face pattern: projecting that common pattern gives
 containment in both references. No identification of distinct physical
 periods or directional incidences is made.
* Equality of all three enlarged sums: the first conjunct of
 `SosMixedEnvelopesStatement` is `SosEnlargedCoefficientLocality`,
 discharged by `sosSmallLocality_enlargedCoefficientLocality`. It uses
 `sosSmallLocality_largePatternIndependence`, which first aligns the
 reference windows, then uses the common-physical-window atom-family
 equivalence. Exact selected patterns, Boltzmann weights and high-excess
 masses are preserved; the three series reindex separately. The common
 lift is obtained in the proof, not imposed as an additional premise.
* Numerical part of `#locality-and-bound` (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]): the full and fat
 inequalities in the per-pattern conjunction follow from
 `sosEnlargedCoefficient_uniformBudget`, as supplied in
 `sosMixedEnvelopes_of_locality`. They have the common rate
 `C * Real.exp (-β / 64)` and absolute `C`, chosen before all data.
 This is the positive collection budget, applied to the actual summed
 coefficients, rather than a bound assumed on individual histories.
* Exact expansion, nonnegativity, thin/fat split, numerical envelopes,
 rooted counts, strict fat minimum and fatness (Proposition 3.22 [`prop:sos-mixed-envelopes`]): the other
 clauses are assembled by `sosMixedEnvelopes_of_locality`; their source
 correspondence and exact formulas are in its existing 
* Uniform constants and temperature scope: the existential constants and
 function `η` precede the eventual-β quantifier and all reference,
 pattern, root and size data. The scale object records the source's
 torus systole regime. The planar comparison is not needed here.

There is no locality hypothesis on `sosMixedEnvelopes_node`. The earlier
`sosMixedEnvelopes_of_locality` is still a conditional helper; the displayed
node discharges that helper's sole input with the proved three-part
reference independence. -/
