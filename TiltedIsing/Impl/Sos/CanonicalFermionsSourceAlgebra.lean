-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsCompletion
public import TiltedIsing.Impl.RG.ExactSectorCanonicalAlgebra
public import TiltedIsing.Impl.Dimers.HmsosFermions

/-! # Exact finite source algebra for canonical SOS coefficients
§4.2 [`sec:sos-canonical`]. This adapter uses the finite
pattern algebra and the source property stated in HMSOS fermions. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann
open scoped Classical
noncomputable section
local instance t108CanonicalFermionsSourceAlgebraInstance1 (n Θ₁ Θ₂ : ℕ+) : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance t108CanonicalFermionsSourceAlgebraInstance2 (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The actual canonical SOS coefficient in the finite paired-fermion coordinates.
The interaction sums connected patterns; extending it by zero to the remaining
partial matchings is exactly the source sum, §4.2 [`sec:sos-canonical`]. -/
def sosCanonicalCoordinateCoefficient (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : BipartitePattern (exactSectorBipartiteGraph n Θ₁ Θ₂)) : ℂ :=
  if ExactSectorConnectedPattern P then
    ((sosCanonicalCoefficients K hK B (exactSectorPatternTiles n Θ₁ Θ₂ P.val)).1.toReal : ℂ)
  else 0

/-- Exact Berezin, Taylor, vertex-gauge, count-polynomial and source-norm
properties of the actual SOS coefficients. The only extra premise is precisely
the mixed-envelope statement; kernels may be singular in every unnormalized clause. -/
theorem sosCanonicalFermions_finiteSourceAlgebra_of_mixedEnvelopes
    (_hMixed : SosMixedEnvelopesStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (H A : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) → ℂ) :
    HmsosPatternAlgebraSourceProperty (exactSectorBipartiteGraph n Θ₁ Θ₂)
      (sosCanonicalCoordinateCoefficient K hK B) H A := by
  obtain ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount⟩ :=
    patternAlgebra (exactSectorBipartiteGraph n Θ₁ Θ₂) (sosCanonicalCoordinateCoefficient K hK B) H A
  refine ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount, ?_⟩
  intro P F ρ hρ hA hzero
  exact hmsosPatternSourceCoefficient_norm_le (sosCanonicalCoordinateCoefficient K hK B) P H A F ρ hA hzero

end
end TiltedIsing.Impl.Sos
end

/-!
## Finite source-algebra helper

```lean
theorem sosCanonicalFermions_finiteSourceAlgebra_of_mixedEnvelopes
    (_hMixed : SosMixedEnvelopesStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (H A : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) ×
      Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) → ℂ) :
    HmsosPatternAlgebraSourceProperty (exactSectorBipartiteGraph n Θ₁ Θ₂)
      (sosCanonicalCoordinateCoefficient K hK B) H A
```

* The single additional hypothesis is exactly `SosMixedEnvelopesStatement`.
* K,hK and the periods, temperature and actual coefficient scales type the source coefficients.
* H,A are arbitrary finite kernels and edge sources; every unnormalized clause includes singular kernels.
* The coefficient is the actual full canonical SOS coefficient, evaluated on the physical tile image of the coordinate pattern. The only zero branch removes disconnected patterns from the interaction.
* `HmsosPatternAlgebraSourceProperty` is the seven-clause source property: exact Berezin expansion, normalized common-phase identity under its determinant certificate, exact Taylor factor, monomial gauge, integral gauge, count-polynomial gauge, and the absolute source-factor bound.
* This proves the finite algebra part of §4.2 [`sec:sos-canonical`]. It does not claim the physical fixed-sector ratio, the bulk window history identity, or the complete `prop:fermion-input` packaging.
-/
