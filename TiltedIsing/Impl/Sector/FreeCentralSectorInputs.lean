-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorStatements
public import TiltedIsing.Impl.Lozenge.GeometryTorusCutCoordinates

/-! # Proof obligations for the free central atom and absolute normalization -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical Matrix

noncomputable section

local instance freeSectorInputMatchingFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-- Sum of the lifted edge displacements relative to the all-`a` matching,
in the project lattice coordinates (the proof of Lemma 5.41 [`lem:free-central-sector`]). Reflecting the
second coordinate gives the source's `(N₂,N₃)` convention. -/
def freeSectorDisplacement (counts : Fin 3 → ℕ) : HexCoord :=
  (counts 1, -(counts 0 : ℤ))

/-- Read the total displacement in period coordinates. The same reflection of
both the displacement and the period columns preserves these coordinates. -/
def freeSectorHomology (T : RGTorusShape) (counts : Fin 3 → ℕ) : ℝ × ℝ :=
  torusCutCoordinates T.basis (realHex (freeSectorDisplacement counts))

/-- The center in the proof of Lemma 5.41 [`lem:free-central-sector`], with the reflection of the second cell
coordinate applied before reading the period coordinates. -/
def freeSectorCenter (T : RGTorusShape) (ρ : OpenDensitySimplex) : ℝ × ℝ :=
  torusCutCoordinates T.basis
    (freeSectorVolume T * ρ.1 1, -(freeSectorVolume T * ρ.1 2))

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. A perfect matching's total displacement
has integer period coordinates. On perfect matchings, equality of that
homology is equivalent to equality of the three counts. At matching density
the center agrees with the target homology. -/
def FreeSectorHomologyStatement : Prop :=
  (∀ (T : RGTorusShape) (M : RGTorusPerfectEdgeMatching T),
    ∃ p : HexCoord,
      freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) = realHex p) ∧
  (∀ (T : RGTorusShape) (M M' : RGTorusPerfectEdgeMatching T),
    freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) =
        freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M') ↔
      rgTorusPerfectMatchingOrientationCounts M = rgTorusPerfectMatchingOrientationCounts M') ∧
  (∀ (T : RGTorusShape) (counts : Fin 3 → ℕ) (ρ : OpenDensitySimplex),
    (∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) →
      freeSectorCenter T ρ = freeSectorHomology T counts)

/-- The positive quadratic node matrix in the project cell coordinates.
Its off-diagonal entry has the opposite sign to KSW (58) because the
second coordinate is reflected. -/
def freeSectorNodeHessian (ρ : OpenDensitySimplex) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := freeWeights ρ 1
  let c := freeWeights ρ 2
  let x := (b ^ 2 + c ^ 2 - 1) / 2
  !![b ^ 2, x; x, c ^ 2]

/-- KSW (44) in the project period coordinates. -/
def freeSectorGaussianScale (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let H := freeSectorNodeHessian ρ
  let B := T.basis
  let A := !![B.i₁₁, B.i₁₂; B.i₂₁, B.i₂₂]
  (freeSectorVolume T / Real.sqrt H.det) • (A * H * A.transpose)

/-- The exponent's precision in eq. (5.54) [`eq:free-centered-gaussian`], using KSW Definition 2.3. -/
def freeSectorPrecision (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Real.pi • (freeSectorGaussianScale T ρ)⁻¹

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The two bounds on the quadratic
form hold uniformly in shape and density. -/
def FreeSectorPrecisionStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ shapeBound : ℝ,
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (T : RGTorusShape), rgTorusShapeNorm T ≤ shapeBound →
        ∀ ρ : OpenDensitySimplex, ρ ∈ K → ∀ x : Fin 2 → ℝ,
          c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x) ∧
            x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x) ≤ C * (x ⬝ᵥ x)

/-- The free Laplace transform centered at the target homology, the proof of Lemma 5.41 [`lem:free-central-sector`]. -/
def freeSectorCenteredLaplace (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (t : ℝ × ℝ) : ℝ :=
  ∑ M : RGTorusPerfectEdgeMatching T,
    let x := freeSectorHomology T (rgTorusPerfectMatchingOrientationCounts M) -
      freeSectorCenter T ρ
    (freeSectorMatchingLaw ρ T hne M).toReal * Real.exp (t.1 * x.1 + t.2 * x.2)

/-- The centered discrete Gaussian Laplace transform, the proof of Lemma 5.41 [`lem:free-central-sector`]. -/
def freeSectorGaussianLaplace (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) : ℝ :=
  let Q := freeSectorPrecision T ρ
  let exponent : HexCoord → ℝ := fun p =>
    let x : Fin 2 → ℝ := ![(p.1 : ℝ), (p.2 : ℝ)]
    show ℝ from -(x ⬝ᵥ (Q *ᵥ x)) / 2
  let numerator := ∑' p : HexCoord, Real.exp (exponent p + t.1 * p.1 + t.2 * p.2)
  let denominator := ∑' p : HexCoord, Real.exp (exponent p)
  numerator / denominator

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. Uniform centered Laplace transform
error in a fixed neighborhood of zero, for the moving density-matched data. -/
def FreeSectorLaplaceStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ shapeBound : ℝ,
    ∃ r : ℝ, 0 < r ∧
      ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
        ∀ T : RGTorusShape, N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ shapeBound →
          ∀ (counts : Fin 3 → ℕ)
            (hk : ∃ M : RGTorusPerfectEdgeMatching T,
              rgTorusPerfectMatchingOrientationCounts M = counts)
            (ρ : OpenDensitySimplex), ρ ∈ K →
            (∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) →
            ∀ t : ℝ × ℝ, ‖t‖ ≤ r →
              |freeSectorCenteredLaplace T ρ (hk.elim fun M _ => ⟨M⟩) t -
                freeSectorGaussianLaplace T ρ t| ≤ ε

/-- The compact phase-and-shape finite-size factor in the free partition
asymptotic (KSW Thm 2(b), Eq. (11)). The center-relative version is a sum
over the integer period lattice, since the center is integral for the
attainable density-matched data used here. -/
def freeSectorPartitionFactor (T : RGTorusShape) (ρ : OpenDensitySimplex) : ℝ :=
  let cov := freeSectorGaussianScale T ρ
  let τ : ℂ := (-(cov 0 1 : ℂ) + Complex.I * (Real.sqrt cov.det : ℂ)) / (cov 1 1 : ℂ)
  let η := Complex.exp (Real.pi * Complex.I * τ / 12) *
    ∏' n : ℕ, (1 - Complex.exp (2 * Real.pi * Complex.I * (n + 1 : ℂ) * τ))
  (∑' p : HexCoord,
      let x : Fin 2 → ℝ := ![(p.1 : ℝ), (p.2 : ℝ)]
      Real.exp (-(x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x)) / 2)) /
    (‖η‖ ^ 2 * Real.sqrt (2 * τ.im))

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]; the proof of Proposition 5.42 [`prop:interacting-central-sector`]. The normalized
positive partition sum approaches the Gaussian finite-size factor
uniformly on the moving data, including singular twists in its derivation. -/
def FreeSectorPartitionAsymptoticStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ shapeBound : ℝ,
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ T : RGTorusShape, N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ shapeBound →
        ∀ (counts : Fin 3 → ℕ),
          (∃ M : RGTorusPerfectEdgeMatching T,
            rgTorusPerfectMatchingOrientationCounts M = counts) →
          ∀ ρ : OpenDensitySimplex, ρ ∈ K →
            (∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) →
            |Real.exp (-(freeSectorVolume T * freeSectorPressure ρ)) *
                freeSectorPartition ρ T - freeSectorPartitionFactor T ρ| ≤ ε

/-- Remaining input for the central-atom estimate, the proof of Lemma 5.41 [`lem:free-central-sector`]. -/
structure FreeCentralSectorProofInputs : Prop where
  laplace : FreeSectorLaplaceStatement

end

end TiltedIsing.Impl.RG

end
