-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.ImageLaw
public import TiltedIsing.Impl.Tetris.StepExcess

import TiltedIsing.Impl.Models.Basic

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris

/-- The source SOS condition for an inverse step: monotonicity in its sorting direction
(§3.2 [`sec:sos`]). The tilted finite-volume carrier supplies the ends. -/
def IsSosInputSurface (S : Cube → Bool) : Prop := AntitoneIn 2 S

/-- The finite tilted-torus carrier of SOS surfaces used in the two-step fiber
partition function (§3.2.2 [`sec:sos-exact-fiber`]). -/
abbrev SosTorusSurface (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {S : Cube → Bool // S ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧ IsSosInputSurface S}

/-- The finite tilted-torus carrier of HMSOS reference surfaces for the two-step
fiber partition function (§3.2.2 [`sec:sos-exact-fiber`]). -/
abbrev HmsosTorusSurface (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :=
  {H : Cube → Bool // H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧ IsHMSOSSurface H}

/-- The reference height of an `x₂` sorting fiber of the immediate reference. For the T₂ step,
the transverse sorting-plane coordinates are `(x₁,x₃)` and the source height is the charge of
the direction-1 fiber (§2.2 [`sec:enumeration`]; §3.2.2 [`sec:sos-exact-fiber`]). -/
noncomputable def t2SortingFiberHeight (H : Cube → Bool) (v : Square) : ℤ :=
  charge (fiber 1 H (v.1, 0, v.2))

/-- The direction-1 fibers of a candidate input, indexed by the T₂ sorting plane. -/
def t2SortingFibers (S : Cube → Bool) : Square → ℤ → Bool :=
  fun v k => fiber 1 S (v.1, 0, v.2) k

/-- The fiber truncation in the finite-volume inverse T₂ fiber is measured on the `x₂` sorting
fibers, relative to the immediate reference `H` (§2.2 [`sec:enumeration`]; §3.2.2 [`sec:sos-exact-fiber`]). -/
def T2FiberTruncation (H S : Cube → Bool) (J : ℕ) : Prop :=
  FiberTruncation (t2SortingFiberHeight H) J (t2SortingFibers S)

/-- SOS surfaces in the chosen finite-volume, fiber-truncated inverse fiber of an HMSOS
surface (§3.2.2 [`sec:sos-exact-fiber`]). The truncation is measured on the `x₂` sorting
fibers against the charge of the corresponding fiber of the immediate reference H. -/
def SosHmsosTruncatedFiber (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :=
  {S : SosTorusSurface n Θ₁ Θ₂ M //
    tetris 1 S.1 = H.1 ∧
      T2FiberTruncation H.1 S.1 J}

/-- The finite-volume inverse fiber is finite because it is a subtype of the finite tilted-torus
configuration carrier (§3.2.2 [`sec:sos-exact-fiber`]). -/
theorem sosHmsosTruncatedFiber_finite (n Θ₁ Θ₂ : ℕ+) (M J : ℕ)
    (H : HmsosTorusSurface n Θ₁ Θ₂ M) :
    Finite (SosHmsosTruncatedFiber n Θ₁ Θ₂ M J H) := by
  let configs : Set (Cube → Bool) := TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M
  have hconfigs : configs.Finite := TiltedIsing.tiltedConfigs_finite n Θ₁ Θ₂ M
  letI : Finite {σ : Cube → Bool // σ ∈ configs} := hconfigs.to_subtype
  apply Finite.of_injective
    (fun S : SosHmsosTruncatedFiber n Θ₁ Θ₂ M J H =>
      (⟨S.1.1, S.1.2.1⟩ : {σ : Cube → Bool // σ ∈ configs}))
  intro S T hST
  apply Subtype.ext
  apply Subtype.ext
  change S.1.1 = T.1.1
  exact congrArg (fun s : {σ : Cube → Bool // σ ∈ configs} => s.1) hST

/-- The SOS-to-HMSOS fiber partition function with the chosen admissibility restrictions and
finite-volume fiber truncation retained (§3.2.2 [`sec:sos-exact-fiber`]). The source
suppresses the truncation subscript; J records that convention explicitly. -/
noncomputable def sosHmsosFiberPartitionFunction (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (H : HmsosTorusSurface n Θ₁ Θ₂ M) (β : ℝ) : ℝ :=
  ∑' S : SosHmsosTruncatedFiber n Θ₁ Θ₂ M J H,
    Real.exp (-β * ((stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 : ℝ))

/-- `sosHmsosFiberPartitionFunction` is the source sum of `e^{-β E₂(S;H)}` over the
chosen admissible SOS preimages with `T₂ S = H` (§3.2.2 [`sec:sos-exact-fiber`]). -/
theorem sosHmsosFiberPartitionFunction_eq_sum (n Θ₁ Θ₂ : ℕ+)
    (M J : ℕ) (H : HmsosTorusSurface n Θ₁ Θ₂ M) (β : ℝ) :
    sosHmsosFiberPartitionFunction n Θ₁ Θ₂ M J H β =
      ∑' S : SosHmsosTruncatedFiber n Θ₁ Θ₂ M J H,
        Real.exp (-β * ((stepExcess n Θ₁ Θ₂ M S.1.1 S.1.2.1 1).1 : ℝ)) := rfl

/-!
## Proposition 3.17 [`prop:sos-history-fiber`] truncation statement

For the second inverse step `T₂ S = H`, `SosHmsosTruncatedFiber` uses `fiber 1` of `S` and
`fiber 1` of `H`. Its reference level is `charge (fiber 1 H ...)`; it does not use the `x₃`
columns `column S` or `columnHeight H`. The energy remains the periodic step excess
`stepExcess ... 1`.
-/

end TiltedIsing.Impl.Sos

end
