-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3AbsorbedDensity
public import TiltedIsing.Impl.Reference.C3AnnularL1

/-! # The C.3 marked UV restart on a relative-position annulus

The left insertion and mixed action are limits in the retained Fourier
coordinates in L¹. The right insertion is independent of the relative
position and uses just the fixed-period coefficient limit.
-/

@[expose] public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Convergence in L¹ of each retained coordinate at fixed period. -/
def Packet7C3AnnularCoordinatesConverge {m : ℕ} (μ : Measure (ℝ × ℝ))
    (A : ℤ → (ℝ × ℝ) → Alg m) : Prop :=
  ∀ S : Finset (Fin (4 * m)),
    let f := fun N x => (basis m).coord S (A N x)
    (∀ᶠ N in atTop, MemLp (f N) 1 μ) ∧
      ∃ F : Lp ℂ 1 μ, Tendsto (fun N => packet7L1Value μ (f N)) atTop (𝓝 F)

/-- Reassemble representatives of the L¹ limit, one for each retained
exterior coordinate. Each representative belongs to the restricted measure
and is used only in annular pairings. -/
noncomputable def packet7C3AnnularCoordinateLimit {m : ℕ} (μ : Measure (ℝ × ℝ))
    (A : ℤ → (ℝ × ℝ) → Alg m) (x : ℝ × ℝ) : Alg m :=
  ∑ S : Finset (Fin (4 * m)),
    (limUnder atTop (fun N => packet7L1Value μ (fun y => (basis m).coord S (A N y)))) x • basis m S

/-- The right UV insertion is at the fixed origin and is independent of the
relative position. -/
theorem packet7C3UVNormalized_right (G : AdaptedInfraredCutoffData) (g L : ℝ) (N : ℤ)
    (w : ℤˣ) (x : ℝ × ℝ) :
    (packet7C3UVMarkedWeight G g L N w x).normalizedMarks.2.1 =
      (packet7C3UVMarkedWeight G g L N w 0).normalizedMarks.2.1 := by
  simp only [Packet7C3MarkedWeight.normalizedMarks, packet7C3UVMarkedWeight]

/-- The initial normalized marked action on an annulus after fixed-period UV
removal. Both position-dependent entries are taken in L¹. -/
noncomputable def packet7C3AnnularUVMarks (μ : Measure (ℝ × ℝ))
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (w : ℤˣ) (x : ℝ × ℝ) :
    Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L) :=
  let marks := fun N y => (packet7C3UVMarkedWeight G g L N w y).normalizedMarks
  ⟨packet7C3AnnularCoordinateLimit μ (fun N y => (marks N y).1) x,
    packet7C3UVMarkLimit (fun N => (marks N 0).2.1),
    packet7C3AnnularCoordinateLimit μ (fun N y => (marks N y).2.2) x⟩

/-- The fixed-period convergence of the finite-cutoff UV source coefficients
used by the annular restart. The ordinary UV action uses its existing limit. -/
def Packet7C3AnnularUVMarksConverge (μ : Measure (ℝ × ℝ))
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (w : ℤˣ) : Prop :=
  let marks := fun N y => (packet7C3UVMarkedWeight G g L N w y).normalizedMarks
  Packet7C3AnnularCoordinatesConverge μ (fun N x => (marks N x).1) ∧
    Packet7C3AnnularCoordinatesConverge μ (fun N x => (marks N x).2.2) ∧
    ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius G) L)),
      ∃ z : ℂ, Tendsto (fun N => (basis _).coord S (marks N 0).2.1) atTop (𝓝 z)

/-- The signed marked C.3 history with an L¹ UV start on the chosen
relative-position annulus. -/
noncomputable def packet7C3AnnularAbsorbedMarks (μ : Measure (ℝ × ℝ))
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (w : ℤˣ) (x : ℝ × ℝ) :
    ℕ → Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)
  | 0 => packet7C3AnnularUVMarks μ G g L w x
  | j + 1 => (packet7C3AbsorbedWeight G g L j
    (packet7C3AnnularAbsorbedMarks μ G g L w x j)).normalizedMarks

/-- The signed scalar increment after the L¹ marked restart. -/
noncomputable def packet7C3AnnularAbsorbedScalar (μ : Measure (ℝ × ℝ))
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  scalarPart (packet7C3AbsorbedWeight G g L j
    (packet7C3AnnularAbsorbedMarks μ G g L w x j)).mixedLog

/-- The joint retained integral after the L¹ marked restart. -/
noncomputable def packet7C3AnnularTerminalScalar (μ : Measure (ℝ × ℝ))
    (G : AdaptedInfraredCutoffData) (g L : ℝ) (j : ℕ) (w : ℤˣ) (x : ℝ × ℝ) : ℂ :=
  scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance G L j)
    (packet7C3Ordinary G g j L) (packet7C3AnnularAbsorbedMarks μ G g L w x j)).mixedLog

end TiltedIsing.Impl.Reference
