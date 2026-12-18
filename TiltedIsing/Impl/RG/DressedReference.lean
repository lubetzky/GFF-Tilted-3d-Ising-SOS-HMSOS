-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedReferenceLabels
public import TiltedIsing.Impl.RG.DressedReferenceParity
import Mathlib.Tactic

/-! # Labelled scalar increments of the absorbed C.3 reference run

The ordinary weight, UV restriction, coordinate limit, and successive kinetic
subtractions are those. The positive source coefficients carry their
full exterior degree until the scalar is read. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`].
-/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Reference Reference.TwoBlock Reference.GMT20Parameters

/-- A family of independently labelled bare insertions on the native UV carrier.
The regulator index is kept through the UV band integration. -/
abbrev Packet9ReferenceInsertions (L : ℝ) (q : ℕ) :=
  (N : ℤ) → Fin q → Alg (irDim (gmt20NativeUVRadius N) L)

/-- The signed connected coefficient for one label subset in the integrated
weight, before discarding its scalar part. The inverse uses the ordinary weight. -/
noncomputable def packet9ReferenceMixedLog {q m : ℕ}
    (W : Finset (Fin q) → Alg m) (S : Finset (Fin q)) : Alg m :=
  packet9ReferenceLabelLog (fun T => packet9ReferenceOrdinaryInverse (W ∅) * W T) S

/-- Retain the field-dependent coefficient for each label subset. The empty
source coefficient of the action is handled by the ordinary native run. -/
noncomputable def packet9ReferenceNormalizedMarks {q m : ℕ}
    (W : Finset (Fin q) → Alg m) (S : Finset (Fin q)) : Alg m :=
  let V := packet9ReferenceMixedLog W S
  V - algebraMap ℂ (Alg m) (scalarPart V)

/-- The ordinary weight times the chosen labelled insertions, integrated against
the native UV band and restricted to the canonical retained carrier. -/
noncomputable def packet9ReferenceUVWeight (G : AdaptedInfraredCutoffData) (g L : ℝ)
    {q : ℕ} (D : Packet9ReferenceInsertions L q) (N : ℤ)
    (S : Finset (Fin q)) : Alg (irDim (packet7InitialRadius G) L) :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let b := gmt20NativeUVRadius N
  let U := expTrunc (substitute (gmt20NativeUVVertex P packet7C3UVProfile packet7Gaussian g L N))
  let insertions := (S.sort (· ≤ ·)).map fun i => substitute (D N i)
  gmt20NativeRestrictModes b c L
    (partialWick (gmt20NativeUVCovariance P packet7C3UVProfile c L N) (U * insertions.prod))

/-- Integrate all label subsets using the same covariance and ordinary action. -/
noncomputable def packet9ReferenceIntegrateMarks {q m : ℕ} (cov : Fin m → ℂ) (V : Alg m)
    (A : Finset (Fin q) → Alg m) (S : Finset (Fin q)) : Alg m :=
  partialWick cov (expTrunc (substitute V) *
    packet9ReferenceLabelExp (fun T => substitute (A T)) S)

/-- Integrate one absorbed C.3 shell, with the ordinary scalar kinetic jet in
its covariance and one field conversion for every incoming coefficient. -/
noncomputable def packet9ReferenceAbsorbedWeight (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (j : ℕ) {q : ℕ} (A : Finset (Fin q) → Alg (irDim (packet7InitialRadius G) L)) :
    Finset (Fin q) → Alg (irDim (packet7InitialRadius G) L) :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let z := packet7C3KineticRatio G g j
  packet9ReferenceIntegrateMarks (P.shellCovariance c L j z)
    (gmt20NativeShellInput P c L z (packet7C3Ordinary G g j L))
    (fun S => rescaleEven (1 + z)⁻¹ (A S))

/-- The ordinary UV weight is the native restart weight. -/
theorem packet9ReferenceUVWeight_empty (G : AdaptedInfraredCutoffData) (g L : ℝ)
    {q : ℕ} (D : Packet9ReferenceInsertions L q) (N : ℤ) :
    packet9ReferenceUVWeight G g L D N ∅ =
      gmt20NativeUVWeight (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g L N := by
  simp [packet9ReferenceUVWeight, gmt20NativeUVWeight]

/-- The absorbed integration at empty source set is exactly the weight of
the ordinary native successor. -/
theorem packet9ReferenceAbsorbedWeight_ordinary (G : AdaptedInfraredCutoffData) (g L : ℝ)
    (j : ℕ) {q : ℕ} (A : Finset (Fin q) → Alg (irDim (packet7InitialRadius G) L)) :
    logNormalized (packet9ReferenceAbsorbedWeight G g L j A ∅) =
      packet7C3Ordinary G g (j + 1) L := by
  simp only [packet9ReferenceAbsorbedWeight, packet9ReferenceIntegrateMarks,
    packet9ReferenceLabelExp_empty, mul_one, packet7C3Ordinary, gmt20NativePotential]
  rfl

/-- Labelled field coefficients after fixed-period UV removal and `j`
absorbed shells. This uses the coordinatewise UV prescription. -/
noncomputable def packet9ReferenceAbsorbedMarks (G : AdaptedInfraredCutoffData) (g L : ℝ)
    {q : ℕ} (D : Packet9ReferenceInsertions L q) :
    ℕ → Finset (Fin q) → Alg (irDim (packet7InitialRadius G) L)
  | 0 => fun S => packet7C3UVMarkLimit
    (fun N => packet9ReferenceNormalizedMarks (packet9ReferenceUVWeight G g L D N) S)
  | j + 1 => packet9ReferenceNormalizedMarks
    (packet9ReferenceAbsorbedWeight G g L j (packet9ReferenceAbsorbedMarks G g L D j))

/-- The UV contribution with all source labels present, at the finite upper cutoff. -/
noncomputable def packet9ReferenceUVScalar (G : AdaptedInfraredCutoffData) (g L : ℝ)
    {q : ℕ} (D : Packet9ReferenceInsertions L q) (N : ℤ) : ℂ :=
  scalarPart (packet9ReferenceMixedLog (packet9ReferenceUVWeight G g L D N) Finset.univ)

/-- The full mixed scalar increment of the native dressed shell at depth `j`.
Each source variable is read to degree one, even for coincident directions. -/
noncomputable def packet9ReferenceAbsorbedScalar (G : AdaptedInfraredCutoffData) (g L : ℝ)
    {q : ℕ} (D : Packet9ReferenceInsertions L q) (j : ℕ) : ℂ :=
  scalarPart (packet9ReferenceMixedLog
    (packet9ReferenceAbsorbedWeight G g L j (packet9ReferenceAbsorbedMarks G g L D j)) Finset.univ)

/-- Integrate all retained modes of the absorbed stop in their current field units.
Every exterior degree and every subset of source labels participates. -/
noncomputable def packet9ReferenceTerminalWeight (G : AdaptedInfraredCutoffData) (g L : ℝ)
    {q : ℕ} (D : Packet9ReferenceInsertions L q) (j : ℕ) :
    Finset (Fin q) → Alg (irDim (packet7InitialRadius G) L) :=
  packet9ReferenceIntegrateMarks (packet7C3RetainedCovariance G L j)
    (packet7C3Ordinary G g j L) (packet9ReferenceAbsorbedMarks G g L D j)

/-- The mixed terminal scalar on the same absorbed run. -/
noncomputable def packet9ReferenceTerminalScalar (G : AdaptedInfraredCutoffData) (g L : ℝ)
    {q : ℕ} (D : Packet9ReferenceInsertions L q) (j : ℕ) : ℂ :=
  scalarPart (packet9ReferenceMixedLog (packet9ReferenceTerminalWeight G g L D j) Finset.univ)

/-- The bare point insertions of the two-source run. -/
noncomputable def packet9ReferencePointPair (G : AdaptedInfraredCutoffData) (L : ℝ)
    (w : ℤˣ) (x : ℝ × ℝ) : Packet9ReferenceInsertions L 2 := fun N i =>
  let y := if i = 0 then x else 0
  packet7C3PointField G L N true w y * packet7C3PointField G L N false w y

end TiltedIsing.Impl.RG
