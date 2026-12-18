-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardLabelledWeight

/-! # Tested scalar shells on the native complex C.3 history

The proof of Proposition 5.50 [`thm:sharp-source-flow`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]. The cutoff limit at a fixed
period is formed on each already-tested exterior coordinate. The regular
part of the step uses the same ordinary action and kinetic jet as the
native one-source recursion.
-/

@[expose] public section

open Filter

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters TwoBlock

/-- Both independent tested marks move with the same field
renormalization and kinetic subtraction as the ordinary restart at (g). -/
noncomputable def packet7C3WardAbsorbedWeight (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)) :
    Packet7C3MarkedWeight (irDim (packet7InitialRadius G) L) :=
  let P := packet7C3Parameters G
  let c := packet7InitialRadius G
  let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g j
  let z := P.scalarRatio (limitLocalValues c V)
  let R := rescaleEven (m := irDim c L) (1 + z)⁻¹
  packet7C3IntegrateMarks (P.shellCovariance c L j z)
    (gmt20NativeShellInput P c L z (V L)) (R A.1, R A.2.1, R A.2.2)

/-- The ordinary action at the next step is the native one, for the same
UV restart and complex coupling. -/
theorem packet7C3WardAbsorbedWeight_ordinary (G : AdaptedInfraredCutoffData)
    (g : ℂ) (L : ℝ) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)) :
    logNormalized (packet7C3WardAbsorbedWeight G g L j A).ordinary =
      gmt20NativePotential (packet7C3Parameters G) packet7C3UVProfile
        (packet7InitialRadius G) packet7Gaussian g (j + 1) L := rfl

/-- The real step specializes to the existing native absorbed history
with the same current marked action. -/
theorem packet7C3WardAbsorbedWeight_real (G : AdaptedInfraredCutoffData)
    (g L : ℝ) (j : ℕ)
    (A : Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)) :
    packet7C3WardAbsorbedWeight G (g : ℂ) L j A = packet7C3AbsorbedWeight G g L j A := rfl

/-- The tested UV marks and their successive absorbed updates at a fixed
period. The Fourier profiles are held fixed before the cutoff limit. -/
noncomputable def packet7C3WardAbsorbedMarks
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ) (a₁ a₂ : (ℤ × ℤ) → ℂ) :
    ℕ → Alg (irDim (packet7InitialRadius G) L) × Alg (irDim (packet7InitialRadius G) L) ×
      Alg (irDim (packet7InitialRadius G) L)
  | 0 =>
    let A N := (packet7C3WardUVWeight G g L N ω₁ ω₂ a₁ a₂).normalizedMarks
    (packet7C3UVMarkLimit (fun N => (A N).1),
      packet7C3UVMarkLimit (fun N => (A N).2.1),
      packet7C3UVMarkLimit (fun N => (A N).2.2))
  | j + 1 =>
    (packet7C3WardAbsorbedWeight G g L j (packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂ j)).normalizedMarks

/-- The signed scalar supplied by a single tested shell, with the scalar
read before the marked normalization removes it. -/
noncomputable def packet7C3WardTestedShellScalar
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (j : ℕ) : ℂ :=
  scalarPart (packet7C3WardAbsorbedWeight G g L j
    (packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂ j)).mixedLog

/-- At a fixed stop the terminal readout integrates the retained Gaussian
on the tested marks and ordinary action of that stop. -/
noncomputable def packet7C3WardTestedTerminalScalar
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (ω₁ ω₂ : ℤˣ)
    (a₁ a₂ : (ℤ × ℤ) → ℂ) (H : ℕ) : ℂ :=
  scalarPart (packet7C3IntegrateMarks (packet7C3RetainedCovariance G L H)
    (gmt20NativePotential (packet7C3Parameters G) packet7C3UVProfile
      (packet7InitialRadius G) packet7Gaussian g H L)
    (packet7C3WardAbsorbedMarks G g L ω₁ ω₂ a₁ a₂ H)).mixedLog

end TiltedIsing.Impl.Reference
