-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardInputs
public import TiltedIsing.Impl.RG.HeightMomentumConvention
public import TiltedIsing.Impl.RG.ReferenceLatticeDimerBridge
import Mathlib.Tactic

/-! # The chart lemma for the Ward multiplier

The Ward multiplier of the plane run is stated with the symbols `D̄_ω = P.dispersion ω` of the
GMT20 parameters `P = packet7C3Parameters D` of the ORIENTED datum of `D`. The height covariance
is stated with `L = heightComplexForm (packet8HeightDispersionOfChart D)`, the complex
form of the lattice flavor `0` of `D` itself, at the height momentum `p`, i.e. at the native momentum
`k = (p 0, -(p 1)) = packet8ModeMomentum p`. We prove: the symbol of the plane chirality
`σ = packet9FlavorChirality D 0` of the lattice flavor `0` is `L`, and that of the opposite
chirality is `-conj L` (`L_- = -conj L_+`), at every `k`; hence the Ward multipliers
`conj D̄_ω/D̄_ω` are `conj L/L` (chirality `σ`) and `L/conj L` (chirality `!σ`), with no premise on
the orientation of `D`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped ComplexConjugate

/-- The symbol of the GMT20 parameters of the plane run, at the chirality `w`, is the symbol
`D̄_w` of the oriented matrix. -/
theorem packet8_dispersion_eq_oriented (D : AdaptedInfraredCutoffData) (w : Bool)
    (k : ℝ × ℝ) :
    (packet7C3Parameters D).dispersion (packet8ChiralitySign w) k =
      referenceLatticeGMT20Dispersion (referenceLatticeOrientedMatrix D) w k := by
  cases w <;>
    simp [GMT20Parameters.dispersion, GMT20Parameters.alphaBar, GMT20Parameters.betaBar,
      packet8ChiralitySign, referenceLatticeGMT20Dispersion, packet7C3Parameters,
      packet7Parameters, gmt20ProjectParameters] <;> ring

/-- The plane chirality `σ` of the lattice flavor `0` has the symbol `L_0 = linearDispersion D.shell 0`,
the opposite chirality has `-conj L_0`. -/
theorem packet8_dispersion_sigma (D : AdaptedInfraredCutoffData) (k : ℝ × ℝ) :
    (packet7C3Parameters D).dispersion (packet8ChiralitySign (packet9FlavorChirality D 0)) k =
        linearDispersion D.shell 0 k ∧
      (packet7C3Parameters D).dispersion (packet8ChiralitySign (!packet9FlavorChirality D 0)) k =
        -conj (linearDispersion D.shell 0 k) := by
  have h0 := linearDispersion_eq_referenceLatticeGMT20Dispersion_oriented D 0 k
  have hσ : referenceLatticeDimerChirality D 0 = packet9FlavorChirality D 0 := rfl
  rw [hσ] at h0
  have hf : ∀ q : ℝ × ℝ, referenceLatticeGMT20Dispersion (referenceLatticeOrientedMatrix D) false q =
      -conj (referenceLatticeGMT20Dispersion (referenceLatticeOrientedMatrix D) true q) :=
    fun q => referenceLatticeGMT20Dispersion_false _ q
  rw [packet8_dispersion_eq_oriented, packet8_dispersion_eq_oriented]
  refine ⟨h0.symm, ?_⟩
  cases hs : packet9FlavorChirality D 0 with
  | true =>
    rw [hs] at h0
    simp only [Bool.not_true]
    rw [hf, h0]
  | false =>
    rw [hs] at h0
    simp only [Bool.not_false]
    rw [h0, hf k, map_neg, Complex.conj_conj, neg_neg]

/-- The chart lemma in height momentum: at `k = (p 0, -(p 1))` the symbol of chirality `σ` is
`L(p) = heightComplexForm (packet8HeightDispersionOfChart D) p` and that of `!σ` is `-conj L(p)`. -/
theorem packet8_dispersion_height (D : AdaptedInfraredCutoffData) (p : HeightTestPlane) :
    (packet7C3Parameters D).dispersion (packet8ChiralitySign (packet9FlavorChirality D 0))
        (p 0, -(p 1)) = heightComplexForm (packet8HeightDispersionOfChart D) p ∧
      (packet7C3Parameters D).dispersion (packet8ChiralitySign (!packet9FlavorChirality D 0))
        (p 0, -(p 1)) = -conj (heightComplexForm (packet8HeightDispersionOfChart D) p) := by
  rw [heightComplexForm_dispersionOfChart]
  exact packet8_dispersion_sigma D _

end TiltedIsing.Impl.RG.Weak51
