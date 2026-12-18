-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardRowFamily
import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.TwoBlock
open scoped TiltedIsing.Impl.RG.FirstSourceGaussianBanach

noncomputable local instance stemFinite (D : AdaptedInfraredCutoffData) (L : ℝ) :
    FiniteDimensional ℂ (Field D L) := Module.Finite.of_basis (basis _)

noncomputable local instance stemRing (D : AdaptedInfraredCutoffData) (L : ℝ) :
    NormedRing (Field D L) :=
  TiltedIsing.Impl.RG.firstSourceFiniteAlgebraNormedRing (Field D L)

noncomputable local instance stemAlgebra (D : AdaptedInfraredCutoffData) (L : ℝ) :
    NormedAlgebra ℂ (Field D L) :=
  TiltedIsing.Impl.RG.firstSourceFiniteAlgebraNormedAlgebra (Field D L)

local instance stemTopologicalAddGroup (D : AdaptedInfraredCutoffData) (L : ℝ) :
    IsTopologicalAddGroup (Field D L) := SeminormedAddCommGroup.toIsTopologicalAddGroup

local instance stemContinuousSMul (D : AdaptedInfraredCutoffData) (L : ℝ) :
    ContinuousSMul ℂ (Field D L) :=
  (IsBoundedSMul.of_norm_smul_le
    (NormedAlgebra.norm_smul_le (𝕜 := ℂ) (𝕜' := Field D L))).continuousSMul

/-- The pure incoming row is homogeneous in its mixed mark. -/
theorem readIncoming_smul (D : AdaptedInfraredCutoffData) (g L : ℝ)
    (b : Bool) (j : ℕ) (c : ℂ) (z : Field D L) :
    read D g L b j 0 0 (c • z) = c • read D g L b j 0 0 z := by
  cases b <;>
    simp [read, packet7C3WardAbsorbedWeight, packet7C3IntegrateMarks,
      Packet7C3MarkedWeight.mixedLog, map_smul, smul_mul_assoc, mul_smul]

/-- Removing the scalar part preserves homogeneity of the incoming row. -/
theorem advanceIncoming_smul (D : AdaptedInfraredCutoffData) (g L : ℝ)
    (j : ℕ) (c : ℂ) (z : Field D L) :
    advance D g L j 0 0 (c • z) = c • advance D g L j 0 0 z := by
  rw [advance, readIncoming_smul, advance]
  simp only [map_smul]
  rw [smul_sub]
  congr 1
  rw [smul_eq_mul, map_mul, Algebra.smul_def]

/-- A propagated incoming readout is a complex-linear functional. -/
theorem stem_smul (D : AdaptedInfraredCutoffData) (g L : ℝ)
    (b : Bool) (n j : ℕ) (c : ℂ) (z : Field D L) :
    stem D g L b n j (c • z) = c * stem D g L b n j z := by
  induction n generalizing j z with
  | zero => simp [stem, readIncoming_smul, map_smul, smul_eq_mul]
  | succ n ih =>
      rw [stem, advanceIncoming_smul, ih, stem]

/-- Finite-dimensionality makes each propagated incoming scalar readout
continuous in its initial mixed mark. -/
theorem continuous_stem (D : AdaptedInfraredCutoffData) (g L : ℝ)
    (b : Bool) (n j : ℕ) :
    Continuous (fun z : Field D L => stem D g L b n j z) := by
  let f : Field D L →ₗ[ℂ] ℂ :=
    { toFun := fun z => stem D g L b n j z
      map_add' := stem_add D g L b n j
      map_smul' := stem_smul D g L b n j }
  exact f.continuous_of_finiteDimensional

end TiltedIsing.Impl.RG.Weak51.WardMerger

end
