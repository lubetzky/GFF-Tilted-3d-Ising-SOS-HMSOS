-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun
public import TiltedIsing.Impl.Reference.C3QuarticSampledShell
public import TiltedIsing.Impl.Reference.PlaneLabelDictionary
public import TiltedIsing.Impl.Reference.GMT17PureLocalScaleUniform
import TiltedIsing.Impl.RG.ReferencePlanarGMT20Momentum
import TiltedIsing.Impl.RG.ReferenceLatticeDimerBridge
import Mathlib.Tactic

/-! # Geometry of the plane kinetic labels (B1, degree two)

Public copies of three facts proved privately elsewhere: the plane norm of the chart inverse in
terms of the adapted momentum norm (the proof of `packet7C3NativeLowMode_mem_samplingPlateau`),
the radius identity `(c/2) √Δ = d_*`, and the identification of the GMT20 dispersion of the
oriented chirality with the linear dispersion of the shell (`nativeDispersion_eq_sampled` of
`C3QuarticSampledShell`).  On the strict disc the shell cutoff `irCutoff 4 0` equals one at
the plane momentum `(c/2)⁻¹ chartInv p`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.Reference TiltedIsing.Impl.RG GMT20Parameters

/-- The plane norm of the chart inverse is the adapted momentum norm over `√Δ`
(copy of a private lemma of `NativeCoefficientPlateau`). -/
theorem planeNorm_chartInv_eq (G : AdaptedInfraredCutoffData) (q : ℝ × ℝ) :
    planeNorm ((packet7C3Parameters G).chartInv q) =
      momentumNorm (G.A q) / (packet7C3Parameters G).sqrtDisc := by
  let P := packet7C3Parameters G
  let D := referenceLatticeOriented G
  let A := referenceLatticeOrientedMatrix G
  have hD : momentumNorm (D.A q) = momentumNorm (G.A q) := by
    unfold D referenceLatticeOriented
    split_ifs
    · rfl
    · exact momentumNorm_referenceLatticeReflection _
  change planeNorm (P.chartInv q) = momentumNorm (G.A q) / P.sqrtDisc
  rw [referencePlanar_gmt20_chartInv_norm, ← hD, ← referenceLatticeAdaptedMatrix_apply D]
  congr 1
  change momentumNorm (-(A 1 0) * q.1 - A 1 1 * q.2, A 0 0 * q.1 + A 0 1 * q.2) =
    momentumNorm (referenceLatticeMatrixApply A q)
  simp only [momentumNorm, referenceLatticeMatrixApply]
  congr 1
  ring

/-- The radius identity `(c/2) √Δ = d_*` at scale zero. -/
theorem radius_mul_sqrtDisc_eq (G : AdaptedInfraredCutoffData) :
    packet7InitialRadius G / 2 * (packet7C3Parameters G).sqrtDisc = infraredScale G.shell 0 := by
  have h : (packet7InitialRadius G / 2 ^ 0) * (packet7C3Parameters G).sqrtDisc =
      2 * infraredScale G.shell 0 := by
    unfold packet7InitialRadius infraredScale
    rw [← packet7C3_discriminant_eq G]
    change (2 * G.shell.dStar.val / (packet7C3Parameters G).sqrtDisc / 2 ^ 0) *
        (packet7C3Parameters G).sqrtDisc = 2 * (G.shell.dStar.val / 2 ^ 0)
    field_simp [(packet7C3Parameters G).sqrtDisc_pos.ne']
  simp only [pow_zero, div_one] at h
  linarith

/-- The GMT20 dispersion of the oriented chirality is the linear dispersion of the shell. -/
theorem dispersion_orientedChirality_eq (G : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) :
    (packet7C3Parameters G).dispersion
      (packet7C3Chirality (referenceLatticeOrientedFlavor G w)) q =
      linearDispersion G.shell w q := by
  rw [linearDispersion_eq_referenceLatticeGMT20Dispersion_oriented]
  unfold referenceLatticeDimerChirality
  generalize referenceLatticeOrientedFlavor G w = a
  fin_cases a <;>
    simp [packet7C3Chirality, referenceLatticeFlavorChirality,
      GMT20Parameters.dispersion, GMT20Parameters.alphaBar, GMT20Parameters.betaBar,
      packet7C3Parameters, packet7Parameters, gmt20ProjectParameters,
      referenceLatticeGMT20Dispersion]

/-- On the strict disc, the shell cutoff of the kinetic multiplier is one at the plane momentum
of a lattice momentum. -/
theorem kineticCutoff_eq_one (G : AdaptedInfraredCutoffData) (p : ℝ × ℝ)
    (hp : momentumNorm (G.A p) < 2 * infraredScale G.shell 0) :
    (packet7C3Parameters G).irCutoff (2 * 2) 0
      ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv p) = 1 := by
  have hsd := (packet7C3Parameters G).sqrtDisc_pos
  have ht : 0 < packet7InitialRadius G / 2 := packet7C3PositionScale_pos G
  have hr := radius_mul_sqrtDisc_eq G
  have hd : 0 < infraredScale G.shell 0 := hr ▸ mul_pos ht hsd
  unfold irCutoff irProfile
  apply (packet7C3Parameters G).chi.eq_one
  rw [planeNorm_smul, planeNorm_chartInv_eq, abs_of_pos (inv_pos.mpr ht)]
  rw [pow_zero, one_mul, div_le_one (by norm_num)]
  have : (packet7InitialRadius G / 2)⁻¹ * (momentumNorm (G.A p) / (packet7C3Parameters G).sqrtDisc)
      = momentumNorm (G.A p) / infraredScale G.shell 0 := by
    rw [← hr]
    field_simp
  rw [this]
  have : momentumNorm (G.A p) / infraredScale G.shell 0 < 2 := by
    rw [div_lt_iff₀ hd]; linarith
  linarith

end TiltedIsing.Impl.Reference.Packet7R1
