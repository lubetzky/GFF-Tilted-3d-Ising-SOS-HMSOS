-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeIntegration
public import TiltedIsing.Impl.RG.TorusFirstTreesGaussianConvolution
public import TiltedIsing.Impl.Grassmann.Even
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldPullback
import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # The quartic coordinate on a complete finite Gaussian section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- An emitted quadratic form has zero coordinate in every degree other than two. -/
theorem coord_emittedBilinear_eq_zero_of_card_ne_two {m d : ℕ}
    (Q : Matrix (Fin m) (Fin m) ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (I : Finset (Fin (2 * d))) (hI : I.card ≠ 2) :
    (monomialBasis d).coord I (ExteriorAlgebra.map emit (bilinearForm m Q)) = 0 := by
  have hp (i j : Fin m) : (monomialBasis d).coord I (ExteriorAlgebra.map emit (pair i j)) = 0 := by
    have hpair : ExteriorAlgebra.ιMulti ℂ 2 ![blackVector i, whiteVector j] = pair i j := by
      simp only [ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply, mul_one]
      rfl
    rw [← hpair, ExteriorAlgebra.map_apply_ιMulti]
    exact TiltedIsing.Impl.Reference.coord_ιMulti_eq_zero_of_card_ne _ hI
  simp [bilinearForm, map_sum, hp]

/-- The successive and absorbed finite Gaussian moments give the same normalized quartic
coordinate. The successive moment first uses the bare fast covariance, then integrates the
quadratic compensation, then emits the surviving generators. Any even input is allowed. -/
theorem checkpointQuarticSection {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    (b w : Fin n → Fin m → ℂ) (emit : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (X : Algebra n) (hX : GrassmannEven X) (hA : (1 + J.transpose * C).det ≠ 0) :
    let L := firstStepGaussianLinearGeneratorMap b w
    let A := 1 + J.transpose * C
    let B := 1 + C * J.transpose
    let K := C * A⁻¹
    let R := firstStepGaussianLinearGeneratorMap (B⁻¹ : Matrix (Fin m) (Fin m) ℂ)
      (A.transpose⁻¹ : Matrix (Fin m) (Fin m) ℂ)
    let site := fast + Matrix.of (fun i j => ∑ u, ∑ v, b i u * K u v * w j v)
    let Z := finiteVolumeShellMoment site LinearMap.id ((emit.comp R).comp L) X
    let M := finiteVolumeShellMoment 0 LinearMap.id emit
      (finiteVolumeShellMoment C LinearMap.id LinearMap.id
        (finiteVolumeShellMoment fast LinearMap.id L X * bilinearExp m J))
    let logN (Y : Algebra d) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart d Y)⁻¹ • Y)
    grassmannScalarPart d Z ≠ 0 → ∀ (I : Finset (Fin (2 * d))), I.card = 4 →
      (monomialBasis d).coord I (logN M) = (monomialBasis d).coord I (logN Z) := by
  intro L A B K R site Z M logN hZ I hI
  let Q := J - J * K.transpose * J
  let Qe := ExteriorAlgebra.map emit (bilinearForm m Q)
  have nilQ : IsNilpotent (bilinearForm m Q) := ⟨_, bilinearForm_pow_eq_zero Q⟩
  have pull : M = A.det • (IsNilpotent.exp Qe * Z) := by
    have h := vacuumPlanarSpatial_compensatedFieldMoment_eq_pulledBack fast C 0 J b w emit X
      (by simpa only [add_zero] using hA)
    simp only [add_zero] at h
    change M = A.det • (ExteriorAlgebra.map emit (bilinearExp m Q) * Z) at h
    rw [Dimers.bipartiteBilinearExp_eq_nilpotent_exp, IsNilpotent.map_exp nilQ] at h
    exact h
  have hlog : logN M = Qe + logN Z := by
    rw [pull]
    exact vacuumPlanarSpatial_connectedInteraction_scaled_residual Qe Z A.det hA
      (nilQ.map _) (map_even emit (bilinearForm_even Q)) (shellMoment_even _ _ _ hX) hZ
  have hz : (monomialBasis d).coord I Qe = 0 := by
    exact coord_emittedBilinear_eq_zero_of_card_ne_two Q emit I (by omega)
  rw [hlog, map_add, hz, zero_add]

end TiltedIsing.Impl.RG.Packet3
