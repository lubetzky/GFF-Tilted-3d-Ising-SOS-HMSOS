-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticAbsorbedLog
import all TiltedIsing.Impl.Reference.C3QuarticShellFieldTransport
import all TiltedIsing.Impl.Reference.GMT17PureLocalInversion
import TiltedIsing.Impl.Reference.GMT17PureLocalCumulantNaturality
import Mathlib.Tactic

/-! # Transport the outgoing shell logarithm to the slow coordinates -/

public section

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

/-- The absorbed leg weights in the original two-block carrier. -/
@[expose] def packet7C3ShellLegWeight {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (k : Fin (4*m)) : ℂ :=
  if h : k.val < 2*m then a * r ⟨k.val/2, by omega⟩ else 1

theorem packet7C3ShellLegWeight_phiIdx {m : ℕ} (a : ℂ) (r : Fin m → ℂ)
    (i : Fin m) (p : Bool) : packet7C3ShellLegWeight a r (phiIdx i p) = a * r i := by
  have h : (phiIdx i p).val < 2*m := by
    have := i.isLt
    cases p <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega
  rw [packet7C3ShellLegWeight, dite_eq_left h]
  congr 2
  apply Fin.ext
  cases p <;> simp only [phiIdx, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem slowLegMap_eq {m : ℕ} (a : ℂ) (r : Fin m → ℂ) :
    (diagGen (packet7C3ShellLegWeight a r)).comp (phiEmbedGen.comp (packet7C3ColourToSlow m)) =
      phiEmbedGen.comp ((packet7C3ColourToSlow m).comp ((a • LinearMap.id).comp
        (firstStepGaussianLinearGeneratorMap (Matrix.diagonal r) (Matrix.diagonal r)))) := by
  let M := firstStepGaussianLinearGeneratorMap (Matrix.diagonal r) (Matrix.diagonal r)
  have hB (i : Fin m) : M (blackVector i) = r i • blackVector i := by
    unfold M
    rw [firstStepGaussianLinearGeneratorMap_black (Matrix.diagonal r) (Matrix.diagonal r) i]
    simp [Matrix.diagonal_apply, ite_smul]
  have hW (i : Fin m) : M (whiteVector i) = r i • whiteVector i := by
    unfold M
    rw [firstStepGaussianLinearGeneratorMap_white (Matrix.diagonal r) (Matrix.diagonal r) i]
    simp [Matrix.diagonal_apply, ite_smul]
  have hGen (i : Fin m) (p : Bool) :
      diagGen (packet7C3ShellLegWeight a r) (Pi.single (phiIdx i p) 1) =
        (a * r i) • Pi.single (phiIdx i p) 1 := by
    funext k
    by_cases hk : k = phiIdx i p
    · subst k
      simp [diagGen, packet7C3ShellLegWeight_phiIdx, Pi.smul_apply, smul_eq_mul]
    · simp [diagGen, Pi.single_eq_of_ne hk, Pi.smul_apply]
  apply colourGen_ext
  · intro i
    change diagGen (packet7C3ShellLegWeight a r) (phiEmbedGen (packet7C3ColourToSlow m (blackVector i))) =
      phiEmbedGen (packet7C3ColourToSlow m (a • M (blackVector i)))
    simp only [hB, smul_smul, map_smul, colourToSlow_black, phiEmbedGen_phiGen_phiIdx, hGen]
  · intro i
    change diagGen (packet7C3ShellLegWeight a r) (phiEmbedGen (packet7C3ColourToSlow m (whiteVector i))) =
      phiEmbedGen (packet7C3ColourToSlow m (a • M (whiteVector i)))
    simp only [hW, smul_smul, map_smul, colourToSlow_white, phiEmbedGen_phiGen_phiIdx, hGen]

private theorem finiteShellMoment_slow_map {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (R : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m) (X : Algebra m) :
    finiteVolumeShellMoment C LinearMap.id R X =
      ExteriorAlgebra.map R (finiteVolumeShellMoment C LinearMap.id LinearMap.id X) := by
  have h : ((LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m).prod R) =
      (LinearMap.id.prodMap R).comp (LinearMap.id.prod LinearMap.id) := by
    ext v <;> rfl
  unfold finiteVolumeShellMoment
  rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    externalCovarianceFunctional_map_external]

/-- The separated Gaussian weight in the absorbed shell is the ordinary
outgoing-cutoff Wick weight with a diagonal map on the external fields. -/
theorem packet7C3ShellMoment_eq_slowLegMap {m : ℕ}
    (C r : Fin m → ℂ) (a : ℂ) (X : Alg m) :
    let R := firstStepGaussianLinearGeneratorMap (Matrix.diagonal r) (Matrix.diagonal r)
    let T := (a • LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)
    let E := phiEmbed.comp (ExteriorAlgebra.map ((packet7C3ColourToSlow m).comp T))
    E (finiteVolumeShellMoment (Matrix.diagonal C) LinearMap.id R (gmt20NativeUVBareColourMap m X)) =
      torus (packet7C3ShellLegWeight a r) (partialWick C (substitute X)) := by
  intro R T E
  let Y := gmt20NativeUVBareColourMap m X
  rw [partialWick_eq_external]
  change E (finiteVolumeShellMoment (Matrix.diagonal C) LinearMap.id R Y) =
    torus (packet7C3ShellLegWeight a r)
      (phiEmbed (externalCovarianceFunctional (Matrix.diagonal C) (splitAlg (substitute X))))
  rw [splitSubstitute_eq_colourDiagonal]
  change E (finiteVolumeShellMoment (Matrix.diagonal C) LinearMap.id R Y) =
    torus (packet7C3ShellLegWeight a r)
      (phiEmbed (finiteVolumeShellMoment (Matrix.diagonal C) LinearMap.id (packet7C3ColourToSlow m) Y))
  rw [finiteShellMoment_slow_map (Matrix.diagonal C) R,
    finiteShellMoment_slow_map (Matrix.diagonal C) (packet7C3ColourToSlow m)]
  let Z := finiteVolumeShellMoment (Matrix.diagonal C) LinearMap.id LinearMap.id Y
  change phiEmbed (ExteriorAlgebra.map ((packet7C3ColourToSlow m).comp T)
    (ExteriorAlgebra.map R Z)) =
      torus (packet7C3ShellLegWeight a r) (phiEmbed (ExteriorAlgebra.map (packet7C3ColourToSlow m) Z))
  simp only [phiEmbed, torus, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  have h := slowLegMap_eq a r
  dsimp only [R, T]
  simp only [LinearMap.comp_assoc] at h ⊢
  rw [h]

/-- A diagonal field map commutes with the finite normalization. -/
theorem packet7C3_logNormalized_torus {m : ℕ} (a : Fin (4*m) → ℂ) (V : Alg m) :
    logNormalized (torus a V) = torus a (logNormalized V) := by
  have hScalar : scalarPart (torus a V) = scalarPart V := by
    simpa only [scalarPart, Module.Basis.coord_apply, Finset.prod_empty, one_mul] using
      repr_torus a V ∅
  simp only [logNormalized, hScalar, map_sum, map_smul, map_pow, map_sub, map_one]

/-- Entrywise, the diagonal transport contributes the product of the
surviving leg weights to the ordinary connected logarithm. -/
theorem packet7C3ShellLog_coord_eq_slowLegProduct {m : ℕ}
    (C r : Fin m → ℂ) (a : ℂ) (X : Alg m) (u : Finset (Fin (4*m))) :
    let R := firstStepGaussianLinearGeneratorMap (Matrix.diagonal r) (Matrix.diagonal r)
    let T := (a • LinearMap.id : GeneratorSpace m →ₗ[ℂ] GeneratorSpace m)
    let E := phiEmbed.comp (ExteriorAlgebra.map ((packet7C3ColourToSlow m).comp T))
    (basis m).coord u (logNormalized (E (finiteVolumeShellMoment (Matrix.diagonal C)
      LinearMap.id R (gmt20NativeUVBareColourMap m (expTrunc X))))) =
      (∏ i ∈ u, packet7C3ShellLegWeight a r i) *
        (basis m).coord u (logNormalized (partialWick C (expTrunc (substitute X)))) := by
  intro R T E
  rw [packet7C3ShellMoment_eq_slowLegMap C r a (expTrunc X), packet7C3_logNormalized_torus]
  have hExp : substitute (expTrunc X) = expTrunc (substitute X) := by
    simp only [expTrunc, map_sum, map_smul, map_pow]
  rw [hExp]
  exact repr_torus _ _ _

end TiltedIsing.Impl.Reference
