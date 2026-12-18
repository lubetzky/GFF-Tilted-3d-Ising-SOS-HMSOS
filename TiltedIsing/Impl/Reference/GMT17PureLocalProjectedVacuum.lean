-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetSites
public import TiltedIsing.Impl.Reference.GMT17PureLocalLowModeTransport
public import TiltedIsing.Impl.Reference.GMT17PureLocalCumulant
import Mathlib.Tactic

/-!
# Vacuum clause under signed low-mode equivalence

Discarding modes outside the current covariance support leaves every
scalar connected coefficient unchanged. A summable Taylor-jet
representative therefore gives the vacuum clause even if it represents
the actual exponent only on the retained modes. This is the vacuum
transfer, using GMT17 (6.52), arXiv:1406.7710.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

/-- The identity matrices on the two colors, in split mode coordinates. -/
noncomputable def identityModeProbe (m : ℕ) (i j : Fin m) : ℂ :=
  if i = j then 1 else 0

/-- Project the external generators of the finite reference algebra to
split color coordinates, discarding all old integrated generators. -/
noncomputable def splitModeGen (m : ℕ) : Gen m →ₗ[ℂ] GeneratorSpace m :=
  (Pi.basisFun ℂ (Fin (4 * m))).constr ℂ fun i =>
    if hi : i.val < 2 * m then
      let a : Fin m := ⟨i.val / 2, by omega⟩
      if i.val % 2 = 0 then blackVector a else whiteVector a
    else 0

private theorem splitModeGen_embed_shift (m : ℕ) :
    shiftGen.comp (phiEmbedGen.comp
      ((extSiteMap (identityModeProbe m) (identityModeProbe m)).comp (splitModeGen m))) =
        (shiftGen : Gen m →ₗ[ℂ] Gen m) := by
  classical
  refine (Pi.basisFun ℂ (Fin (4 * m))).ext fun i => ?_
  simp only [LinearMap.comp_apply, splitModeGen, Module.Basis.constr_basis]
  by_cases hi : i.val < 2 * m
  · simp only [hi, dite_true]
    let a : Fin m := ⟨i.val / 2, by omega⟩
    by_cases h : i.val % 2 = 0
    · have he : phiIdx a false = i := by
        apply Fin.ext
        simp only [phiIdx, Bool.false_eq_true, ite_false, add_zero, a]
        omega
      rw [if_pos h, extSiteMap_black]
      simp only [identityModeProbe, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, phiEmbedGen_phiGen_phiIdx,
        ← single_eq_basisFun]
      change shiftGen (Pi.single (phiIdx a false) 1) = _
      rw [he]
    · have he : phiIdx a true = i := by
        apply Fin.ext
        simp only [phiIdx, ite_true, a]
        omega
      rw [if_neg h, extSiteMap_white]
      simp only [identityModeProbe, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, phiEmbedGen_phiGen_phiIdx,
        ← single_eq_basisFun]
      change shiftGen (Pi.single (phiIdx a true) 1) = _
      rw [he]
  · rw [dif_neg hi, map_zero, map_zero, map_zero, shiftGen, Module.Basis.constr_basis, dif_neg hi]

/-- Reordering the input into split colors and embedding it back before
the Gaussian substitution gives the exact same exponent. -/
theorem substitute_eq_splitMode {m : ℕ} (X : Alg m) :
    substitute X = substitute (phiEmbed (ExteriorAlgebra.map
      (extSiteMap (identityModeProbe m) (identityModeProbe m))
        (ExteriorAlgebra.map (splitModeGen m) X))) := by
  simp only [substitute, phiEmbed, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← LinearMap.comp_assoc]
  simp only [LinearMap.comp_assoc, splitModeGen_embed_shift]

private theorem siteCov_identityModeProbe {m : ℕ} (g : Fin m → ℂ) :
    siteCov (identityModeProbe m) (identityModeProbe m) g = Matrix.diagonal g := by
  classical
  have h : modeMask (Finset.univ : Finset (Fin m)) = identityModeProbe m := by
    funext i j
    simp [modeMask, identityModeProbe]
  rw [← h]
  exact siteCov_modeMask Finset.univ g (by simp)

/-- A retained-mode representative determines the vacuum coefficient at
every order. The mask acts in split color coordinates. The embedding into
the finite reference algebra uses its interleaved field order. -/
theorem vacuumCoeff_eq_site_of_restrictModes {m D : ℕ} (g : Fin m → ℂ) (S : Finset (Fin m))
    (hg : ∀ i ∉ S, g i = 0) (Z : Algebra m)
    (B W : Fin D → Fin m → ℂ) (Y : Algebra D)
    (hrep : restrictSiteModes S Z = restrictSiteModes S
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y))
    (n : ℕ) :
    firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      (scalarPart ∘ₗ partialWick g) (substitute (phiEmbed (ExteriorAlgebra.map
        (extSiteMap (identityModeProbe m) (identityModeProbe m)) Z)))) n =
      (monomialBasis D).coord ∅ (siteLogCoefficient (siteCov B W g) Y n) := by
  rw [vacuumLogCoefficient_phiEmbed_map, siteCov_identityModeProbe]
  have heq := restrictSiteModes_siteLogCoefficient_congr S g hg hrep n
  have hscalar (X : Algebra m) : (monomialBasis m).coord ∅ (restrictSiteModes S X) =
      (monomialBasis m).coord ∅ X := by
    simp only [restrictSiteModes, ← algebraMapInv_eq_coord_empty, algebraMapInv_map]
  have h := congrArg ((monomialBasis m).coord ∅) heq
  rw [hscalar, hscalar, siteLogCoefficient_map] at h
  change _ = (monomialBasis m).coord ∅ (ExteriorAlgebra.map
    (firstStepGaussianLinearGeneratorMap B W) (siteLogCoefficient (siteCov B W g) Y n)) at h
  simp only [← algebraMapInv_eq_coord_empty, algebraMapInv_map] at h
  simpa only [algebraMapInv_eq_coord_empty, siteLogCoefficient, map_smul, smul_eq_mul] using h

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

/-- One shell has nonzero vacuum whenever the exact Taylor-jet
representative on the retained modes has a summable scalar log. -/
theorem pureLocal_vacuum_ne_zero_of_summable_projected_jet (hc : 0 < c0)
    (t : ℝ) (J : ℕ) (L : ℝ) (N : ℕ)
    (hV : scalarPart (P.pureLocalPotential c0 t J L) = 0)
    (Z : Algebra (irDim c0 L)) (Y : Algebra (taylorJetDim N))
    (hZ : P.pureLocalStepExponent c0 t J L = substitute (phiEmbed (ExteriorAlgebra.map
      (extSiteMap (identityModeProbe (irDim c0 L)) (identityModeProbe (irDim c0 L))) Z)))
    (hrep : restrictSiteModes (lowShellModes c0 L J) Z =
      restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y))
    (hSum : Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord ∅
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t J L)) Y n)‖) :
    scalarPart (P.pureLocalStepArgument c0 t J L) ≠ 0 := by
  apply P.scalarPart_pureLocalStepArgument_ne_zero_of_summable c0 hV
  unfold pureLocalVacuumLogCoefficient
  rw [hZ]
  have hg : ∀ i ∉ lowShellModes c0 L J, P.pureLocalStepCovariance c0 t J L i = 0 :=
    P.shellCovariance_eq_zero_off_lowShellModes c0 hc L J (P.pureLocalScalarRatio c0 t J)
  have hcoeff := vacuumCoeff_eq_site_of_restrictModes _ _ hg Z _ _ Y hrep
  simp_rw [hcoeff]
  exact hSum

/-- The actual pure-local input before substitution, in split mode coordinates. -/
noncomputable def splitPureLocalStepInput (t : ℝ) (J : ℕ) (L : ℝ) : Algebra (irDim c0 L) :=
  let r := limitLocalValues c0 (P.pureLocalPotential c0 t J)
  ExteriorAlgebra.map (splitModeGen (irDim c0 L))
    ((t : ℂ) • localQuartic c0 L + rescaleEven ((1 + P.scalarRatio r)⁻¹)
      (P.pureLocalPotential c0 t J L - localQuadratic c0 L r.nu r.grad -
        r.quartic • localQuartic c0 L))

/-- The split input encodes exactly the project's exponent before doing
any trimming or low-mode replacement. -/
theorem pureLocalStepExponent_eq_substitute_splitModeInput (t : ℝ) (J : ℕ) (L : ℝ) :
    P.pureLocalStepExponent c0 t J L =
      substitute (phiEmbed (ExteriorAlgebra.map
        (extSiteMap (identityModeProbe (irDim c0 L)) (identityModeProbe (irDim c0 L)))
        (P.splitPureLocalStepInput c0 t J L))) := by
  unfold pureLocalStepExponent splitPureLocalStepInput
  apply substitute_eq_splitMode

end TiltedIsing.Impl.Reference.GMT20Parameters
