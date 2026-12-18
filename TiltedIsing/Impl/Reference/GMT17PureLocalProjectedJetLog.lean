-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalProjectedJetCoefficient
public import TiltedIsing.Impl.Reference.GMT17PureLocalSiteLogSeries
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetSites
import TiltedIsing.Impl.RG.FirstSourcesFiniteAlgebraNorm
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Summed connected expansion after projecting external momenta

The algebraic projection is applied to the moment functional before
resummation. Absolute summability of the representative therefore
suffices for the actual projected step. This is the low-mode version
of the connected expansion in GMT17 (6.52).
-/

public section

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann TwoBlock

variable {m D : ℕ}

set_option backward.isDefEq.respectTransparency false in
private theorem functional_expTrunc_of_summable
    (E : Alg m →ₗ[ℂ] Alg m) (hE1 : E 1 = 1) {X : Alg m} (hX : scalarPart X = 0)
    (hsum : ∀ U, Summable fun n => ‖(basis m).coord U
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) n)‖) :
    let S := basisTsum (basis m)
      (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X))
    scalarPart (E (expTrunc X)) = Complex.exp (scalarPart S) ∧
      logNormalized (E (expTrunc X)) = S - algebraMap ℂ (Alg m) (scalarPart S) := by
  let _ : FiniteDimensional ℂ (Alg m) := Module.Finite.of_basis (basis m)
  let _ : NormedRing (Alg m) := RG.firstSourceFiniteAlgebraNormedRing (Alg m)
  let _ : NormedAlgebra ℂ (Alg m) := RG.firstSourceFiniteAlgebraNormedAlgebra (Alg m)
  have _ : NormOneClass (Alg m) := RG.firstSourceFiniteAlgebra_normOne (Alg m)
  have _ : CompleteSpace (Alg m) := RG.firstSourceFiniteAlgebra_complete (Alg m)
  have hrep : ∀ x : Alg m, ∑ U, (basis m).coord U x • basis m U = x := fun x => by
    simp [Module.Basis.coord_apply]
  set c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X) with hc
  set S := basisTsum (basis m) c with hS
  -- the exponential of a scalar-free element is `expTrunc`
  have hexp : ∀ Y : Alg m, scalarPart Y = 0 → NormedSpace.exp Y = expTrunc Y := by
    intro Y hY
    rw [NormedSpace.exp_eq_tsum ℂ, expTrunc]
    refine tsum_eq_sum fun n hn => ?_
    simp only [Finset.mem_range, not_lt] at hn
    rw [pow_eq_zero_of_scalarPart_eq_zero_of_le hY (by omega), smul_zero]
  -- coordinatewise summability gives norm summability and the tsum `S`
  have hcs : ∀ U, Summable fun n => (basis m).coord U (c n) := fun U => (hsum U).of_norm
  have hnorm : Summable fun n => ‖c n‖ := by
    have hs : Summable (fun n => ∑ U, ‖(basis m).coord U (c n)‖ * ‖basis m U‖) :=
      summable_sum (fun U _ => (hsum U).mul_right _)
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    calc ‖c n‖ = ‖∑ U, (basis m).coord U (c n) • basis m U‖ := by
          rw [hrep]
      _ ≤ ∑ U, ‖(basis m).coord U (c n) • basis m U‖ := norm_sum_le _ _
      _ = _ := by simp only [norm_smul]
  have htsum : ∑' n, c n = S := by
    calc ∑' n, c n = ∑' n, ∑ U, (basis m).coord U (c n) • basis m U := by
          simp only [hrep]
      _ = ∑ U, ∑' n, (basis m).coord U (c n) • basis m U :=
          Summable.tsum_finsetSum fun U _ => (hcs U).smul_const _
      _ = S := by
          rw [hS, basisTsum]
          exact Finset.sum_congr rfl fun U _ => (hcs U).tsum_smul_const _
  -- the resummation identity of `RG.FirstSourcesAnalyticResummation`
  let E' : Alg m →L[ℂ] Alg m := LinearMap.toContinuousLinearMap E
  have hE' : E' 1 = 1 := hE1
  have hkey := RG.firstSourceFunctional_exp_log_of_summable E' hE' X hnorm
  change NormedSpace.exp (∑' n, c n) = E (NormedSpace.exp X) at hkey
  rw [htsum, hexp X hX] at hkey
  -- split `S = s + S₀`
  set s := scalarPart S with hs
  set S₀ := S - algebraMap ℂ (Alg m) s with hS₀
  have hS₀0 : scalarPart S₀ = 0 := by rw [hS₀, map_sub, scalarPart_algebraMap, sub_self]
  have hsplit : NormedSpace.exp S = Complex.exp s • expTrunc S₀ := by
    have hrad : ∀ Y : Alg m, Y ∈ Metric.eball (0 : Alg m) (NormedSpace.expSeries ℂ (Alg m)).radius :=
      fun Y => by
        rw [NormedSpace.expSeries_radius_eq_top]
        exact edist_lt_top _ _
    have hSS : S = algebraMap ℂ (Alg m) s + S₀ := by rw [hS₀]; abel
    rw [hSS, NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) (Algebra.commutes s S₀)
      (hrad _) (hrad _), ← NormedSpace.algebraMap_exp_comm, hexp S₀ hS₀0, Complex.exp_eq_exp_ℂ,
      Algebra.smul_def]
  rw [hsplit] at hkey
  have hne : Complex.exp s ≠ 0 := Complex.exp_ne_zero s
  refine ⟨?_, ?_⟩
  · rw [← hkey, map_smul, scalarPart_expTrunc_of_scalarPart_eq_zero hS₀0, smul_eq_mul, mul_one]
  · rw [← hkey, logNormalized_smul hne, logNormalized_expTrunc hS₀0]

private theorem augmentation_exteriorMap {M N : Type*}
    [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (U : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.map f U) = ExteriorAlgebra.algebraMapInv U := by
  have he : (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := N)).comp
      (ExteriorAlgebra.map f) = ExteriorAlgebra.algebraMapInv := by
    refine ExteriorAlgebra.hom_ext (LinearMap.ext fun v => ?_)
    simp [ExteriorAlgebra.algebraMapInv]
  exact AlgHom.congr_fun he U

/-- The retained-mode projector is unital and preserves the scalar part. -/
theorem scalarPart_projectPureLocalModes (S : Finset (Fin m)) (Z : Alg m) :
    scalarPart (projectPureLocalModes S Z) = scalarPart Z := by
  simp only [projectPureLocalModes, embedSplitModes, AlgHom.comp_apply, scalarPart_phiEmbed,
    restrictSiteModes, augmentation_exteriorMap]
  rw [scalarPart_apply]

private theorem map_logNormalized_projectPureLocalModes (S : Finset (Fin m)) (Z : Alg m) :
    projectPureLocalModes S (logNormalized Z) = logNormalized (projectPureLocalModes S Z) := by
  simp only [logNormalized, map_sum, map_smul, map_pow, map_sub, map_one,
    scalarPart_projectPureLocalModes]

private theorem logCoeff_projectedMoment (S : Finset (Fin m)) (g : Fin m → ℂ)
    (X : Alg m) (n : ℕ) :
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries ((projectPureLocalModes S).toLinearMap ∘ₗ partialWick g) X) n =
      projectPureLocalModes S (stepLogCoefficient g X n) := by
  have he := externalMomentSeries_comp (AlgHom.id ℂ (Alg m)) (partialWick g)
    (projectPureLocalModes S) X
  simp only [AlgHom.id_apply, AlgHom.toLinearMap_id, LinearMap.comp_id] at he
  rw [he, ordinaryLogCoefficient_map]
  rfl

/-- A summable site representative determines the actual finite step on
all of its retained modes, with the same vacuum factor. -/
theorem projectedJetLogExpansion_of_summable (g : Fin m → ℂ) (S : Finset (Fin m))
    (hg : ∀ i ∉ S, g i = 0) (Z : Algebra m)
    (B W : Fin D → Fin m → ℂ) (Y : Algebra D)
    (hrep : restrictSiteModes S Z = restrictSiteModes S
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap B W) Y))
    (hX : scalarPart (substitute (embedSplitModes m Z)) = 0)
    (hSum : ∀ V, Summable fun n => ‖(monomialBasis D).coord V
      (siteLogCoefficient (siteCov B W g) Y n)‖) :
    let X := substitute (embedSplitModes m Z)
    let T := siteLogSum (siteCov B W g) Y
    let F := fun T : Algebra D => phiEmbed (ExteriorAlgebra.map (extSiteMap B W) T)
    let A := partialWick g (expTrunc X)
    scalarPart A = Complex.exp ((monomialBasis D).coord ∅ T) ∧
      projectPureLocalModes S (logNormalized A) =
        projectPureLocalModes S (F (T - algebraMap ℂ (Algebra D) ((monomialBasis D).coord ∅ T))) := by
  let X := substitute (embedSplitModes m Z)
  let T := siteLogSum (siteCov B W g) Y
  let F := phiEmbed.comp (ExteriorAlgebra.map (extSiteMap B W))
  let Φ := ((projectPureLocalModes S).comp F).toLinearMap
  let E := (projectPureLocalModes S).toLinearMap ∘ₗ partialWick g
  let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries E X)
  have heq (n : ℕ) : c n = Φ (siteLogCoefficient (siteCov B W g) Y n) := by
    rw [show c n = _ from logCoeff_projectedMoment S g X n]
    exact projectPureLocalModes_stepLogCoefficient_eq_of_restrict g S hg Z B W Y hrep n
  have hsum : ∀ U, Summable fun n => ‖(basis m).coord U (c n)‖ := by
    intro U
    simp only [heq]
    exact summable_coord_map (monomialBasis D) (basis m) Φ _ hSum U
  have hE1 : E 1 = 1 := by simp [E, partialWick_one]
  have h := functional_expTrunc_of_summable E hE1 hX hsum
  have hT : basisTsum (basis m) c = Φ T := by
    change basisTsum (basis m) c =
      Φ (basisTsum (monomialBasis D) (siteLogCoefficient (siteCov B W g) Y))
    rw [map_basisTsum (monomialBasis D) (basis m) Φ _ hSum]
    exact congrArg (basisTsum (basis m)) (funext heq)
  have hsc (U : Algebra D) : scalarPart (Φ U) = (monomialBasis D).coord ∅ U := by
    change scalarPart (projectPureLocalModes S (phiEmbed
      (ExteriorAlgebra.map (extSiteMap B W) U))) = _
    rw [scalarPart_projectPureLocalModes, scalarPart_phiEmbed, algebraMapInv_map,
      algebraMapInv_eq_coord_empty]
  dsimp only at h
  change scalarPart (projectPureLocalModes S (partialWick g (expTrunc X))) =
    Complex.exp (scalarPart (basisTsum (basis m) c)) ∧
    logNormalized (projectPureLocalModes S (partialWick g (expTrunc X))) =
      basisTsum (basis m) c - algebraMap ℂ (Alg m) (scalarPart (basisTsum (basis m) c)) at h
  rw [hT, hsc, scalarPart_projectPureLocalModes, ← map_logNormalized_projectPureLocalModes] at h
  refine ⟨h.1, ?_⟩
  simpa only [F, map_sub, AlgHom.commutes, AlgHom.comp_apply, AlgHom.toLinearMap_apply, Φ] using h.2

end TiltedIsing.Impl.Reference.SiteCluster

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann SiteCluster TwoBlock

variable (P : GMT20Parameters) (c0 : ℝ)

/-- Successive retained mode sets are nested under the prescribed dyadic
cutoff. The connected expansion therefore also holds on the next shell. -/
theorem lowShellModes_succ_subset (hc : 0 < c0) (L : ℝ) (J : ℕ) :
    lowShellModes c0 L (J + 1) ⊆ lowShellModes c0 L J := by
  intro p hp
  have h := (Finset.mem_filter.mp hp).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ p, h.trans ?_⟩
  exact div_le_div_of_nonneg_left hc.le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_succ J))

/-- The actual pure-local step agrees with the summable Taylor-site
logarithm on the retained shell. The same identity yields its vacuum factor. -/
theorem pureLocalPotential_succ_project_eq_site_of_summable (hc : 0 < c0)
    (t : ℝ) (J : ℕ) (L : ℝ) (N : ℕ)
    (hV : scalarPart (P.pureLocalPotential c0 t J L) = 0)
    (Y : Algebra (taylorJetDim N))
    (hrep : restrictSiteModes (lowShellModes c0 L J) (P.splitPureLocalStepInput c0 t J L) =
      restrictSiteModes (lowShellModes c0 L J) (ExteriorAlgebra.map
        (firstStepGaussianLinearGeneratorMap (taylorJetProbe c0 L N false)
          (taylorJetProbe c0 L N true)) Y))
    (hSum : ∀ U, Summable fun n => ‖(monomialBasis (taylorJetDim N)).coord U
      (siteLogCoefficient (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
        (P.pureLocalStepCovariance c0 t J L)) Y n)‖) :
    let Z := siteLogSum (siteCov (taylorJetProbe c0 L N false) (taylorJetProbe c0 L N true)
      (P.pureLocalStepCovariance c0 t J L)) Y
    let z := (monomialBasis (taylorJetDim N)).coord ∅ Z
    scalarPart (P.pureLocalStepArgument c0 t J L) = Complex.exp z ∧
      projectPureLocalModes (lowShellModes c0 L J) (P.pureLocalPotential c0 t (J + 1) L) =
        projectPureLocalModes (lowShellModes c0 L J)
          (taylorJetReadout c0 L N (Z - algebraMap ℂ (Algebra (taylorJetDim N)) z)) := by
  let g := P.pureLocalStepCovariance c0 t J L
  have hZ : P.pureLocalStepExponent c0 t J L =
      substitute (embedSplitModes (irDim c0 L) (P.splitPureLocalStepInput c0 t J L)) :=
    P.pureLocalStepExponent_eq_substitute_splitModeInput c0 t J L
  have hx : scalarPart (substitute (embedSplitModes (irDim c0 L)
      (P.splitPureLocalStepInput c0 t J L))) = 0 := hZ ▸ P.scalarPart_pureLocalStepExponent c0 hV
  have hg : ∀ i ∉ lowShellModes c0 L J, g i = 0 :=
    P.shellCovariance_eq_zero_off_lowShellModes c0 hc L J (P.pureLocalScalarRatio c0 t J)
  have h := projectedJetLogExpansion_of_summable g _ hg
    (P.splitPureLocalStepInput c0 t J L) _ _ Y hrep hx hSum
  rw [← hZ] at h
  exact h

end TiltedIsing.Impl.Reference.GMT20Parameters
