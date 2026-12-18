-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowReadoutLimit
import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Tactic

/-! # Take the mixed readout of the normalized corrected window vacuum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarNormalizedRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

noncomputable local instance vacuumPlanarNormalizedSMul (n : ℕ) : ContinuousSMul ℂ (Algebra n) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra n).norm_smul_le).continuousSMul

private theorem vacuumPlanar_directional_eventuallyEq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    (v : List X) {f g : X → ℂ} (h : f =ᶠ[𝓝 x] g) :
    sourceDirectionalDerivative v f =ᶠ[𝓝 x] sourceDirectionalDerivative v g := by
  induction v with
  | nil => exact h
  | cons a v ih =>
    filter_upwards [ih.fderiv (𝕜 := ℂ)] with y hy
    exact congrArg (fun L : X →L[ℂ] ℂ => L a) hy

private theorem vacuumPlanar_directional_two_sub
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x : X}
    (a b : X) {f g : X → ℂ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) :
    sourceDirectionalDerivative [a,b] (fun y => f y - g y) x =
      sourceDirectionalDerivative [a,b] f x - sourceDirectionalDerivative [a,b] g x := by
  let E := ContinuousLinearMap.apply ℂ ℂ b
  have h₁ : (fun y => fderiv ℂ (fun z => f z - g z) y b) =ᶠ[𝓝 x]
      fun y => E (fderiv ℂ f y) - E (fderiv ℂ g y) := by
    filter_upwards [hf.eventually_analyticAt, hg.eventually_analyticAt] with y hfy hgy
    change fderiv ℂ (f - g) y b = _
    rw [fderiv_sub hfy.differentiableAt hgy.differentiableAt]
    rfl
  have hF : DifferentiableAt ℂ (E ∘ fderiv ℂ f) x :=
    ((E.analyticAt _).comp hf.fderiv).differentiableAt
  have hG : DifferentiableAt ℂ (E ∘ fderiv ℂ g) x :=
    ((E.analyticAt _).comp hg.fderiv).differentiableAt
  simp only [sourceDirectionalDerivative]
  rw [h₁.fderiv_eq]
  change fderiv ℂ ((E ∘ fderiv ℂ f) - (E ∘ fderiv ℂ g)) x a = _
  rw [fderiv_sub hF hG]
  rfl

/-- The normalized vacuum of the shell after the cutoff correction on
one finite section. The same compensator is present before both cuts. -/
@[expose] noncomputable def vacuumPlanarSectionRatio
    {n m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (w : Fin m → Fin 2) (q : Fin m → ℝ × ℝ)
    (fast : Matrix (Fin n) (Fin n) ℂ) (B W : Fin n → Fin m → ℂ) (Z : Algebra n) : ℂ :=
  let C := Matrix.diagonal (fun i => vacuumPlanarSectionDiagonal O 0 (w i) (q i))
  let H := Matrix.diagonal (fun i => adaptedInfraredShellMultiplier
    (physicalNativeShellChart (movingNativeChart O)) 0 (w i) (q i))
  let J := bilinearExp m (Matrix.diagonal fun i => vacuumPlanarSectionJet P (w i) (q i))
  let Y := finiteVolumeShellMoment fast LinearMap.id (firstStepGaussianLinearGeneratorMap B W) Z * J
  let V := finiteVolumeShellMoment C LinearMap.id LinearMap.id Y
  gaussianCovarianceFunctional H
    (IsNilpotent.exp (finiteVolumeConnectedInteraction ((grassmannScalarPart m V)⁻¹ • V)))

/-- The actual normalized corrected section vacuum has the mixed
readout of the two centered site logarithms. The polynomial and the
compensator are those in the finite common-window identity. -/
theorem vacuumPlanarSection_normalizedMixedReadout_eq_absorbed_of_nonzero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (x₀ a b : X) {n m : ℕ} (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (w : Fin m → Fin 2) (q : Fin m → ℝ × ℝ)
    (fast : Matrix (Fin n) (Fin n) ℂ) (B W : Fin n → Fin m → ℂ)
    (Z : X → Algebra n) (hZ : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x))
    (hfactor : ∀ j i, 1 + vacuumPlanarSectionDiagonal O j (w i) (q i) *
      vacuumPlanarSectionJet P (w i) (q i) ≠ 0) :
    let ratio x := vacuumPlanarSectionRatio P O w q fast B W (Z x)
    let site (j : Fin 2) (x : X) := gaussianCovarianceFunctional
      (fast + Matrix.of (fun i k => ∑ l,
        B i l * physicalTorusUVLocalCorrection P O j (w l) (q l) * W k l)) (Z x)
    let centered (f : X → ℂ) := fun x => Complex.log (f x / f x₀)
    (∀ j, AnalyticAt ℂ (site j) x₀) → (∀ j, site j x₀ ≠ 0) →
    sourceDirectionalDerivative [a,b] (centered ratio) x₀ =
      sourceDirectionalDerivative [a,b] (centered (site 1)) x₀ -
        sourceDirectionalDerivative [a,b] (centered (site 0)) x₀ := by
  intro ratio site centered hA hn
  have hEq : centered ratio =ᶠ[𝓝 x₀] fun x => centered (site 1) x - centered (site 0) x :=
    vacuumPlanarSection_basedLog_eq_absorbed_of_nonzero x₀ P O w q fast B W Z hZ hfactor
      (fun j => (hA j).continuousAt) hn
  have hana (j : Fin 2) : AnalyticAt ℂ (centered (site j)) x₀ := by
    have hb : AnalyticAt ℂ (fun x => site j x / site j x₀) x₀ := (hA j).div_const
    exact hb.clog (by simpa only [div_self (hn j)] using Complex.one_mem_slitPlane)
  exact (vacuumPlanar_directional_eventuallyEq [a,b] hEq).eq_of_nhds.trans
    (vacuumPlanar_directional_two_sub a b (hana 1) (hana 0))

private abbrev VacuumPlanarSectionGrid (R h : ℝ) :=
  Fin 2 × ↥(vacuumPlanarSectionModes R h)

private noncomputable def vacuumPlanarSectionGridQ {R h : ℝ}
    (u : VacuumPlanarSectionGrid R h) : ℝ × ℝ :=
  (h * (u.2.val.1 : ℝ), h * (u.2.val.2 : ℝ))

private noncomputable def vacuumPlanarSectionGridLeg {R h : ℝ}
    (O : AdaptedInfraredCutoffData) (u : VacuumPlanarSectionGrid R h) (x : ℝ × ℝ) : ℂ :=
  vacuumPlanarSectionLeg h (O.shell.p u.1 + vacuumPlanarSectionGridQ u) x

/-- The auxiliary momentum-mesh readout of the normalized corrected shell
vacuum on a site insertion. Both cutoffs use the same enumeration, site lift
and compensator. For the physical finite-section comparison, use the two
`externalKernel` legs in `vacuumPlanarSpatial_sectionSite_tendsto_of_memberReserves`
(`CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit.lean`). -/
noncomputable def physicalVacuumPlanarSectionRatio
    {n : ℕ} (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (R h : ℝ) (site : Fin n → HexCoord) (Z : Algebra n) : ℂ :=
  let u := (Fintype.equivFin (VacuumPlanarSectionGrid R h)).symm
  let w i := (u i).1
  let q i := vacuumPlanarSectionGridQ (u i)
  let fast : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    dressedSourceFastSpatialMatrixElement F z (site i - site j)
  let B i k := vacuumPlanarSectionGridLeg O (u k) ((site i).1, (site i).2)
  let W i k := vacuumPlanarSectionGridLeg O (u k) (-(((site i).1 : ℝ), ((site i).2 : ℝ)))
  vacuumPlanarSectionRatio (sourceFastSetup F z) O w q fast B W Z

/-- At a fixed mesh, enumerate the physical slow modes to identify
both absorbed site matrices of the normalized shell readout. -/
theorem physicalVacuumPlanarSectionRatio_mixedReadout_eq_absorbed_of_nonzero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x₀ a b : X)
    {n : ℕ} (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (R h : ℝ) (site : Fin n → HexCoord) (Z : X → Algebra n)
    (hZ : AnalyticAt ℂ Z x₀) (heven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x))
    (hfactor : ∀ j w q, 1 + vacuumPlanarSectionDiagonal O j w q *
      vacuumPlanarSectionJet (sourceFastSetup F z) w q ≠ 0) :
    let C (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun i k =>
      physicalVacuumPlanarSectionRow F z O R h j (site i - site k)
    let P (j : Fin 2) (x : X) := gaussianCovarianceFunctional (C j) (Z x)
    let ratio (x : X) := physicalVacuumPlanarSectionRatio F z O R h site (Z x)
    let centered (f : X → ℂ) := fun x => Complex.log (f x / f x₀)
    (∀ j, P j x₀ ≠ 0) →
    sourceDirectionalDerivative [a,b] (centered ratio) x₀ =
      sourceDirectionalDerivative [a,b] (centered (P 1)) x₀ -
        sourceDirectionalDerivative [a,b] (centered (P 0)) x₀ := by
  intro C P ratio centered hn
  let u := (Fintype.equivFin (VacuumPlanarSectionGrid R h)).symm
  let w i := (u i).1
  let q i := vacuumPlanarSectionGridQ (u i)
  let fast : Matrix (Fin n) (Fin n) ℂ := fun i j =>
    dressedSourceFastSpatialMatrixElement F z (site i - site j)
  let B i k := vacuumPlanarSectionGridLeg O (u k) ((site i).1, (site i).2)
  let W i k := vacuumPlanarSectionGridLeg O (u k) (-(((site i).1 : ℝ), ((site i).2 : ℝ)))
  let L j := fast + Matrix.of (fun i k => ∑ l, B i l *
    physicalTorusUVLocalCorrection (sourceFastSetup F z) O j (w l) (q l) * W k l)
  have hEq (j : Fin 2) : L j = C j := by
    ext i k
    rw [show L j i k = _ from Matrix.add_apply _ _ i k, Matrix.of_apply,
      show C j i k = _ from physicalVacuumPlanarSectionRow_eq_pullback F z O R h j (site i) (site k)]
    apply congrArg (fast i k + ·)
    let term (v : VacuumPlanarSectionGrid R h) :=
      vacuumPlanarSectionGridLeg O v ((site i).1, (site i).2) *
      physicalTorusUVLocalCorrection (sourceFastSetup F z) O j v.1 (vacuumPlanarSectionGridQ v) *
        vacuumPlanarSectionGridLeg O v (-(((site k).1 : ℝ), ((site k).2 : ℝ)))
    change (∑ l, term (u l)) = _
    rw [u.sum_comp term, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro v _
    exact Finset.sum_coe_sort (vacuumPlanarSectionModes R h) (fun k' =>
      vacuumPlanarSectionLeg h (O.shell.p v + (h * (k'.1 : ℝ), h * (k'.2 : ℝ)))
        ((site i).1, (site i).2) *
      physicalTorusUVLocalCorrection (sourceFastSetup F z) O j v (h * (k'.1 : ℝ), h * (k'.2 : ℝ)) *
      vacuumPlanarSectionLeg h (O.shell.p v + (h * (k'.1 : ℝ), h * (k'.2 : ℝ)))
        (-(((site k).1 : ℝ), ((site k).2 : ℝ))))
  have hA (j : Fin 2) : AnalyticAt ℂ (P j) x₀ :=
    ((gaussianCovarianceFunctional (C j)).toContinuousLinearMap.analyticAt _).comp hZ
  let S (j : Fin 2) (x : X) := gaussianCovarianceFunctional (L j) (Z x)
  have hv := vacuumPlanarSection_normalizedMixedReadout_eq_absorbed_of_nonzero x₀ a b
    (sourceFastSetup F z) O w q fast B W Z heven (fun j l => hfactor j (w l) (q l))
  have hSite (j : Fin 2) : S j = P j :=
    congrArg (fun M => fun x => gaussianCovarianceFunctional M (Z x)) (hEq j)
  have hSA (j : Fin 2) : AnalyticAt ℂ (S j) x₀ := (hSite j).symm ▸ hA j
  have hSN (j : Fin 2) : S j x₀ ≠ 0 := (congrFun (hSite j) x₀).trans_ne (hn j)
  let read (f : X → ℂ) := sourceDirectionalDerivative [a,b] (centered f) x₀
  have hRead : read ratio = read (S 1) - read (S 0) := hv hSA hSN
  exact hRead.trans (congrArg₂ Sub.sub (congrArg read (hSite 1)) (congrArg read (hSite 0)))

/-- Removing the common physical mesh at a fixed site window gives
the mixed readout of the two planar based logarithms. The function
being limited is the normalized cutoff-corrected vacuum itself. -/
theorem physicalVacuumPlanarSectionRatio_mixedReadout_tendsto_of_pairingLimit
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (x₀ a b : X)
    {n : ℕ} (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (R : ℝ) (site : Fin n → HexCoord) (Z : X → Algebra n)
    (hZ : AnalyticAt ℂ Z x₀) (heven : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x))
    (hfactor : ∀ j w q, 1 + vacuumPlanarSectionDiagonal O j w q *
      vacuumPlanarSectionJet (sourceFastSetup F z) w q ≠ 0)
    (hrow : ∀ j x, Tendsto (fun h => physicalVacuumPlanarSectionRow F z O R h j x) (𝓝[>] 0)
      (𝓝 (physicalVacuumNativeLatticeRow F z O j x))) :
    let G (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun i k =>
      physicalVacuumNativeLatticeRow F z O j (site i - site k)
    let f (j : Fin 2) (x : X) := gaussianCovarianceFunctional (G j) (Z x)
    let ratio (h : ℝ) (x : X) := physicalVacuumPlanarSectionRatio F z O R h site (Z x)
    let centered (p : X → ℂ) := fun x => Complex.log (p x / p x₀)
    (∀ j, f j x₀ ≠ 0) →
    Tendsto (fun h => sourceDirectionalDerivative [a,b] (centered (ratio h)) x₀) (𝓝[>] 0)
      (𝓝 (sourceDirectionalDerivative [a,b] (centered (f 1)) x₀ -
        sourceDirectionalDerivative [a,b] (centered (f 0)) x₀)) := by
  intro G f ratio centered hbase
  let C (h : ℝ) (j : Fin 2) : Matrix (Fin n) (Fin n) ℂ := fun i k =>
    physicalVacuumPlanarSectionRow F z O R h j (site i - site k)
  let P (h : ℝ) (j : Fin 2) (x : X) := gaussianCovarianceFunctional (C h j) (Z x)
  have hC (j : Fin 2) (u v : Fin n) : Tendsto (fun h => C h j u v) (𝓝[>] 0) (𝓝 (G j u v)) :=
    hrow j (site u - site v)
  have hlimit := vacuumPlanarWindow_mixedReadout_tendsto_of_covariance (𝓝[>] 0) C G
    hC Z x₀ a b hZ hbase
  have hn (j : Fin 2) : ∀ᶠ h in 𝓝[>] 0, P h j x₀ ≠ 0 :=
    (firstBulkGaussian_tendsto_of_covariance (fun h => C h j) (G j) (hC j) (Z x₀)).eventually_ne
      (hbase j)
  apply hlimit.congr'
  filter_upwards [hn 0, hn 1] with h h₀ h₁
  exact (physicalVacuumPlanarSectionRatio_mixedReadout_eq_absorbed_of_nonzero x₀ a b
    F z O R h site Z hZ heven hfactor (fun j => by fin_cases j <;> assumption)).symm

end TiltedIsing.Impl.RG.Packet3

