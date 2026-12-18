-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSections
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumCutoffGerm
import TiltedIsing.Impl.RG.BulkFirstStepGaussianContinuity
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedOuterChart
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # Absorption on one common finite momentum window -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Topology

/-- The sampled compensator is the quadratic symbol of the same
localized jet used by the corrected ordered endpoint. -/
theorem vacuumPlanarSectionJet_eq_compensatingSymbol
    (P : PhysicalDispersionSetup) (p : Fin 2 → ℝ × ℝ) (w : Fin 2) (q : ℝ × ℝ) :
    vacuumPlanarSectionJet P w q =
      (JetKernel.localize p P.s0.val (coefficientRgCompensatingJet P.y)).symbol
        1 (jetQuadraticLabels w) (fun _ => q) := by
  rw [coefficientRgCompensatingJet_symbol_eq]
  rfl

/-- One Fourier leg carries the square root of the normalized cell
area. The two colours use opposite phases at the same momentum. -/
@[expose] noncomputable def vacuumPlanarSectionLeg
    (h : ℝ) (p x : ℝ × ℝ) : ℂ :=
  ((h / (2 * Real.pi) : ℝ) : ℂ) * Complex.exp (Complex.I * (momentumPairing p x : ℂ))

/-- The weighted pullback of one diagonal entry is precisely the
corresponding quadrature summand in the spatial displacement. -/
theorem vacuumPlanarSectionLeg_mul
    (h : ℝ) (p x z : ℝ × ℝ) (c : ℂ) :
    vacuumPlanarSectionLeg h p x * c * vacuumPlanarSectionLeg h p (-z) =
      ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) : ℂ) * (h : ℂ) ^ 2 * c *
        Complex.exp (Complex.I * (momentumPairing p (x - z) : ℂ)) := by
  have hp : momentumPairing p x + momentumPairing p (-z) = momentumPairing p (x - z) := by
    simp only [momentumPairing, Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    ring
  have hexp :
      Complex.exp (Complex.I * (momentumPairing p x : ℂ)) *
        Complex.exp (Complex.I * (momentumPairing p (-z) : ℂ)) =
      Complex.exp (Complex.I * (momentumPairing p (x - z) : ℂ)) := by
    rw [← Complex.exp_add, ← mul_add, ← Complex.ofReal_add, hp]
  have hweight : (((h / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 =
      ((((2 * Real.pi) ^ 2 : ℝ)⁻¹) : ℂ) * (h : ℂ) ^ 2 := by
    push_cast
    rw [div_pow, div_eq_mul_inv, mul_comm]
  unfold vacuumPlanarSectionLeg
  calc
    _ = (((h / (2 * Real.pi) : ℝ) : ℂ)) ^ 2 * c *
        (Complex.exp (Complex.I * (momentumPairing p x : ℂ)) *
          Complex.exp (Complex.I * (momentumPairing p (-z) : ℂ))) := by ring
    _ = _ := by rw [hweight, hexp]

/-- The physical section row is exactly the pullback through the two
normalized Fourier legs, with the moving zero added to each relative
momentum. The finite mode set is the same for both cutoffs. -/
theorem physicalVacuumPlanarSectionRow_eq_pullback
    (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData) (R h : ℝ) (j : Fin 2) (x y : HexCoord) :
    let q (k : ℤ × ℤ) : ℝ × ℝ := (h * (k.1 : ℝ), h * (k.2 : ℝ))
    let p (w : Fin 2) (k : ℤ × ℤ) := O.shell.p w + q k
    physicalVacuumPlanarSectionRow F z O R h j (x - y) =
      dressedSourceFastSpatialMatrixElement F z (x - y) +
        ∑ w : Fin 2, ∑ k ∈ vacuumPlanarSectionModes R h,
          vacuumPlanarSectionLeg h (p w k) (x.1, x.2) *
            physicalTorusUVLocalCorrection (sourceFastSetup F z) O j w (q k) *
            vacuumPlanarSectionLeg h (p w k) (-((y.1 : ℝ), (y.2 : ℝ))) := by
  intro q p
  rw [physicalVacuumPlanarSectionRow]
  congr 1
  apply Finset.sum_congr rfl
  intro w _
  unfold vacuumPlanarSectionLine
  rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [vacuumPlanarSectionLeg_mul]
  change _ * (_ / (1 + _ * _) * _) = _
  rw [vacuumPlanarSectionDiagonal_absorb]
  have hxy : (((x - y).1 : ℝ), ((x - y).2 : ℝ)) =
      ((x.1 : ℝ), (x.2 : ℝ)) - ((y.1 : ℝ), (y.2 : ℝ)) := by
    simp
  rw [← hxy]
  have hp : momentumPairing (p w k) ((x - y).1, (x - y).2) =
      momentumPairing (O.shell.p w) ((x - y).1, (x - y).2) +
        momentumPairing (q k) ((x - y).1, (x - y).2) := by
    simp only [p, momentumPairing, Prod.fst_add, Prod.snd_add]
    ring
  rw [hp, Complex.ofReal_add, mul_add, Complex.exp_add]
  ring

/-- The difference between the two unabsorbed cutoff diagonals is the
literal first native shell, on the same modes even at a zero of the
dressed dispersion. -/
theorem vacuumPlanarSectionDiagonal_zero_add_firstShell
    (O : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) :
    vacuumPlanarSectionDiagonal O 0 w q +
      adaptedInfraredShellMultiplier (physicalNativeShellChart (movingNativeChart O)) 0 w q =
      vacuumPlanarSectionDiagonal O 1 w q := by
  let D := localDispersion O.shell w q
  have hD : localDispersion (physicalNativeShellChart (movingNativeChart O)).shell w q = D := rfl
  unfold adaptedInfraredShellMultiplier
  rw [hD]
  by_cases hd : D = 0
  · simp [vacuumPlanarSectionDiagonal, ← show D = localDispersion O.shell w q from rfl, hd]
  rw [dite_eq_left hd]
  have hcut :
      adaptedInfraredShellCutoff (physicalNativeShellChart (movingNativeChart O)) 0 q =
        nativeAdaptedInfraredCutoff (movingNativeChart O) 0 q -
          nativeAdaptedInfraredCutoff (movingNativeChart O) 1 q := rfl
  rw [hcut]
  unfold vacuumPlanarSectionDiagonal
  simp only [ite_true, ite_eq_right one_ne_zero, Complex.ofReal_sub]
  change (_ / D) + (_ / D) = _ / D
  rw [← add_div]
  congr 1
  ring

/-- The same quadratic in the same finite momentum space can be used
at both cutoffs. The Gaussian on the original finite site window has
the pulled-back absorbed covariance, with both colour legs retained. -/
theorem vacuumPlanarSection_windowMoment_eq_absorbed
    {n m : ℕ}
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (w : Fin m → Fin 2) (q : Fin m → ℝ × ℝ)
    (fast : Matrix (Fin n) (Fin n) ℂ) (B W : Fin n → Fin m → ℂ)
    (Z : Algebra n) (j : Fin 2)
    (hfactor : ∀ i, 1 + vacuumPlanarSectionDiagonal O j (w i) (q i) *
      vacuumPlanarSectionJet P (w i) (q i) ≠ 0) :
    let C i := vacuumPlanarSectionDiagonal O j (w i) (q i)
    let A i := vacuumPlanarSectionJet P (w i) (q i)
    let slow := firstStepGaussianLinearGeneratorMap B W
    let effective := fast + Matrix.of (fun i k => ∑ l,
      B i l * physicalTorusUVLocalCorrection P O j (w l) (q l) * W k l)
    gaussianCovarianceFunctional (Matrix.diagonal C)
        (finiteVolumeShellMoment fast LinearMap.id slow Z * bilinearExp m (Matrix.diagonal A)) =
      (∏ i, (1 + C i * A i)) * gaussianCovarianceFunctional effective Z := by
  classical
  intro C A slow effective
  rw [physicalTorusAbsorb_fullDiagonal_of_ne_zero C A hfactor]
  congr 1
  let K := Matrix.diagonal fun i => C i / (1 + C i * A i)
  have h := physicalTorusLiftedSiteVacuum_eq_add_covariance fast K slow LinearMap.id
    B W (LinearMap.id_comp slow) Z
  dsimp only at h
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply] at h
  have hK : (Matrix.of fun i k => ∑ l, ∑ b, B i l * K l b * W k b) =
      Matrix.of (fun i k => ∑ l, B i l *
        physicalTorusUVLocalCorrection P O j (w l) (q l) * W k l) := by
    ext i k
    simp only [K, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_eq_single l]
    · rw [Matrix.diagonal_apply_eq, vacuumPlanarSectionDiagonal_absorb]
    · intro b _ hbl
      rw [Matrix.diagonal_apply_ne _ (Ne.symm hbl), mul_zero, zero_mul]
    · simp
  exact h.trans (congrArg (fun M => gaussianCovarianceFunctional (fast + M) Z) hK)

/-- The centered shell logarithm on the same finite sourced insertion
equals the difference of the two centered absorbed site logarithms.
The source-independent determinant at each cutoff cancels in the
corresponding based logarithm. -/
theorem vacuumPlanarSection_basedLog_eq_absorbed_of_nonzero
    {X : Type*} [TopologicalSpace X] (x₀ : X) {n m : ℕ}
    (P : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData)
    (w : Fin m → Fin 2) (q : Fin m → ℝ × ℝ)
    (fast : Matrix (Fin n) (Fin n) ℂ) (B W : Fin n → Fin m → ℂ)
    (Z : X → Algebra n) (hZ : ∀ᶠ x in 𝓝 x₀, GrassmannEven (Z x))
    (hfactor : ∀ j i, 1 + vacuumPlanarSectionDiagonal O j (w i) (q i) *
      vacuumPlanarSectionJet P (w i) (q i) ≠ 0) :
    let C (j : Fin 2) := Matrix.diagonal (fun i => vacuumPlanarSectionDiagonal O j (w i) (q i))
    let H := Matrix.diagonal (fun i => adaptedInfraredShellMultiplier
      (physicalNativeShellChart (movingNativeChart O)) 0 (w i) (q i))
    let J := bilinearExp m (Matrix.diagonal fun i => vacuumPlanarSectionJet P (w i) (q i))
    let Y x := finiteVolumeShellMoment fast LinearMap.id (firstStepGaussianLinearGeneratorMap B W)
      (Z x) * J
    let V x := finiteVolumeShellMoment (C 0) LinearMap.id LinearMap.id (Y x)
    let ratio x := gaussianCovarianceFunctional H
      (IsNilpotent.exp (finiteVolumeConnectedInteraction ((grassmannScalarPart m (V x))⁻¹ • V x)))
    let site (j : Fin 2) (x : X) := gaussianCovarianceFunctional
      (fast + Matrix.of (fun i k => ∑ l,
        B i l * physicalTorusUVLocalCorrection P O j (w l) (q l) * W k l)) (Z x)
    (∀ j, ContinuousAt (site j) x₀) → (∀ j, site j x₀ ≠ 0) →
    (fun x => Complex.log (ratio x / ratio x₀)) =ᶠ[𝓝 x₀]
      fun x => Complex.log (site 1 x / site 1 x₀) - Complex.log (site 0 x / site 0 x₀) := by
  intro C H J Y V ratio site hcont hnz
  have hCH : C 0 + H = C 1 := by
    dsimp only [C, H]
    rw [Matrix.diagonal_add]
    congr 1
    funext i
    exact vacuumPlanarSectionDiagonal_zero_add_firstShell O (w i) (q i)
  let a (j : Fin 2) := ∏ i, (1 + vacuumPlanarSectionDiagonal O j (w i) (q i) *
    vacuumPlanarSectionJet P (w i) (q i))
  have ha (j : Fin 2) : a j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hfactor j i)
  have hY (j : Fin 2) (x : X) :
      gaussianCovarianceFunctional (C j) (Y x) = a j * site j x :=
    vacuumPlanarSection_windowMoment_eq_absorbed P O w q fast B W (Z x) j (hfactor j)
  have hc (j : Fin 2) : ContinuousAt (fun x => gaussianCovarianceFunctional (C j) (Y x)) x₀ := by
    simp_rw [hY]
    exact (hcont j).const_mul _
  have hzero (j : Fin 2) : gaussianCovarianceFunctional (C j) (Y x₀) ≠ 0 :=
    (hY j x₀).trans_ne (mul_ne_zero (ha j) (hnz j))
  have hJ : GrassmannEven J := quadraticExp_even _
  have hc₁ : ContinuousAt (fun x => gaussianCovarianceFunctional (C 0 + H) (Y x)) x₀ := by
    rw [hCH]
    exact hc 1
  have hn₁ : gaussianCovarianceFunctional (C 0 + H) (Y x₀) ≠ 0 := by
    rw [hCH]
    exact hzero 1
  have h := vacuumCutoffIncrement_basedLog_eq_windowBasedLogs_of_nonzero x₀ fast
    (firstStepGaussianLinearGeneratorMap B W) (C 0) H Z J hZ hJ (hc 0) hc₁
    (hzero 0) hn₁
  change (fun x => Complex.log (ratio x / ratio x₀)) =ᶠ[𝓝 x₀] _ at h
  filter_upwards [h] with x hx
  rw [hx]
  change Complex.log (gaussianCovarianceFunctional (C 0 + H) (Y x) /
      gaussianCovarianceFunctional (C 0 + H) (Y x₀)) -
      Complex.log (gaussianCovarianceFunctional (C 0) (Y x) /
        gaussianCovarianceFunctional (C 0) (Y x₀)) = _
  rw [hCH, hY 1 x, hY 1 x₀, hY 0 x, hY 0 x₀,
    mul_div_mul_left _ _ (ha 1), mul_div_mul_left _ _ (ha 0)]

/-- At a fixed finite original endpoint window, the two absorbed
moments converge against every fixed insertion in the site algebra. -/
theorem vacuumPlanarSection_windowMoment_tendsto_of_chartBounds
    {n : ℕ} (F : DressedDispersionSourceFastFamily) (z : DressedSourceParameter F.s₀.val F.bStar)
    (O : AdaptedInfraredCutoffData)
    (hsP : (sourceFastSetup F z).s0 = O.shell.dStar)
    (hparam : physicalChartParameterNorm (sourceFastSetup F z).y ≤ O.shell.dStar.val)
    (I E : ℝ) (hI : 0 < I) (hE : 0 ≤ E)
    (hmap : ‖O.A.symm.toContinuousLinearMap‖ ≤ I)
    (hderiv : ∀ q, ‖iteratedFDeriv ℝ 2 O.shell.D q‖ ≤ E)
    (hcapD : E * (2 * I)^2 * O.shell.dStar.val ≤ 1/8)
    (hcapJ : (1 + 4 * I) * O.shell.dStar.val ≤ 1/16)
    (j : Fin 2) (site : Fin n → HexCoord) (Z : Algebra n) :
    let R := I * (2 * O.shell.dStar.val)
    let C (h : ℝ) : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumPlanarSectionRow F z O R h j (site a - site b)
    let D : Matrix (Fin n) (Fin n) ℂ := fun a b =>
      physicalVacuumNativeLatticeRow F z O j (site a - site b)
    Tendsto (fun h => gaussianCovarianceFunctional (C h) Z) (𝓝[>] 0)
      (𝓝 (gaussianCovarianceFunctional D Z)) := by
  intro R C D
  exact firstBulkGaussian_tendsto_of_covariance C D (fun a b =>
    physicalVacuumPlanarSectionRow_tendsto_of_chartBounds F z O hsP hparam I E hI hE
      hmap hderiv hcapD hcapJ j (site a - site b)) Z

end TiltedIsing.Impl.RG.Packet3

