-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3KineticOnsiteMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ReceivingNativeLine
public import TiltedIsing.Impl.RG.FirstSourcesRepeatedLogarithm
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3MaskedDatumJoin
import Mathlib.Tactic

/-! # The source-free kinetic row after the signed on-site regrouping -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- Both legs use their original jet orders and the periodic gauge, so
a common translation preserves a native quotient covariance entry. -/
theorem physicalT3_quotientShellPairing_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ)
    (b w : JetLeg) (x y t : Q[T]) :
    quotientShellPairing G A V k (b, x + t) (w, y + t) =
      quotientShellPairing G A V k (b, x) (w, y) := by
  simp only [quotientShellPairing, finiteVolumeBBFSiteLeg, finiteVolumeBBFGridPairing,
    add_sub_add_right_eq_sub]
  rfl

private theorem gaussian_pair {n : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    gaussianCovarianceFunctional C (pair i j) = C i j := by
  simpa [Matrix.det_fin_one] using
    gaussianCovarianceFunctional_pairWord C (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)

private theorem gaussian_onsitePair_eq_pairing {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (V : JetKernel A.shell.p) (k : ℕ) (f : Fin 2) (m : JetMultiIndex) (x : Q[T]) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let b := ((jetBlackLabel f, JetMultiIndex.zero), x)
    let w := ((jetWhiteLabel f, m), x)
    gaussianCovarianceFunctional C
      (ExteriorAlgebra.ι ℂ (physicalT3SiteGenerator G A b) *
        ExteriorAlgebra.ι ℂ (physicalT3SiteGenerator G A w)) =
      quotientShellPairing G A V k b w := by
  intro C b w
  let D := physicalNativeShellChart A
  let τ := G.flavorTwist D
  let sites := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ[T])
  let B j := finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] b) (G.grid j)
  let W j := finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] w) (G.grid j)
  let L := firstStepGaussianLinearGeneratorMap
    (fun i j => finiteVolumeBBFGridBlack Γ[T] τ (sites.symm i) (G.grid j))
    (fun i j => finiteVolumeBBFGridWhite Γ[T] τ (sites.symm i) (G.grid j))
  have hb : physicalT3SiteGenerator G A b = ∑ j, B j • blackVector j := by
    rw [show physicalT3SiteGenerator G A b = L (blackVector (sites (finiteVolumeBBFSiteLeg Γ[T] b))) from by
      simpa [L, b, physicalT3SiteGenerator, τ, D, jetBlackLabel] using
        (finiteVolumeBBFSiteField_eq_fourierGenerator Γ[T] τ G.grid sites.symm b).symm]
    simp [L, B]
  have hw : physicalT3SiteGenerator G A w = ∑ j, W j • whiteVector j := by
    rw [show physicalT3SiteGenerator G A w = L (whiteVector (sites (finiteVolumeBBFSiteLeg Γ[T] w))) from by
      simpa [L, w, physicalT3SiteGenerator, τ, D, jetWhiteLabel] using
        (finiteVolumeBBFSiteField_eq_fourierGenerator Γ[T] τ G.grid sites.symm w).symm]
    simp [L, W]
  rw [← gaussianSitePairing_eq_quotientShellPairing G A V k, hb, hw]
  change _ = ∑ i, ∑ j, B i * C i j * W j
  simp only [map_sum, map_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change W j * (B i * gaussianCovarianceFunctional C (pair i j)) = B i * C i j * W j
  rw [gaussian_pair]
  ring

/-- After the exact signed change to on-site derivative fields, the
source-free kinetic term at formal arity one is the sum of its pinned
local contractions, with one common translation restored. -/
theorem physicalT3_kineticUnary_eq_card_mul_onsite
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ) :
    let C := physicalTorusGridMatrix G A k (PhysicalT2BulkHistory.state A V k).1
    let K := ∑ j, preparedKineticDiagonal G A V k j • pair j j
    let value (f b : Fin 2) := physicalT3KineticOnsiteCoefficient A V k f b *
      quotientShellPairing G A V k ((jetBlackLabel f, JetMultiIndex.zero), 0)
        ((jetWhiteLabel f, JetMultiIndex.unit b), 0)
    firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) K) 1 =
      (Fintype.card Q[T] : ℂ) * ∑ f, ∑ b, value f b := by
  intro C K value
  have horder : firstSourceOrdinaryLogCoefficient
      (firstSourceExternalMomentSeries (gaussianCovarianceFunctional C) K) 1 =
      gaussianCovarianceFunctional C K := by
    have hset : (Finset.range (1 + 1)).erase 0 = ({1} : Finset ℕ) := by decide
    simp [firstSourceOrdinaryLogCoefficient, hset, firstSourceExternalMomentSeries,
      PowerSeries.coeff_one]
  rw [horder]
  rw [show K = _ from physicalT3_preparedKinetic_eq_onsiteSum G A V k]
  have h (f b : Fin 2) (x : Q[T]) :
      quotientShellPairing G A V k ((jetBlackLabel f, JetMultiIndex.zero), x)
        ((jetWhiteLabel f, JetMultiIndex.unit b), x) =
      quotientShellPairing G A V k ((jetBlackLabel f, JetMultiIndex.zero), 0)
        ((jetWhiteLabel f, JetMultiIndex.unit b), 0) := by
    simpa only [zero_add] using physicalT3_quotientShellPairing_translate G A V k
      (jetBlackLabel f, JetMultiIndex.zero) (jetWhiteLabel f, JetMultiIndex.unit b) 0 0 x
  simp only [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro f _
  apply Finset.sum_congr rfl
  intro b _
  let u (x : Q[T]) := ExteriorAlgebra.ι ℂ
      (physicalT3SiteGenerator G A ((jetBlackLabel f, JetMultiIndex.zero), x)) *
    ExteriorAlgebra.ι ℂ (physicalT3SiteGenerator G A ((jetWhiteLabel f, JetMultiIndex.unit b), x))
  let g := quotientShellPairing G A V k ((jetBlackLabel f, JetMultiIndex.zero), 0)
      ((jetWhiteLabel f, JetMultiIndex.unit b), 0)
  have hsum : gaussianCovarianceFunctional C (∑ x, u x) = ∑ _x : Q[T], g := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro x _
    exact (gaussian_onsitePair_eq_pairing G A V k f (JetMultiIndex.unit b) x).trans (h f b x)
  change gaussianCovarianceFunctional C (physicalT3KineticOnsiteCoefficient A V k f b •
    ∑ x, u x) = (Fintype.card Q[T] : ℂ) * (physicalT3KineticOnsiteCoefficient A V k f b * g)
  rw [map_smul, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
  ring

/-- For the native arity-one kinetic row, the single derivative pays
the shell line denominator. The pin gives a bound by the prescribed
local slope coefficients and the physical shell constant. -/
theorem physicalT3_kineticUnary_onsiteMass_le_of_shellBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ) (κ c₁ cΓ : ℝ)
    (hc₁ : 0 ≤ c₁) (hκ : 0 ≤ κ)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart A) k < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
      (criticalComplexShells (physicalNativeShellChart A)
        (physicalShellRatio (PhysicalT2BulkHistory.state A V k).1) false k)) :
    let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
    (∑ f : Fin 2, ∑ b : Fin 2, ‖physicalT3KineticOnsiteCoefficient A V k f b *
      quotientShellPairing G A V k ((jetBlackLabel f, JetMultiIndex.zero), 0)
        ((jetWhiteLabel f, JetMultiIndex.unit b), 0)‖) ≤
      c₁ * (2 * (‖(1 + z)⁻¹‖ * ‖z‖) * ∑ f : Fin 2, ‖A.shell.differential f‖) := by
  intro z
  let s := infraredScale (physicalNativeShellChart A).shell k
  have hs : s ≠ 0 := ne_of_gt
    (div_pos (physicalNativeShellChart A).shell.dStar.property (by positivity))
  have hp (f b : Fin 2) :
      ‖quotientShellPairing G A V k ((jetBlackLabel f, JetMultiIndex.zero), 0)
        ((jetWhiteLabel f, JetMultiIndex.unit b), 0)‖ ≤ c₁ := by
    let h := (PhysicalT2BulkHistory.state A V k).1
    let bleg := (jetBlackLabel f, JetMultiIndex.zero)
    let wleg := (jetWhiteLabel f, JetMultiIndex.unit b)
    let g := physicalTorusPairing Γ[T] (G.flavorTwist A) A k h
    let mass (d : Q[T]) := ‖g (bleg, d) (wleg, 0)‖ *
      Real.exp (κ * Real.sqrt (s * finiteVolumeJetDistance Γ[T] d))
    have H := physicalT3_mixedReceiving_lineMass_le_of_shellBounds G A k h z κ c₁ cΓ
      hc₁ hm hg bleg wleg false false 0
    have hb : (∑ d, mass d) ≤ c₁ := by
      have horder : JetMultiIndex.zero.order + (JetMultiIndex.unit b).order = 1 := by
        fin_cases b <;> rfl
      simp only [bleg, wleg, horder, Bool.false_eq_true, ite_false, one_mul, norm_one,
        add_zero, pow_one] at H
      exact H.trans_eq (mul_div_cancel_right₀ c₁ hs)
    have hcov := physicalT3_quotientShellPairing_eq_physicalPairing G A V k
      (f, JetMultiIndex.zero, 0) (f, JetMultiIndex.unit b, 0)
    rw [hcov]
    change ‖g (bleg, 0) (wleg, 0)‖ ≤ c₁
    calc
      _ ≤ mass 0 := le_mul_of_one_le_right (norm_nonneg _)
        (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
      _ ≤ ∑ d, mass d := Finset.single_le_sum
        (fun d _ => (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le : 0 ≤ mass d)) (Finset.mem_univ 0)
      _ ≤ _ := hb
  calc
    _ ≤ ∑ f : Fin 2, ∑ b : Fin 2, c₁ * ‖physicalT3KineticOnsiteCoefficient A V k f b‖ := by
      apply Finset.sum_le_sum
      intro f _
      apply Finset.sum_le_sum
      intro b _
      rw [norm_mul, mul_comm c₁]
      exact mul_le_mul_of_nonneg_left (hp f b) (norm_nonneg _)
    _ ≤ _ := by
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (physicalT3_kineticOnsite_pinnedMass_le A V k) hc₁

/-- A common running ratio cap and a common differential bound make
the pinned kinetic contribution uniform in the torus and shell. -/
theorem physicalT3_kineticUnary_onsiteMass_le_of_caps
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (k : ℕ)
    (κ c₁ cΓ η L : ℝ) (hc₁ : 0 ≤ c₁) (hκ : 0 ≤ κ) (hη : η < 1)
    (hL : (∑ f : Fin 2, ‖A.shell.differential f‖) ≤ L)
    (hz : ‖KernelChart.z (PhysicalT2BulkHistory.state A V k).1‖ ≤ η)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart A) k < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart A) k κ c₁ cΓ
      (criticalComplexShells (physicalNativeShellChart A)
        (physicalShellRatio (PhysicalT2BulkHistory.state A V k).1) false k)) :
    (∑ f : Fin 2, ∑ b : Fin 2, ‖physicalT3KineticOnsiteCoefficient A V k f b *
      quotientShellPairing G A V k ((jetBlackLabel f, JetMultiIndex.zero), 0)
        ((jetWhiteLabel f, JetMultiIndex.unit b), 0)‖) ≤
      2 * c₁ * η / (1 - η) * L := by
  let z := KernelChart.z (PhysicalT2BulkHistory.state A V k).1
  have hlower : 1 - η ≤ ‖1 + z‖ := by
    have h := norm_sub_le (1 + z) z
    simp only [add_sub_cancel_right, norm_one] at h
    exact sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl hz))
  have hinv : ‖(1 + z)⁻¹‖ ≤ (1 - η)⁻¹ := by
    rw [norm_inv]
    exact inv_anti₀ (sub_pos.mpr hη) hlower
  have hη₀ : 0 ≤ η := (norm_nonneg z).trans hz
  have hprod : ‖(1 + z)⁻¹‖ * ‖z‖ ≤ (1 - η)⁻¹ * η :=
    mul_le_mul hinv hz (norm_nonneg _) (inv_nonneg.mpr (sub_pos.mpr hη).le)
  refine (physicalT3_kineticUnary_onsiteMass_le_of_shellBounds G A V k κ c₁ cΓ
    hc₁ hκ hm hg).trans ?_
  calc
    _ ≤ c₁ * (2 * ((1 - η)⁻¹ * η) * L) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_left hprod (by norm_num)) hL
          (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) hc₁
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3

