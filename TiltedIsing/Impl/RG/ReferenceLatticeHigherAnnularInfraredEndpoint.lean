-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTerminalShellSplit
import TiltedIsing.Impl.RG.ReferenceLatticeMomentumBounds
import TiltedIsing.Impl.RG.ReferenceLatticeShellTelescope
import Mathlib.Tactic

/-! # The finite infrared endpoint of the adapted annular shell sum -/

public section

open scoped FourierTransform SchwartzMap Topology

namespace TiltedIsing.Impl.RG

open Grassmann

/-- For a compact family of shapes the admissible profiles have a common
inactive region in the scaled variable (a 2^H). -/
theorem referenceLatticeScalePropagator_compact_eq_zero_belowGap
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ c > (0 : ℝ), ∀ S ∈ K, ∀ a : ℝ, 0 < a → ∀ H : ℤ,
      a * (2 : ℝ) ^ H ≤ c → ∀ (χ : ReferenceLatticeProfile) (ω : Bool) (k : ℤ × ℤ),
        referenceLatticeScalePropagator χ (referenceLatticeModeMomentum (a • S)) H ω k = 0 := by
  obtain ⟨d, hd, hgap⟩ := referenceLattice_compact_dilated_momentum_gap K hK hdet
  refine ⟨d / 2, half_pos hd, ?_⟩
  intro S hS a ha H hH χ ω k
  let q := referenceLatticeModeMomentum (a • S) k
  have hq : 2 * (2 : ℝ) ^ H ≤ momentumNorm q := by
    refine LE.le.trans ?_ (hgap S hS a ha k)
    apply (le_div_iff₀ ha).2
    nlinarith [hH]
  have hcut : referenceLatticeScaleCutoff χ (referenceLatticeModeMomentum (a • S)) H k = 0 := by
    unfold referenceLatticeScaleCutoff
    apply χ.chi_zero
    change 2 ≤ momentumNorm ((2 : ℝ) ^ (-H) * q.1, (2 : ℝ) ^ (-H) * q.2)
    rw [momentumNorm_scale q _ (by positivity), zpow_neg, inv_mul_eq_div]
    exact (le_div_iff₀ (zpow_pos (by norm_num) _)).2 hq
  simp [referenceLatticeScalePropagator, hcut]

/-- At a fixed period and below the momentum gap, the normalized annular
pairing is exactly the finite sum of connected scalar shell increments and
its zero-covariance initial value. The infrared endpoint can be chosen
independently of the ultraviolet cutoff, sources and coupling. -/
theorem referenceLatticeHigherAnnularCutoff_eq_shellIncrements_belowGap
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ S ∈ K, S.det ≠ 0) :
    ∃ c > (0 : ℝ), ∀ S ∈ K, ∀ a : ℝ, 0 < a → ∀ H : ℤ,
      a * (2 : ℝ) ^ H ≤ c → ∀ N : ℕ, H ≤ (N : ℤ) →
      let B := a • S
      ∀ (hB : B.det ≠ 0) (χ : ReferenceLatticeProfile) (P : GMT20WardTorusParameters)
        {m : ℕ} (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ))
        (hcompact : ∀ i ω, HasCompactSupport (𝓕 (J i ω : ReferenceSamplingPlane → ℂ)))
        (g : ℂ),
        let D := referenceLatticeDatum χ B hB N
        let v p := P.adaptedPotentialFourier (referenceLatticePeriodicMomentum B p)
        let sources i := referenceLatticeAnnularSource B hB (J i) (hcompact i)
        let Y A := IsNilpotent.exp (referenceLatticeCarrierInteraction D g v) *
          referenceLatticeCarrierHigherSourceProduct D sources A
        let W (t : ℕ) A := gaussianCovarianceFunctional
          (referenceLatticeCarrierDiagonalCovariance D (fun ω k => ∑ i ∈ Finset.range t,
            referenceLatticeShellPropagator χ (referenceLatticeModeMomentum B)
              ((N : ℤ) - (i : ℤ)) ω k)) (Y A)
        let u t := referenceTorus_terminalCoefficient (W t) (W t ∅)
        referenceLatticeHigherAnnularCutoff P χ B hB J hcompact N g =
          u 0 + ∑ t ∈ Finset.range (((N : ℤ) - H).toNat), (u (t + 1) - u t) := by
  obtain ⟨c, hc, hgap⟩ := referenceLatticeScalePropagator_compact_eq_zero_belowGap K hK hdet
  refine ⟨c, hc, ?_⟩
  intro S hS a ha H hH N hN B hB χ P m J hcompact g D v sources Y W u
  let M := ((N : ℤ) - H).toNat
  let q := referenceLatticeModeMomentum B
  let band (t : ℕ) ω k := ∑ i ∈ Finset.range t,
    referenceLatticeShellPropagator χ q ((N : ℤ) - (i : ℤ)) ω k
  have hband (ω : Bool) (k : ℤ × ℤ) :
      band M ω k = referenceLatticeScalePropagator χ q (N : ℤ) ω k := by
    have hrev : band M ω k = ∑ i ∈ Finset.range M,
        referenceLatticeShellPropagator χ q (H + 1 + (i : ℤ)) ω k := by
      dsimp only [band]
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl
      intro i hi
      congr 1
      have hi' := Finset.mem_range.mp hi
      dsimp only [M] at *
      omega
    have htop : H + 1 + (M : ℤ) - 1 = (N : ℤ) := by dsimp only [M]; omega
    rw [hrev, referenceLatticeShellPropagator_sum_eq_sub_scalePropagator, htop,
      add_sub_cancel_right, hgap S hS a ha H hH χ ω k, sub_zero]
  have hC : referenceLatticeCarrierDiagonalCovariance D (band M) =
      referenceLatticeCarrierFullCovariance D := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [referenceLatticeCarrierDiagonalCovariance, referenceLatticeCarrierFullCovariance,
        Matrix.diagonal_apply_eq, hband]
      exact congrArg (D.volume * ·) (referenceLatticeTorusScalePropagator_natCast χ B hB N _ _)
    · simp [referenceLatticeCarrierDiagonalCovariance, referenceLatticeCarrierFullCovariance, hij]
  have hW A : W M A = (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D sources A)).eval g := by
    rw [referenceLatticeCarrierInsertionPolynomial_eval, referenceLatticeCarrierWardInsertion,
      grassmannExp_eq_nilpotent_exp]
    change gaussianCovarianceFunctional (referenceLatticeCarrierDiagonalCovariance D (band M))
      (Y A) = _
    rw [hC, ← referenceLatticeCarrierFullKernel_inv_transpose,
      gaussianCovarianceFunctional_eq_gaussianExpectation, gaussianExpectationLinearMap_apply]
  change referenceLatticeHigherAnnularCutoff P χ B hB J hcompact N g =
    u 0 + ∑ t ∈ Finset.range M, (u (t + 1) - u t)
  rw [Finset.sum_range_sub u, add_sub_cancel]
  change referenceLatticeHigherAnnularCutoff P χ B hB J hcompact N g =
    referenceTorus_terminalCoefficient (W M) (W M ∅)
  have heq : W M = fun A => (referenceLatticeCarrierInsertionPolynomial D v
      (referenceLatticeCarrierHigherSourceProduct D sources A)).eval g := funext hW
  rw [heq]
  rfl

/-! ### Statement

The inactive region is common after scaling by the linear period size.
At fixed adapted periods below this region's endpoint, the actual finite
cutoff and all annular tests share one terminal shell. The sum uses the
connected moment, including the vacuum at each step. This gives finite
infrared termination for the adapted shell sum used in the comparison.
-/

end TiltedIsing.Impl.RG
