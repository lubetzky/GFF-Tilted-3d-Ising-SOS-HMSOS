-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSelectedSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionPowerMass
import Mathlib.Tactic

/-! # Selected-support estimate for the principal covariance coefficients -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The common native forest reads the principal coefficient with the
two original site gauges. At correction order (n), the selected support
line pays the bare fast mass only at order zero, and the dressed section
part pays the product of its two wave, internal covariance and insertion
budgets. The sum runs over original native support vertices. -/
theorem uvPrincipalCovarianceCoeff_support_le_of_factorMass
    {T : RGTorusShape} {d m : ℕ} (twist : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (ho : ∀ x, (o x : X[T]) = x) (loc : HexVertex → Fin d)
    (pos : Fin m → Pt) (fast : Matrix (Fin d) (Fin d) ℂ)
    (B W : Fin d → Fin m → ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    {a f b g q w : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hq : 0 ≤ q) (hw : 0 ≤ w) :
    let x (u : X[T]) := torusFirstStepModeCoordinates (o u)
    let left (u : X[T]) := loc (whiteVertex (o u))
    let right (v : X[T]) := loc (blackVertex (o v))
    let N := -(J.transpose * C)
    let mass (u v : X[T]) := firstIntegrationSpatialWeight a (x u-x v) * ‖fast (left u) (right v)‖
    (∀ u, (∑ v, mass u v) ≤ f) → (∀ v, (∑ u, mass u v) ≤ f) →
    (∀ u, (∑ i, firstIntegrationSpatialWeight a (x u-pos i) * ‖B (left u) i‖) ≤ b) →
    (∀ i, (∑ u, firstIntegrationSpatialWeight a (x u-pos i) * ‖B (left u) i‖) ≤ b) →
    (∀ i, (∑ j, firstIntegrationSpatialWeight a (pos i-pos j) * ‖C i j‖) ≤ g) →
    (∀ j, (∑ i, firstIntegrationSpatialWeight a (pos i-pos j) * ‖C i j‖) ≤ g) →
    (∀ i, (∑ j, firstIntegrationSpatialWeight a (pos i-pos j) * ‖N i j‖) ≤ q) →
    (∀ j, (∑ i, firstIntegrationSpatialWeight a (pos i-pos j) * ‖N i j‖) ≤ q) →
    (∀ j, (∑ v, firstIntegrationSpatialWeight a (pos j-x v) * ‖W (right v) j‖) ≤ w) →
    (∀ v, (∑ j, firstIntegrationSpatialWeight a (pos j-x v) * ‖W (right v) j‖) ≤ w) →
    ∀ (n : ℕ) (root : QuotientHexVertex (rgPeriodLattice T.basis)),
      let A := Matrix.of fun i j => (if n = 0 then fast i j else 0) +
        ∑ p, ∑ t, B i p * (C * N^n) p t * W j t
      (∑' v, vacuumTorusSelectedSupportLine T a
        (physicalT3MatchedSiteCovariance twist o loc A) root v) ≤
          ENNReal.ofReal (4 * ((if n = 0 then f else 0) + b*g*w*q^n)) := by
  intro x left right N mass hfr hfc hBr hBc hCr hCc hNr hNc hWr hWc n root A
  let L : Matrix X[T] (Fin m) ℂ := Matrix.of fun u i => B (left u) i
  let R : Matrix (Fin m) X[T] ℂ := Matrix.of fun j v => W (right v) j
  let D := L * (C * N^n) * R
  have hD (u v : X[T]) : D u v = ∑ p, ∑ t, B (left u) p * (C * N^n) p t * W (right v) t := by
    simp only [D, Matrix.mul_apply, Finset.sum_mul, Matrix.mul_apply, Matrix.of_apply, L, R]
    exact Finset.sum_comm
  obtain ⟨hdr, hdc⟩ := uvPrincipalSectionPower_mass_le_of_factorMass x pos x L C N R
    ha hb hg hq hw hBr hBc hCr hCc hNr hNc hWr hWc n
  let M := (if n = 0 then f else 0) + b*g*w*q^n
  have hentry (u v : X[T]) :
      firstIntegrationSpatialWeight a (x u-x v) * ‖A (left u) (right v)‖ ≤
        (if n = 0 then mass u v else 0) + firstIntegrationSpatialWeight a (x u-x v) * ‖D u v‖ := by
    have he : A (left u) (right v) = (if n = 0 then fast (left u) (right v) else 0) + D u v := by
      rw [hD]
      rfl
    rw [he]
    have hwgt : 0 ≤ firstIntegrationSpatialWeight a (x u-x v) := Real.exp_nonneg _
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hwgt).trans_eq ?_
    by_cases hn : n = 0
    · simp only [ite_eq_left hn, mass, mul_add]
    · simp only [ite_eq_right hn, norm_zero, zero_add, mul_zero]
  have hrow : (∑ v, firstIntegrationSpatialWeight a (x root.1-x v) *
      ‖A (left root.1) (right v)‖) ≤ M := by
    refine (Finset.sum_le_sum fun v _ => hentry root.1 v).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ (hdr root.1)
    by_cases hn : n = 0
    · simpa only [ite_eq_left hn] using hfr root.1
    · simp only [ite_eq_right hn, Finset.sum_const_zero, le_refl]
  have hcol : (∑ u, firstIntegrationSpatialWeight a (x u-x root.1) *
      ‖A (left u) (right root.1)‖) ≤ M := by
    refine (Finset.sum_le_sum fun u _ => hentry u root.1).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ (hdc root.1)
    by_cases hn : n = 0
    · simpa only [ite_eq_left hn] using hfc root.1
    · simp only [ite_eq_right hn, Finset.sum_const_zero, le_refl]
  exact (uvPrincipalSelectedSupportLine_row_le_of_planeMass twist o ho loc A ha root hrow hcol).trans_eq
    (congrArg ENNReal.ofReal (by dsimp only [M]; ring))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
