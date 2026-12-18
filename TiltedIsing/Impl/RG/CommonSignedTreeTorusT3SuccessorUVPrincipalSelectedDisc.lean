-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalCovarianceSupport
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionNativeForestTaylor
import Mathlib.Tactic

/-! # Selected-line mass at a complex compensator value -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The principal selected-support mass on the common native forest is
uniform in the finite jet order. Spend one geometric reserve on the
section correction and include the bare term once. -/
theorem uvPrincipalCovarianceJet_support_le_of_factorMass
    {T : RGTorusShape} {d m : ℕ} (twist : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (ho : ∀ x, (o x : X[T]) = x) (loc : HexVertex → Fin d)
    (pos : Fin m → Pt) (fast : Matrix (Fin d) (Fin d) ℂ)
    (B W : Fin d → Fin m → ℂ) (C J : Matrix (Fin m) (Fin m) ℂ)
    {a f b g q w R : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ f) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hq : 0 ≤ q) (hw : 0 ≤ w) (hR : 0 ≤ R) (hsmall : R*q < 1)
    (t : ℂ) (ht : ‖t‖ ≤ R) (n : ℕ) :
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
    let A (k : ℕ) := Matrix.of fun i j => (if k = 0 then fast i j else 0) +
      ∑ p, ∑ l, B i p * (C * N^k) p l * W j l
    let D := Matrix.of fun i j => (uvCompensatorJet n (fun k =>
      physicalT3MatchedSiteCovariance twist o loc (A k) i j)).eval t
    ∀ root : QuotientHexVertex (rgPeriodLattice T.basis),
      (∑' v, vacuumTorusSelectedSupportLine T a D root v) ≤
        ENNReal.ofReal (4 * (f + b*g*w*(1-R*q)⁻¹)) := by
  intro x left right N mass hfr hfc hBr hBc hCr hCc hNr hNc hWr hWc A D root
  let S := Finset.range (n+1)
  let coeff k := physicalT3MatchedSiteCovariance twist o loc (A k)
  have hcoeff (k : ℕ) :
      (∑' v, vacuumTorusSelectedSupportLine T a (coeff k) root v) ≤
        ENNReal.ofReal (4 * ((if k = 0 then f else 0) + b*g*w*q^k)) :=
    uvPrincipalCovarianceCoeff_support_le_of_factorMass twist o ho loc pos fast B W C J
      ha hf hb hg hq hw hfr hfc hBr hBc hCr hCc hNr hNc hWr hWc k root
  have hline (x y : X[T]) :
      vacuumTorusSelectedLineMass T a D x y ≤
        ∑ k ∈ S, ‖t‖^k * vacuumTorusSelectedLineMass T a (coeff k) x y := by
    let d := torusFirstStepModeCoordinates x.out - torusFirstStepModeCoordinates y.out
    let W := firstIntegrationSpatialWeight a (d + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val)
    let i := (rgBerezinCoordinateIndex T).symm x
    let j := (rgBerezinCoordinateIndex T).symm y
    change W * ‖D i j‖ ≤ ∑ k ∈ S, ‖t‖^k * (W * ‖coeff k i j‖)
    have hW : 0 ≤ W := Real.exp_nonneg _
    have hentry : D i j = ∑ k ∈ S, t^k * coeff k i j := by
      simp only [D, S, Matrix.of_apply, uvCompensatorJet, Polynomial.eval_finsetSum,
        Polynomial.eval_monomial, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact mul_comm _ _
    rw [hentry]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hW).trans_eq ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [norm_mul, norm_pow]
    ring
  have hnonneg (k : ℕ) (x y : X[T]) : 0 ≤ vacuumTorusSelectedLineMass T a (coeff k) x y :=
    mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hsupport (v : QuotientHexVertex (rgPeriodLattice T.basis)) :
      vacuumTorusSelectedSupportLine T a D root v ≤
        ∑ k ∈ S, ENNReal.ofReal (‖t‖^k) * vacuumTorusSelectedSupportLine T a (coeff k) root v := by
    unfold vacuumTorusSelectedSupportLine
    refine (ENNReal.ofReal_le_ofReal (add_le_add (hline root.1 v.1) (hline v.1 root.1))).trans_eq ?_
    rw [← Finset.sum_add_distrib, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_add, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
    · exact fun k _ => add_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnonneg k _ _))
        (mul_nonneg (pow_nonneg (norm_nonneg _) _) (hnonneg k _ _))
  have hscalar :
      (∑ k ∈ S, ‖t‖^k * (4 * ((if k = 0 then f else 0) + b*g*w*q^k))) ≤
        4 * (f + b*g*w*(1-R*q)⁻¹) := by
    have hzero : (∑ k ∈ S, ‖t‖^k * (if k = 0 then f else 0)) = f := by
      simp [S, mul_ite]
    have hgeo : (∑ k ∈ S, (‖t‖*q)^k) ≤ (1-R*q)⁻¹ := by
      calc
        _ ≤ ∑ k ∈ S, (R*q)^k := Finset.sum_le_sum fun k _ =>
          pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) hq) (mul_le_mul_of_nonneg_right ht hq) _
        _ ≤ _ := by
          rw [← tsum_geometric_of_lt_one (mul_nonneg hR hq) hsmall]
          exact (summable_geometric_of_lt_one (mul_nonneg hR hq) hsmall).sum_le_tsum S
            (fun k _ => pow_nonneg (mul_nonneg hR hq) k)
    calc
      _ = 4 * ((∑ k ∈ S, ‖t‖^k * (if k = 0 then f else 0)) +
          (b*g*w) * ∑ k ∈ S, (‖t‖*q)^k) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, mul_pow]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      _ ≤ _ := by
        rw [hzero]
        exact mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hgeo (mul_nonneg (mul_nonneg hb hg) hw)))
          (by norm_num)
  calc
    _ ≤ ∑' v, ∑ k ∈ S, ENNReal.ofReal (‖t‖^k) * vacuumTorusSelectedSupportLine T a (coeff k) root v :=
      ENNReal.tsum_le_tsum hsupport
    _ = ∑ k ∈ S, ENNReal.ofReal (‖t‖^k) * ∑' v, vacuumTorusSelectedSupportLine T a (coeff k) root v := by
      simp only [tsum_fintype, Finset.mul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ k ∈ S, ENNReal.ofReal (‖t‖^k * (4 * ((if k = 0 then f else 0) + b*g*w*q^k))) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
      exact mul_le_mul' le_rfl (hcoeff k)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · exact ENNReal.ofReal_le_ofReal hscalar
      · exact fun k _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (mul_nonneg (by norm_num)
          (add_nonneg (by split_ifs <;> first | exact hf | exact le_rfl)
            (mul_nonneg (mul_nonneg (mul_nonneg hb hg) hw) (pow_nonneg hq k))))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

