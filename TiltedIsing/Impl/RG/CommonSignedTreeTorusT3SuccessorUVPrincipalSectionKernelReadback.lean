-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalSectionCircleReadback

/-! # Evaluating the section covariance jet as a finite kernel -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Matrix Lozenge Transfer Weak51

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The polynomial section covariance evaluates to the finite geometric
kernel used by the section Gram bound. -/
theorem uvPrincipalSectionJet_eval_eq_finiteKernel
    {T : RGTorusShape} {n m : ℕ}
    (y : Fin 3 → ℂ) (o : X[T] → HexCoord)
    (loc : HexVertex → Fin n) (fast : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin m) ℂ) (C M : Matrix (Fin m) (Fin m) ℂ)
    (W : Matrix (Fin m) (Fin n) ℂ) (N : ℕ) (z : ℂ) :
    let coeff q := Matrix.of fun a b =>
      (if q = 0 then fast a b else 0) +
        ∑ d, ∑ f, B a d * (C * (-(M.transpose * C))^q) d f * W f b
    let CP i j := uvCompensatorJet N fun q =>
      physicalT3MatchedSiteCovariance y o loc (coeff q) i j
    let jet : Matrix (Fin m) (Fin m) ℂ :=
      ∑ r ∈ Finset.range (N+1), z^r • (-(M.transpose*C))^r
    ∀ i j, (CP i j).eval z =
      physicalT3MatchedSiteCovariance y o loc
        (fast + B * (C * jet) * W) i j := by
  classical
  intro coeff CP jet i j
  rw [uvPrincipalSectionJet_entry_eval_eq_sum y o loc fast B C M W N z i j]
  simp only [physicalT3MatchedSiteCovariance]
  let A : Matrix (Fin m) (Fin m) ℂ := -(M.transpose * C)
  have hprod (q : ℕ) (a b : Fin n) :
      (B * (C * A^q) * W) a b =
        ∑ d, ∑ f, B a d * (C * A^q) d f * W f b := by
    simp only [Matrix.mul_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
  have hcoeff (q : ℕ) (a b : Fin n) :
      coeff q a b = (if q = 0 then fast a b else 0) +
        (B * (C * A^q) * W) a b := by
    rw [hprod]
    rfl
  have hsum (a b : Fin n) :
      (∑ q : Fin (N+1), z^q.val * coeff q.val a b) =
        (fast + B * (C * jet) * W) a b := by
    have hzero : (∑ q : Fin (N+1), z^q.val *
        (if q.val = 0 then fast a b else 0)) = fast a b := by simp
    have htail :
        (∑ q : Fin (N+1), z^q.val * (B * (C * A^q.val) * W) a b) =
          (B * (C * jet) * W) a b := by
      have hmatrix :
          (∑ q : Fin (N+1), z^q.val • (B * (C * A^q.val) * W)) =
            B * (C * (∑ q : Fin (N+1), z^q.val • A^q.val)) * W := by
        calc
          _ = ∑ q : Fin (N+1), (B * (C * (z^q.val • A^q.val))) * W := by
                apply Finset.sum_congr rfl
                intro q hq
                simp only [Matrix.mul_smul, Matrix.smul_mul]
          _ = (∑ q : Fin (N+1), B * (C * (z^q.val • A^q.val))) * W := by
                rw [← Matrix.sum_mul]
          _ = (B * (∑ q : Fin (N+1), C * (z^q.val • A^q.val))) * W := by
                congr 1
                rw [← Matrix.mul_sum]
          _ = (B * (C * (∑ q : Fin (N+1), z^q.val • A^q.val))) * W := by
                congr 2
                rw [← Matrix.mul_sum]
      have hjet : (∑ q : Fin (N+1), z^q.val • A^q.val) = jet := by
        dsimp only [jet]
        exact Fin.sum_univ_eq_sum_range (fun r => z^r • A^r) (N+1)
      have hentry := congrArg (fun X : Matrix (Fin n) (Fin n) ℂ => X a b)
        (hmatrix.trans (congrArg (fun X => B * (C * X) * W) hjet))
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, A] using hentry
    calc
      _ = (∑ q : Fin (N+1), z^q.val *
          ((if q.val = 0 then fast a b else 0) +
            (B * (C * A^q.val) * W) a b)) := by
              apply Finset.sum_congr rfl
              intro q hq
              rw [hcoeff]
      _ = (∑ q : Fin (N+1), z^q.val *
          (if q.val = 0 then fast a b else 0)) +
          (∑ q : Fin (N+1), z^q.val *
            (B * (C * A^q.val) * W) a b) := by
            simp_rw [mul_add]
            rw [Finset.sum_add_distrib]
      _ = fast a b + (B * (C * jet) * W) a b := by rw [hzero, htail]
  calc
    _ = ∑ q : Fin (N+1), z^q.val *
        (let u := o (rgBerezinCoordinateIndex T i)
         let v := o (rgBerezinCoordinateIndex T j)
         torusFirstTreesWhiteSiteGauge y u * coeff q.val (loc (whiteVertex u))
           (loc (blackVertex v)) * torusFirstTreesBlackSiteGauge y v) := by
          rfl
    _ = (let u := o (rgBerezinCoordinateIndex T i)
         let v := o (rgBerezinCoordinateIndex T j)
         torusFirstTreesWhiteSiteGauge y u *
           (∑ q : Fin (N+1), z^q.val *
             coeff q.val (loc (whiteVertex u)) (loc (blackVertex v))) *
           torusFirstTreesBlackSiteGauge y v) := by
          let u := o (rgBerezinCoordinateIndex T i)
          let v := o (rgBerezinCoordinateIndex T j)
          change (∑ q : Fin (N+1), z^q.val *
              (torusFirstTreesWhiteSiteGauge y u * coeff q.val
                (loc (whiteVertex u)) (loc (blackVertex v)) *
                torusFirstTreesBlackSiteGauge y v)) =
            torusFirstTreesWhiteSiteGauge y u *
              (∑ q : Fin (N+1), z^q.val * coeff q.val
                (loc (whiteVertex u)) (loc (blackVertex v))) *
              torusFirstTreesBlackSiteGauge y v
          calc
            _ = (∑ q : Fin (N+1), torusFirstTreesWhiteSiteGauge y u *
                (z^q.val * coeff q.val (loc (whiteVertex u)) (loc (blackVertex v)))) *
                torusFirstTreesBlackSiteGauge y v := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro q hq
                  ring
            _ = _ := by
              rw [Finset.mul_sum, Finset.sum_mul]
    _ = physicalT3MatchedSiteCovariance y o loc
        (fast + B * (C * jet) * W) i j := by
          simpa only [physicalT3MatchedSiteCovariance] using
            congrArg (fun x : ℂ =>
              torusFirstTreesWhiteSiteGauge y (o (rgBerezinCoordinateIndex T i)) * x *
                torusFirstTreesBlackSiteGauge y (o (rgBerezinCoordinateIndex T j)))
              (hsum (loc (whiteVertex (o (rgBerezinCoordinateIndex T i))))
                (loc (blackVertex (o (rgBerezinCoordinateIndex T j)))))

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
