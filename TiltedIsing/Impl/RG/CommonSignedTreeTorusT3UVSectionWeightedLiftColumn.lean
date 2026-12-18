-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedOwnerWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPinnedLeg
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedExternal
public import TiltedIsing.Impl.Grassmann.Berezin
import Mathlib.Tactic

/-! # Actual outgoing columns with the rooted spatial weight -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Lozenge Transfer TiltedIsing.Impl.Grassmann

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Z[" T "]" => (ℤ × ℤ) ⧸ Γ[T]

/-- The white outgoing column is controlled by the weighted mass of the actual external profile.
The site-rooted weight factors into the output-site weight and the quotient displacement weight. -/
theorem uvLiftColumnMass_white_weighted_le_of_actualExternalMass
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r a sc c₀ M : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (hExt : firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt sc)
      (torusFirstStepActualExternalQuotientValue (T := T) cut y 0) ≤ M)
    (root : HexCoord) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin (2 * d)) (hout : (out j).2 = true) :
    (∑ i : Fin (Fintype.card X[T]),
      Real.exp (a * Real.sqrt (sc *
        (uvSectionOwnerDist T root (rgBerezinCoordinateIndex T i) + c₀))) *
        ‖(physicalTorusUVSiteLift cut y r out (whiteVector i)) j *
          physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
            (r * Real.sqrt cut.cutoff.d.val) (out j).2‖) ≤
      (Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ)) *
        Real.exp (a * Real.sqrt (sc *
          (uvSectionOwnerDist T root (out j).1 + c₀))) * M := by
  let qout := torusFirstStepModeQuotientEquiv T (out j).1
  let ext (q : Z[T]) := torusFirstStepActualExternalQuotientValue (T := T) cut y 0 q
  let e : Fin (Fintype.card X[T]) ≃ Z[T] :=
    (rgBerezinCoordinateIndex T).trans
      ((torusFirstStepModeQuotientEquiv T).toEquiv.trans (Equiv.subLeft qout))
  let w (i : Fin (Fintype.card X[T])) := Real.exp (a * Real.sqrt (sc *
      (uvSectionOwnerDist T root (rgBerezinCoordinateIndex T i) + c₀)))
  let wout := Real.exp (a * Real.sqrt (sc *
      (uvSectionOwnerDist T root (out j).1 + c₀)))
  let wd (q : Z[T]) := Real.exp ((a * Real.sqrt sc) *
      Real.sqrt (infraredTorusDistance Γ[T] q))
  have hdisp (i : Fin (Fintype.card X[T])) :
      torusFirstStepModeQuotientEquiv T
          (rgBerezinCoordinateIndex T i - (out j).1) = -(e i) := by
    simp [e, qout, map_sub, Equiv.subLeft_apply]
  have hweight (i : Fin (Fintype.card X[T])) : w i ≤ wout * wd (e i) := by
    have h := uvSectionOwner_weight_le_product_displacement T root ha hsc hc₀
      (rgBerezinCoordinateIndex T i) (out j).1
    rw [hdisp i, infraredTorusDistance_neg] at h
    simpa [w, wout, wd] using h
  have hprofile : (∑ q : Z[T], wd q * ‖ext q‖) ≤ M := by
    simpa [firstStepTorusWeightedNorm, wd, ext] using hExt
  have hreindex :
      (∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖) =
        ∑ q : Z[T], w (e.symm q) * ‖ext q‖ :=
    Fintype.sum_equiv e _ _ (fun _ => by simp)
  have hsite : (∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖) ≤
      wout * M := by
    rw [hreindex]
    calc
      (∑ q : Z[T], w (e.symm q) * ‖ext q‖) ≤
          ∑ q : Z[T], wout * (wd q * ‖ext q‖) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hq := hweight (e.symm q)
        calc
          w (e.symm q) * ‖ext q‖ ≤
              (wout * wd (e (e.symm q))) * ‖ext q‖ :=
            mul_le_mul_of_nonneg_right hq (norm_nonneg _)
          _ = wout * (wd q * ‖ext q‖) := by
            simp only [Equiv.apply_symm_apply]
            ring
      _ = wout * ∑ q : Z[T], wd q * ‖ext q‖ := by rw [Finset.mul_sum]
      _ ≤ wout * M := mul_le_mul_of_nonneg_left hprofile (Real.exp_nonneg _)
  have hentry (i : Fin (Fintype.card X[T])) :
      ‖(physicalTorusUVSiteLift cut y r out (whiteVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      (Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ)) * ‖ext (e i)‖ := by
    rw [uvLiftEntry_white_norm cut y hr out _ j, hout]
    rfl
  have hsum :
      (∑ i : Fin (Fintype.card X[T]), w i *
        ‖(physicalTorusUVSiteLift cut y r out (whiteVector i)) j *
          physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
            (r * Real.sqrt cut.cutoff.d.val) (out j).2‖) =
        (Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ)) *
          ∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hentry i]
    ring
  rw [hsum]
  calc
    (Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ)) *
        ∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖ ≤
      (Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ)) * (wout * M) :=
      mul_le_mul_of_nonneg_left hsite (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by ring

/-- The black outgoing column has the corresponding weighted bound. -/
theorem uvLiftColumnMass_black_weighted_le_of_actualExternalMass
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r a sc c₀ M : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (hExt : firstStepTorusWeightedNorm Γ[T] (a * Real.sqrt sc)
      (torusFirstStepActualExternalQuotientValue (T := T) cut y 0) ≤ M)
    (root : HexCoord) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin (2 * d)) (hout : (out j).2 = false) :
    (∑ i : Fin (Fintype.card X[T]),
      Real.exp (a * Real.sqrt (sc *
        (uvSectionOwnerDist T root (rgBerezinCoordinateIndex T i) + c₀))) *
        ‖(physicalTorusUVSiteLift cut y r out (blackVector i)) j *
          physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
            (r * Real.sqrt cut.cutoff.d.val) (out j).2‖) ≤
      ((Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ)) *
        Real.exp (a * Real.sqrt (sc *
          (uvSectionOwnerDist T root (out j).1 + c₀))) * M := by
  let qout := torusFirstStepModeQuotientEquiv T (out j).1
  let ext (q : Z[T]) := torusFirstStepActualExternalQuotientValue (T := T) cut y 0 q
  let e : Fin (Fintype.card X[T]) ≃ Z[T] :=
    (rgBerezinCoordinateIndex T).trans
      ((torusFirstStepModeQuotientEquiv T).toEquiv.trans (Equiv.subRight qout))
  let w (i : Fin (Fintype.card X[T])) := Real.exp (a * Real.sqrt (sc *
      (uvSectionOwnerDist T root (rgBerezinCoordinateIndex T i) + c₀)))
  let wout := Real.exp (a * Real.sqrt (sc *
      (uvSectionOwnerDist T root (out j).1 + c₀)))
  let wd (q : Z[T]) := Real.exp ((a * Real.sqrt sc) *
      Real.sqrt (infraredTorusDistance Γ[T] q))
  have hdisp (i : Fin (Fintype.card X[T])) :
      torusFirstStepModeQuotientEquiv T
          (rgBerezinCoordinateIndex T i - (out j).1) = e i := by
    simp [e, qout, map_sub, Equiv.subRight_apply]
  have hweight (i : Fin (Fintype.card X[T])) : w i ≤ wout * wd (e i) := by
    have h := uvSectionOwner_weight_le_product_displacement T root ha hsc hc₀
      (rgBerezinCoordinateIndex T i) (out j).1
    rw [hdisp i] at h
    simpa [w, wout, wd] using h
  have hprofile : (∑ q : Z[T], wd q * ‖ext q‖) ≤ M := by
    simpa [firstStepTorusWeightedNorm, wd, ext] using hExt
  have hreindex :
      (∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖) =
        ∑ q : Z[T], w (e.symm q) * ‖ext q‖ :=
    Fintype.sum_equiv e _ _ (fun _ => by simp)
  have hsite : (∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖) ≤
      wout * M := by
    rw [hreindex]
    calc
      (∑ q : Z[T], w (e.symm q) * ‖ext q‖) ≤
          ∑ q : Z[T], wout * (wd q * ‖ext q‖) := by
        refine Finset.sum_le_sum fun q _ => ?_
        have hq := hweight (e.symm q)
        calc
          w (e.symm q) * ‖ext q‖ ≤
              (wout * wd (e (e.symm q))) * ‖ext q‖ :=
            mul_le_mul_of_nonneg_right hq (norm_nonneg _)
          _ = wout * (wd q * ‖ext q‖) := by
            simp only [Equiv.apply_symm_apply]
            ring
      _ = wout * ∑ q : Z[T], wd q * ‖ext q‖ := by rw [Finset.mul_sum]
      _ ≤ wout * M := mul_le_mul_of_nonneg_left hprofile (Real.exp_nonneg _)
  have hentry (i : Fin (Fintype.card X[T])) :
      ‖(physicalTorusUVSiteLift cut y r out (blackVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      ((Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ)) *
        ‖ext (e i)‖ := by
    rw [uvLiftEntry_black_norm cut y hr out _ j, hout]
    rfl
  have hsum :
      (∑ i : Fin (Fintype.card X[T]), w i *
        ‖(physicalTorusUVSiteLift cut y r out (blackVector i)) j *
          physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
            (r * Real.sqrt cut.cutoff.d.val) (out j).2‖) =
        ((Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ)) *
          ∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hentry i]
    ring
  rw [hsum]
  calc
    ((Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ)) *
        ∑ i : Fin (Fintype.card X[T]), w i * ‖ext (e i)‖ ≤
      ((Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ)) * (wout * M) :=
      mul_le_mul_of_nonneg_left hsite
        (div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

