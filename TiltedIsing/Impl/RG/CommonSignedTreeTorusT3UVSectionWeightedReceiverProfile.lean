-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedPinnedLeg
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverRate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusWhite
import Mathlib.Tactic

/-! # Weighted spatial columns for the torus receiving resolvent

The selected member's weighted plane resolvent and white convolution transfer to the quotient
columns at the rate used by the pinned-leg profile. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The rooted site weight is bounded by its value at the receiving site times the quotient
displacement weight. -/
theorem uvSectionOwnerProfileWeight_le_at_origin
    (T : RGTorusShape) (root : HexCoord) {a sc c₀ : ℝ}
    (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (x : X[T]) :
    uvSectionOwnerProfileWeight T root a sc c₀ x ≤
      uvSectionOwnerProfileWeight T root a sc c₀ 0 *
        Real.exp ((a * Real.sqrt sc) * Real.sqrt
          (infraredTorusDistance Γ[T] (torusFirstStepModeQuotientEquiv T x))) := by
  have h := uvSectionOwner_weight_le_product_displacement T root ha hsc hc₀ x 0
  simpa only [uvSectionOwnerProfileWeight, sub_zero] using h

/-- A twisted resolvent column has the same weighted mass as its selected-member plane bound,
with the explicit `2^(1/4)` loss in the emitter rate. -/
theorem uvSectionOwnerProfile_blackCosetColumn_le
    {T : RGTorusShape} (root : HexCoord) {a sc c₀ κ M : ℝ}
    (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (hrate : a * Real.sqrt (Real.sqrt 2) ≤ κ)
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1) (f : Fin 2 → ℤ × ℤ → ℂ)
    (hf : ∀ g : Fin 2, Summable (fun z : ℤ × ℤ =>
      jetKernelOneStepLineWeight κ (sc) z * ‖f g z‖))
    (hM : ∀ g : Fin 2, (∑' z : ℤ × ℤ,
      jetKernelOneStepLineWeight κ sc z * ‖f g z‖) ≤ M)
    (g : Fin 2) :
    (∑ x : X[T], uvSectionOwnerProfileWeight T root a sc c₀ x *
      ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g))
        (torusFirstStepModeQuotientEquiv T x)‖) ≤
      uvSectionOwnerProfileWeight T root a sc c₀ 0 * M := by
  let e : X[T] ≃ Q[T] := torusFirstStepModeQuotientEquiv T
  let W (x : X[T]) := uvSectionOwnerProfileWeight T root a sc c₀ x
  let wd (q : Q[T]) := Real.exp ((a * Real.sqrt sc) *
    Real.sqrt (infraredTorusDistance Γ[T] q))
  have hcol := uvKernelCosetSum_twist_weightedColumn_le_of_jetWeight
    (T := T) τ hτ ha hsc hrate (f g) (hf g) (0 : Q[T])
  have hweight (q : Q[T]) : W (e.symm q) ≤ W 0 * wd q := by
    have h := uvSectionOwnerProfileWeight_le_at_origin T root ha hsc hc₀ (e.symm q)
    calc
      W (e.symm q) ≤ W 0 * wd (e (e.symm q)) := by
        simpa [W, wd, e, uvSectionOwnerProfileWeight] using h
      _ = W 0 * wd q := by rw [Equiv.apply_symm_apply]
  have hreindex :
      (∑ x : X[T], W x *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) (e x)‖) =
      ∑ q : Q[T], W (e.symm q) *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) q‖ :=
    Fintype.sum_equiv e _ _ (fun _ => by simp)
  calc
    (∑ x : X[T], W x *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) (e x)‖) =
      ∑ q : Q[T], W (e.symm q) *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) q‖ := hreindex
    _ ≤ ∑ q : Q[T], W 0 * (wd q *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) q‖) := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        W (e.symm q) * ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) q‖ ≤
            (W 0 * wd q) *
              ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) q‖ :=
          mul_le_mul_of_nonneg_right (hweight q) (norm_nonneg _)
        _ = W 0 * (wd q *
            ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) q‖) := by ring
    _ = W 0 * ∑ q : Q[T], wd q *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ (f g)) q‖ := by rw [Finset.mul_sum]
    _ ≤ W 0 * M := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      simpa only [wd, sub_zero] using hcol.trans (hM g)

/-- The same weighted column estimate with the kernel read at the opposite displacement. -/
theorem uvSectionOwnerProfile_negCosetColumn_le
    {T : RGTorusShape} (root : HexCoord) {a sc c₀ κ M : ℝ}
    (ha : 0 ≤ a) (hsc : 0 ≤ sc) (hc₀ : 0 ≤ c₀)
    (hrate : a * Real.sqrt (Real.sqrt 2) ≤ κ)
    (τ : AddChar (ℤ × ℤ) ℂ) (hτ : ∀ z, ‖τ z‖ = 1) (f : ℤ × ℤ → ℂ)
    (hf : Summable (fun z : ℤ × ℤ =>
      jetKernelOneStepLineWeight κ sc z * ‖f z‖))
    (hM : (∑' z : ℤ × ℤ,
      jetKernelOneStepLineWeight κ sc z * ‖f z‖) ≤ M) :
    (∑ x : X[T], uvSectionOwnerProfileWeight T root a sc c₀ x *
      ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f)
        (-torusFirstStepModeQuotientEquiv T x)‖) ≤
      uvSectionOwnerProfileWeight T root a sc c₀ 0 * M := by
  let e : X[T] ≃ Q[T] := torusFirstStepModeQuotientEquiv T
  let W (x : X[T]) := uvSectionOwnerProfileWeight T root a sc c₀ x
  let wd (q : Q[T]) := Real.exp ((a * Real.sqrt sc) *
    Real.sqrt (infraredTorusDistance Γ[T] q))
  have hcol := uvKernelCosetSum_twist_weightedColumn_le_of_jetWeight
    (T := T) τ hτ ha hsc hrate f hf (0 : Q[T])
  have hweight (q : Q[T]) : W (e.symm q) ≤ W 0 * wd q := by
    have h := uvSectionOwnerProfileWeight_le_at_origin T root ha hsc hc₀ (e.symm q)
    calc
      W (e.symm q) ≤ W 0 * wd (e (e.symm q)) := by
        simpa [W, wd, e, uvSectionOwnerProfileWeight] using h
      _ = W 0 * wd q := by rw [Equiv.apply_symm_apply]
  have hreindex :
      (∑ x : X[T], W x *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-(e x))‖) =
      ∑ q : Q[T], W (e.symm q) *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖ :=
    Fintype.sum_equiv e _ _ (fun _ => by simp)
  have hneg :
      (∑ q : Q[T], wd q *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖) =
      ∑ q : Q[T], wd q *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) q‖ := by
    calc
      (∑ q : Q[T], wd q *
          ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖) =
        ∑ q : Q[T], wd (-q) *
          ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-(-q))‖ :=
          Fintype.sum_equiv (Equiv.neg (Q[T])) _ _ (by
            intro q
            simp [wd, infraredTorusDistance_neg])
      _ = ∑ q : Q[T], wd q *
          ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) q‖ := by
          simp [wd, infraredTorusDistance_neg]
  calc
    (∑ x : X[T], W x *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-(e x))‖) =
      ∑ q : Q[T], W (e.symm q) *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖ := hreindex
    _ ≤ ∑ q : Q[T], W 0 * (wd q *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖) := by
      apply Finset.sum_le_sum
      intro q hq
      calc
        W (e.symm q) * ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖ ≤
            (W 0 * wd q) *
              ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖ :=
          mul_le_mul_of_nonneg_right (hweight q) (norm_nonneg _)
        _ = W 0 * (wd q *
            ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖) := by ring
    _ = W 0 * ∑ q : Q[T], wd q *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) (-q)‖ := by
      rw [← Finset.mul_sum]
    _ = W 0 * ∑ q : Q[T], wd q *
        ‖uvKernelCosetSum Γ[T] (uvKernelTwist τ f) q‖ := by rw [hneg]
    _ ≤ W 0 * M := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      simpa only [wd, sub_zero] using hcol.trans hM

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

