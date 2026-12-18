-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActualArityBudget
public import TiltedIsing.Impl.RG.ReferenceUVTorusNormalizedShell
import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderSum
import Mathlib.Tactic

/-! # Joint-order summation of a nonlinear finite-size shell arity -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Summing the incoming allocations preserves one difference factor
in the joint norm. The finite-size forcing has only planar factors.
The inequality is valid in extended nonnegative reals, so analytic
smallness and the convergence of the arity sum can be supplied later. -/
theorem referencePlanar_p115_aritySeries_le_of_allocationBounds
    (b : ℕ) (k : ℕ → ℕ → ℕ) (γ ζ C E : ℝ≥0∞)
    (M D P : ℕ → ℕ → ℕ → ℝ≥0∞) (Z : ℕ → ℕ → ℝ≥0∞) :
    let R (r : ℕ) := (Fintype.piFinset (fun _ : Fin b => Finset.range (r+1))).filter (fun e => (∑ i, e i) = r)
    let Q (q : ℕ) := (Fintype.piFinset (fun _ : Fin b => Finset.range (q+1))).filter (fun e => (∑ i, e i) = q)
    (∀ r q, (b.factorial : ℝ≥0∞) * Z r q ≤
      C * (∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*k r q+1),
        (referenceUV_markedAllocationProduct (fun i => M (e i) (s i) (f i).val)
          (fun i => D (e i) (s i) (f i).val) + E * ∏ i, P (e i) (s i) (f i).val))) →
    (b.factorial : ℝ≥0∞) * (∑' r, ∑' q, γ^r * ζ^q * Z r q) ≤ C *
      ((b : ℝ≥0∞) * (referenceUV_uvJointMass γ ζ D * (referenceUV_uvJointMass γ ζ M)^(b-1)) +
        E * (referenceUV_uvJointMass γ ζ P)^b) := by
  classical
  intro R Q hZ
  let H (r q : ℕ) := ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*k r q+1),
    referenceUV_markedAllocationProduct (fun i => M (e i) (s i) (f i).val)
      (fun i => D (e i) (s i) (f i).val)
  let K (r q : ℕ) := ∑ e ∈ R r, ∑ s ∈ Q q, ∑ f : Fin b → Fin (2*k r q+1),
    ∏ i, P (e i) (s i) (f i).val
  have hterm (r q : ℕ) : (b.factorial : ℝ≥0∞) * Z r q ≤ C*(H r q + E*K r q) := by
    refine (hZ r q).trans_eq ?_
    simp only [H, K, Finset.sum_add_distrib, Finset.mul_sum]
  have hH : (∑' r, ∑' q, γ^r * ζ^q * H r q) ≤
      (b : ℝ≥0∞) * (referenceUV_uvJointMass γ ζ D * (referenceUV_uvJointMass γ ζ M)^(b-1)) :=
    referenceUV_shellArity_markedOrderSum_le b k γ ζ M D
  have hK : (∑' r, ∑' q, γ^r * ζ^q * K r q) ≤ (referenceUV_uvJointMass γ ζ P)^b := by
    refine (referenceUV_shellArity_mixedOrderSum_le b k γ ζ (fun _ => P)).trans_eq ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, referenceUV_uvJointMass]
  calc
    _ = ∑' r, ∑' q, (γ^r * ζ^q) * ((b.factorial : ℝ≥0∞) * Z r q) := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun _ => tsum_congr fun _ => by ac_rfl
    _ ≤ ∑' r, ∑' q, (γ^r * ζ^q) * (C*(H r q + E*K r q)) :=
      ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun q => mul_le_mul' le_rfl (hterm r q)
    _ = C * ((∑' r, ∑' q, γ^r * ζ^q * H r q) + E*(∑' r, ∑' q, γ^r * ζ^q * K r q)) := by
      calc
        _ = ∑' r, ∑' q, C * (γ^r * ζ^q * H r q + E * (γ^r * ζ^q * K r q)) := by
          exact tsum_congr fun _ => tsum_congr fun _ => by simp only [mul_add]; ac_rfl
        _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_add]
    _ ≤ _ := mul_le_mul' le_rfl (add_le_add hH (mul_le_mul' le_rfl hK))

end TiltedIsing.Impl.RG
