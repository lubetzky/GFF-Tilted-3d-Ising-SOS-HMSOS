-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumOccupiedVertices
import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Joint variation budget for occupied C.3 restart vertices -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The occupied vertices that can contribute on a finite exterior
carrier, indexed by their degree, labelled word, and original coupling order. -/
abbrev Packet7C3OccupiedVertex (D : ℕ) :=
  Σ f : {f : Fin (D+1) // 2 ≤ f.val}, (Fin f.val.val → Bool × Bool) × ℕ

/-- The ordinary UV budget controls the joint unweighted variation of
the occupied input words after multiplying each by its coupling power
and degree weight. The cutoff on the degree just comes from the
finite exterior carrier. -/
theorem packet7C3WardOccupiedMass_tsum_le_of_weighted
    (T κ A u : ℝ) [Fact (0 < T)] (hκ : 0 ≤ κ) (D : ℕ)
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    let M (f r : ℕ) : ℝ≥0∞ :=
      if hf : 2 ≤ f then
        letI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, Nat.lt_of_lt_of_le (by decide) hf⟩⟩
        nativeUVFamilyMass (referenceUV_torusSteinerWeight T κ)
          (fun (_ : Fin 0 → Bool) β => U f hf β r)
      else 0
    (∑' x : Packet7C3OccupiedVertex D,
      ENNReal.ofReal (A ^ x.1.val.val) * ENNReal.ofReal (u ^ (x.2.2 + 1)) *
        (U x.1.val.val x.1.property x.2.1 x.2.2).variation univ) ≤
      ∑' f : ℕ, ENNReal.ofReal (A^f) * ∑' r : ℕ, ENNReal.ofReal (u^(r+1)) * M f r := by
  classical
  intro M
  rw [ENNReal.tsum_sigma']
  let I := {f : Fin (D+1) // 2 ≤ f.val}
  let f (x : I) : ℕ := x.val.val
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (Fin.ext h)
  calc
    _ ≤ ∑' x : I, ENNReal.ofReal (A^(f x)) *
          ∑' r : ℕ, ENNReal.ofReal (u^(r+1)) * M (f x) r := by
      refine ENNReal.tsum_le_tsum fun x => ?_
      let k := f x
      have hk : 2 ≤ k := x.property
      let degreeNonempty : Nonempty (Fin k ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
      have hMass (r : ℕ) :
          (∑ β : Fin k → Bool × Bool, (U k hk β r).variation univ) ≤ M k r := by
        rw [show M k r = ∑ β : Fin k → Bool × Bool,
            ∫⁻ y, referenceUV_torusSteinerWeight T κ y ∂(U k hk β r).variation by
          simp only [M, dite_eq_left hk, nativeUVFamilyMass]
          exact Finset.sum_eq_single_of_mem (Fin.elim0 : Fin 0 → Bool) (Finset.mem_univ _)
            (fun χ _ hχ => (hχ (Subsingleton.elim _ _)).elim)]
        refine Finset.sum_le_sum fun β _ => ?_
        rw [← lintegral_one]
        exact lintegral_mono (referenceUV_torusSteinerWeight_one_le T κ hκ)
      rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
      rw [← ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro r
      rw [tsum_fintype]
      change (∑ β : Fin k → Bool × Bool, ENNReal.ofReal (A^k) * ENNReal.ofReal (u^(r+1)) *
        (U k hk β r).variation univ) ≤ ENNReal.ofReal (A^k) * (ENNReal.ofReal (u^(r+1)) * M k r)
      rw [← Finset.mul_sum]
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (hMass r))
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective hf
      (fun k => ENNReal.ofReal (A^k) * ∑' r : ℕ, ENNReal.ofReal (u^(r+1)) * M k r)

/-- A joint variation budget at a positive coupling radius guarantees
finite variation for each occupied word. This can be used at a different
coupling, including zero, because the coefficient measures are fixed. -/
theorem packet7C3WardOccupiedMass_isFiniteMeasure_of_tsum_lt_top
    {A u : ℝ} (hA : 0 < A) (hu : 0 < u) {D : ℕ}
    (U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
      VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (h : (∑' x : Packet7C3OccupiedVertex D,
      ENNReal.ofReal (A ^ x.1.val.val) * ENNReal.ofReal (u ^ (x.2.2 + 1)) *
        (U x.1.val.val x.1.property x.2.1 x.2.2).variation univ) < ⊤)
    (x : Packet7C3OccupiedVertex D) :
    IsFiniteMeasure (U x.1.val.val x.1.property x.2.1 x.2.2).variation := by
  refine ⟨lt_top_iff_ne_top.mpr fun hTop => ?_⟩
  let mass (y : Packet7C3OccupiedVertex D) :=
    ENNReal.ofReal (A ^ y.1.val.val) * ENNReal.ofReal (u ^ (y.2.2 + 1)) *
      (U y.1.val.val y.1.property y.2.1 y.2.2).variation univ
  have hx := (ENNReal.le_tsum (f := mass) x).trans_lt h
  dsimp only [mass] at hx
  rw [hTop, ENNReal.mul_top (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (pow_pos hA _)).ne'
    (ENNReal.ofReal_pos.mpr (pow_pos hu _)).ne')] at hx
  exact (lt_irrefl _ hx)

end TiltedIsing.Impl.Reference
