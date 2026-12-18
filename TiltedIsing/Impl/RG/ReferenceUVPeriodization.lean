-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVPeriodizationFourier
import Mathlib.Tactic

/-! # Compact spectral periodization on all UV scales

On the closed central square only finitely many translates can
meet any fixed compact support. Integer reindexing handles the
seams of the quotient without any restriction on the support radius.
-/

public section
open MeasureTheory Set
namespace TiltedIsing.Impl.RG

/-- The full periodization of a lifted spectral function. -/
@[expose] noncomputable def referenceUV_periodized (f : (Fin 2 → ℝ) → ℂ)
    (x : UnitAddTorus (Fin 2)) : ℂ :=
  ∑' z : ℤ × ℤ, f ((fun i => infraredCentralRep (x i)) + ![(z.1 : ℝ), (z.2 : ℝ)])

/-- On any representatives of a point, periodization is the sum over
its integer translates. This also identifies the values on the seams. -/
theorem referenceUV_periodized_coe (f : (Fin 2 → ℝ) → ℂ) (x : Fin 2 → ℝ) :
    referenceUV_periodized f (fun i => (x i : UnitAddCircle)) =
      ∑' z : ℤ × ℤ, f (x + ![(z.1 : ℝ), (z.2 : ℝ)]) := by
  let r := fun i => infraredCentralRep (x i : UnitAddCircle)
  have hr (i : Fin 2) : (r i : UnitAddCircle) = (x i : UnitAddCircle) := by
    change ((AddCircle.equivIoc 1 (-(1/2 : ℝ)) (x i : UnitAddCircle)).val :
      UnitAddCircle) = _
    exact (AddCircle.equivIoc 1 (-(1/2 : ℝ))).symm_apply_apply _
  have hz (i : Fin 2) : ∃ a : ℤ, (a : ℝ) = r i - x i := by
    have hzero : ((r i - x i : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hr, sub_self]
    obtain ⟨a, ha⟩ := (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mp hzero
    exact ⟨a, by simpa using ha⟩
  obtain ⟨a, ha⟩ := hz 0
  obtain ⟨b, hb⟩ := hz 1
  have hrep : r = x + ![(a : ℝ), (b : ℝ)] := by
    funext i
    fin_cases i
    · change r 0 = x 0 + (a : ℝ)
      linarith
    · change r 1 = x 1 + (b : ℝ)
      linarith
  change (∑' z : ℤ × ℤ, f (r + ![(z.1 : ℝ), (z.2 : ℝ)])) = _
  rw [hrep]
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun z => (a + z.1, b + z.2)
      invFun := fun z => (z.1 - a, z.2 - b)
      left_inv := fun z => by ext <;> dsimp <;> omega
      right_inv := fun z => by ext <;> dsimp <;> omega }
  refine (tsum_congr (fun z => ?_)).trans
    (e.tsum_eq (fun z => f (x + ![(z.1 : ℝ), (z.2 : ℝ)])))
  congr 1
  funext i
  fin_cases i
  · change x 0 + (a : ℝ) + (z.1 : ℝ) = x 0 + ((a + z.1 : ℤ) : ℝ)
    push_cast
    ring
  · change x 1 + (b : ℝ) + (z.2 : ℝ) = x 1 + ((b + z.2 : ℤ) : ℝ)
    push_cast
    ring

/-- The full spectral periodization is continuous for every support
radius, by a finite sum on the closed central square. -/
theorem referenceUV_periodized_continuous {f : (Fin 2 → ℝ) → ℂ}
    (hf : Continuous f) (R : ℝ)
    (hz : ∀ x, (∃ i, R < |x i|) → f x = 0) :
    Continuous (referenceUV_periodized f) := by
  let Q : (Fin 2 → Icc (-(1/2 : ℝ)) (1/2)) → UnitAddTorus (Fin 2) :=
    fun x i => ((x i).1 : UnitAddCircle)
  have hQc : Continuous Q := by
    apply continuous_pi
    intro i
    exact (AddCircle.continuous_mk' 1).comp (continuous_subtype_val.comp (continuous_apply i))
  have hQs : Function.Surjective Q := by
    intro x
    let y := fun i => AddCircle.equivIoc 1 (-(1/2 : ℝ)) (x i)
    refine ⟨fun i => ⟨(y i).1, (y i).2.1.le, by have := (y i).2.2; linarith⟩, ?_⟩
    funext i
    exact (AddCircle.equivIoc 1 (-(1/2 : ℝ))).symm_apply_apply (x i)
  rw [(Topology.IsQuotientMap.of_surjective_continuous hQs hQc).continuous_iff]
  let B : ℤ := ⌈R + 1⌉
  let S := Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B
  have hB : R + 1 ≤ (B : ℝ) := Int.le_ceil _
  have hQ : referenceUV_periodized f ∘ Q =
      fun x => ∑ z ∈ S, f ((fun i => (x i).val) + ![(z.1 : ℝ), (z.2 : ℝ)]) := by
    funext x
    change referenceUV_periodized f (Q x) = _
    rw [referenceUV_periodized_coe]
    apply tsum_eq_sum
    intro z hzs
    have couple (i : Fin 2) (a : ℤ) (ha : a ∉ Finset.Icc (-B) B) :
        R < |(x i).val + (a : ℝ)| := by
      have hx := (x i).property
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at ha
      rcases ha with ha | ha
      · have hcast : (a : ℝ) < -(B : ℝ) := by exact_mod_cast ha
        exact (by linarith [hx.2] : R < -((x i).val + (a : ℝ))).trans_le (neg_le_abs _)
      · have hcast : (B : ℝ) < (a : ℝ) := by exact_mod_cast ha
        exact (by linarith [hx.1] : R < (x i).val + (a : ℝ)).trans_le (le_abs_self _)
    simp only [S, Finset.mem_product, not_and_or] at hzs
    rcases hzs with h | h
    · exact hz _ ⟨0, by simpa using couple 0 z.1 h⟩
    · exact hz _ ⟨1, by simpa using couple 1 z.2 h⟩
  rw [hQ]
  fun_prop

end TiltedIsing.Impl.RG
