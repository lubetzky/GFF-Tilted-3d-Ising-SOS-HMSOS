-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementPairingSize
public import TiltedIsing.Impl.Reference.GMT17PrintedPlacementRemainderSupport
import Mathlib.Tactic

/-! # The weighted estimate at the actual fixed-valuation contraction -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem contractFastWords_mem_selection {s j : ℕ} {z : ℝ}
    {M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d)}
    {N : Σ d : ℕ, PlaneGroupedMonomial d} (hN : N ∈ contractFastWords j z M) :
    let degree := fun i => (M i).1
    let field := fun b : PlaneSlot degree => (M b.1).2.field b.2
    ∃ e : Fin (2 * (N.1 + 1)) ↪ PlaneSlot degree,
      let D : PlaneWickDatum (s + 1) N.1 := ⟨degree, e, fun _ => (0, 0)⟩
      N.2.field = field ∘ D.external ∧
      N.2.weight = ((s + 1).factorial : ℂ)⁻¹ * planeExternalSign D *
        planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst (planeInternalSlots D) field *
          (∏ i, (M i).2.weight) := by
  classical
  unfold contractFastWords at hN
  obtain ⟨d, _, hd⟩ := List.mem_flatMap.mp hN
  obtain ⟨e, _, he⟩ := List.mem_filterMap.mp hd
  dsimp only at he
  split at he
  · cases he
  · obtain rfl := Option.some.inj he
    exact ⟨e, rfl, rfl⟩

private theorem planeInternalSlots_length_le {s d : ℕ} (D : PlaneWickDatum (s + 1) d) :
    (planeInternalSlots D).length ≤ ∑ i, 2 * (D.degree i + 1) := by
  classical
  unfold planeInternalSlots
  refine (List.length_filter_le _ _).trans ?_
  unfold planeSlots
  simp only [List.length_flatMap, List.finRange, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, List.length_ofFn, le_refl]

/-- At a fixed shell and finite degree cap, the moment of each signed
contracted word is bounded by the incoming weight product and explicit
powers of the child support and field mass bounds. The anchor product
is the polynomial weight on the relative child translations. -/
theorem contractFastWords_mem_anchor_bound_of_dressingDefined {s j : ℕ} {z : ℝ}
    (hd : dressingDefined j z) (hz : 1 + z ≠ 0) (m N : ℕ) (hN : 1 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : Fin (s + 1) → (Σ d : ℕ, PlaneGroupedMonomial d))
      (x : Fin (s + 1) → Position) (A R : ℝ),
      1 ≤ A → 0 ≤ R → (∑ i, 2 * ((M i).1 + 1)) ≤ N →
      (∀ i t, FieldWithin (x i) R ((M i).2.field t)) →
      (∀ i t, fieldMass ((M i).2.field t) ≤ A) →
      ∀ L ∈ contractFastWords j z M,
        ‖L.2.weight‖ * (∏ i, (1 + dist (realPosition (x i)) (realPosition (x 0))) ^ m) ≤
          C * ((A ^ 2 * (1 + R) ^ (2 * (m * (s + 1)))) ^ N) * ∏ i, ‖(M i).2.weight‖ := by
  obtain ⟨B, hB, hline⟩ := dressedFieldCovariance_anchor_bound_of_dressingDefined hd hz (m * (s + 1))
  let b := max 1 B
  let K : ℝ := (((s + 1 : ℕ) : ℝ) ^ (m * (s + 1))) * ((N : ℝ) ^ N)
  have hb : 1 ≤ b := le_max_left _ _
  refine ⟨K * b ^ N, by positivity, fun M x A R hA hR hslots hF hmass L hL => ?_⟩
  let degree := fun i => (M i).1
  let field := fun u : PlaneSlot degree => (M u.1).2.field u.2
  obtain ⟨e, _, hw⟩ := contractFastWords_mem_selection hL
  let D : PlaneWickDatum (s + 1) L.1 := ⟨degree, e, fun _ => (0, 0)⟩
  let P := A ^ 2 * (1 + R) ^ (2 * (m * (s + 1)))
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA)
    (one_le_pow₀ (by linarith))
  have hC (a c : PlaneSlot degree) :
      ‖planeFieldCovariance (dressedLine j z) (field a) (field c)‖ *
        (1 + dist (realPosition (x a.1)) (realPosition (x c.1))) ^ (m * (s + 1)) ≤ b * P := by
    have hh := hline (x a.1) (x c.1) (field a) (field c) R R hR hR
      (hF a.1 a.2) (fun u hu => dist_comm (realPosition u.1) (realPosition (x c.1)) ▸ hF c.1 c.2 u hu)
    refine hh.trans ?_
    unfold P
    rw [pow_mul (1 + R) 2, pow_two (1 + R), mul_pow]
    have ha : 0 ≤ A := zero_le_one.trans hA
    have hU : 0 ≤ (1 + R) ^ (m * (s + 1)) := by positivity
    have hfc : fieldMass (field a) * fieldMass (field c) ≤ A ^ 2 := by
      rw [pow_two]
      exact mul_le_mul (hmass a.1 a.2) (hmass c.1 c.2) (fieldMass_nonneg _) ha
    calc
      _ ≤ A ^ 2 * (b * (1 + R) ^ (m * (s + 1)) * (1 + R) ^ (m * (s + 1))) :=
        mul_le_mul hfc
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right 1 B) hU) hU)
          (by positivity) (by positivity)
      _ = _ := by ring
  have hlen : (planeInternalSlots D).length ≤ N := (planeInternalSlots_length_le D).trans hslots
  have hp := groupedPfaffian_bounded_valence_of_line_bounds (dressedLine j z) Sigma.fst
    (planeInternalSlots D) field (realPosition ∘ x) m N hN hlen (b * P)
    (one_le_mul_of_one_le_of_one_le hb hP) hC
  have hs : ‖planeExternalSign D‖ = 1 := by simp [planeExternalSign, norm_pow]
  have hfac : ‖((s + 1).factorial : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_natCast]
    have hn : (1 : ℝ) ≤ ((s + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (s + 1)
    exact inv_le_one_of_one_le₀ hn
  have hfactor :
      ‖L.2.weight‖ ≤ ‖planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst
        (planeInternalSlots D) field‖ * ∏ i, ‖(M i).2.weight‖ := by
    change L.2.weight = _ at hw
    rw [hw, norm_mul, norm_mul, norm_mul, norm_prod, hs, mul_one]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hfac (norm_nonneg
        (planeGroupedConnectedPfaffian (dressedLine j z) Sigma.fst (planeInternalSlots D) field)))
      (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hW : 0 ≤ ∏ i, (1 + dist (realPosition (x i)) (realPosition (x 0))) ^ m := by positivity
  refine (mul_le_mul_of_nonneg_right hfactor hW).trans ?_
  have hf₀ : 0 ≤ ∏ i, ‖(M i).2.weight‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  convert mul_le_mul_of_nonneg_right hp hf₀ using 1 <;> simp only [Function.comp_apply, P, K, mul_pow] <;> ring

end TiltedIsing.Impl.Reference.GMT17Printed
