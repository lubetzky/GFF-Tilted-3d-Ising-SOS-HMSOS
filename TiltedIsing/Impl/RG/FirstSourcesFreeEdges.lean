-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportActivity
public import TiltedIsing.Impl.RG.PropFermionInputPlanar
import Mathlib.Tactic

/-! # The actual pure free-edge source and its anchored O(rho) activity

§5.2 [`sec:grassmann-input`]; Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. Sources are indexed by actual black
honeycomb vertices and one of their three orientations. The anchored
count is independent of the finite source set.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG
open Lozenge

/-- Physical edges carrying the separate free source, §5.2 [`sec:grassmann-input`]. -/
abbrev FirstSourceEdge := HexCoord × Fin 3

/-- The original black and white fields of one pure source vertex. -/
noncomputable def firstSourceFreeSupport (e : FirstSourceEdge) : Finset HexVertex :=
  {blackVertex e.1, whiteVertex (honeycombNeighborCoord e.1 e.2)}

/-- The coefficient of the actual free quadratic source, including the
original normalized edge weight and twist, §5.2 [`sec:grassmann-input`]. -/
noncomputable def firstSourceFreeCoefficient (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (A : FirstSourceEdge → ℂ) (e : FirstSourceEdge) : ℂ :=
  rgPlanarBerezinEdgeCoefficient w twist
    (blackVertex e.1, whiteVertex (honeycombNeighborCoord e.1 e.2)) *
      (Complex.exp (A e) - 1)

theorem firstSourceFreeSupport_card (e : FirstSourceEdge) :
    (firstSourceFreeSupport e).card = 2 := by
  simp [firstSourceFreeSupport,blackVertex,whiteVertex]

/-- At a fixed physical field, a source edge is determined by its
orientation. This proves the actual bounded-support incidence count. -/
theorem firstSourceFreeSupport_orientation_injective (root : HexVertex) :
    Set.InjOn (fun e : FirstSourceEdge => e.2) {e | root ∈ firstSourceFreeSupport e} := by
  rintro ⟨p,i⟩ hp ⟨q,j⟩ hq hij
  change i = j at hij
  subst j
  rcases root with ⟨⟨x,y⟩,b⟩
  rcases p with ⟨px,py⟩
  rcases q with ⟨qx,qy⟩
  cases b <;> fin_cases i <;>
    simp_all [firstSourceFreeSupport,blackVertex,whiteVertex,honeycombNeighborCoord,
      Prod.ext_iff]

/-- There are at most three source edges at every anchor, independently
of the size and shape of the finite source set. -/
theorem firstSourceFreeSupport_incident_card (F : Finset FirstSourceEdge) (root : HexVertex) :
    (F.filter (fun e => root ∈ firstSourceFreeSupport e)).card ≤ 3 := by
  have hh := Finset.card_le_card_of_injOn (s := F.filter (fun e => root ∈ firstSourceFreeSupport e))
    (t := (Finset.univ : Finset (Fin 3))) (fun e => e.2)
    (fun _ _ => Finset.mem_univ _)
    (fun e he f hf h => firstSourceFreeSupport_orientation_injective root
      (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2 h)
  simpa using hh

/-- The separate free source is genuinely O(rho), not O(epsilon_beta).
Its coefficient vanishes at zero and is bounded uniformly in all twists. -/
theorem firstSourceFreeCoefficient_norm_le (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (A : FirstSourceEdge → ℂ) (ρ : ℝ) (hρ : ρ ≤ 1)
    (e : FirstSourceEdge) (hA : ‖A e‖ ≤ ρ) :
    ‖firstSourceFreeCoefficient w twist A e‖ ≤ 2*ρ := by
  rw [firstSourceFreeCoefficient,norm_mul]
  calc
    _ ≤ 1 * ‖Complex.exp (A e) - 1‖ := mul_le_mul_of_nonneg_right
      (rgPlanarBerezinEdgeCoefficient_norm_le_one w twist htwist _) (norm_nonneg _)
    _ ≤ 2*ρ := by
      rw [one_mul]
      exact (Complex.norm_exp_sub_one_le (hA.trans hρ)).trans (by linarith)

/-- The real, finite anchored support envelope of the actual pure free
source has one O(rho) bound at EVERY anchor. The positive size weight is
included before tree summation, as required in Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. -/
theorem firstSourceFree_anchored_bound (w : LiquidHoneycombWeights)
    (twist : Fin 3 → ℂ) (htwist : ∀ r, ‖twist r‖ = 1)
    (F : Finset FirstSourceEdge) (A : FirstSourceEdge → ℂ)
    (ρ v : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hA : ∀ e ∈ F, ‖A e‖ ≤ ρ)
    (root : HexVertex) :
    (∑ e ∈ F, if root ∈ firstSourceFreeSupport e then
      ‖firstSourceFreeCoefficient w twist A e‖ *
        Real.exp (v*(firstSourceFreeSupport e).card) else 0) ≤
      6*Real.exp (2*v)*ρ := by
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _e ∈ F.filter (fun e => root ∈ firstSourceFreeSupport e),
        2*ρ*Real.exp (2*v) := by
      apply Finset.sum_le_sum
      intro e he
      rw [firstSourceFreeSupport_card]
      norm_num only [Nat.cast_ofNat]
      rw [mul_comm v 2]
      exact mul_le_mul_of_nonneg_right
        (firstSourceFreeCoefficient_norm_le w twist htwist A ρ hρ₁ e
          (hA e (Finset.mem_filter.mp he).1)) (Real.exp_pos _).le
    _ = (F.filter (fun e => root ∈ firstSourceFreeSupport e)).card * (2*ρ*Real.exp (2*v)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 3*(2*ρ*Real.exp (2*v)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast firstSourceFreeSupport_incident_card F root
    _ = _ := by ring

end TiltedIsing.Impl.RG
