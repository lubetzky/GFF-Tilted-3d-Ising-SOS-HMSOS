-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SquareChartUnaryDensity
public import TiltedIsing.Impl.Reference.SquareChartUnaryFamily
import TiltedIsing.Impl.RG.FirstTreesRoleSupport
import Mathlib.Tactic

/-! # Occurrence placement for the native square-chart unary shell -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private noncomputable def unaryRole {f : ℕ} (β : Fin f → Bool × Bool)
    (K : Finset (Fin f)) :=
  firstTreeChoiceRole (fun i => (β i).2) Kᶜ

private theorem unary_external_count {f : ℕ} (β : Fin f → Bool × Bool)
    (K : Finset (Fin f)) :
    firstTreeRoleCount (unaryRole β K) .external = K.card := by
  classical
  rw [firstTreeRoleCount, Fintype.card_subtype]
  congr 1
  ext i
  by_cases h : i ∈ K <;> cases hβ : (β i).2 <;>
    simp [unaryRole, firstTreeChoiceRole, h, hβ]

private theorem unary_pair_count {f : ℕ} (β : Fin f → Bool × Bool)
    (K : Finset (Fin f))
    (hb : firstTreeRoleCount (unaryRole β K) .fastWhite =
      firstTreeRoleCount (unaryRole β K) .fastBlack) :
    firstTreeRoleCount (unaryRole β K) .fastBlack = (f - K.card)/2 := by
  have h := Fintype.card_congr (firstTreeBalancedRoleEnum _ hb)
  simp only [Fintype.card_fin, unary_external_count] at h
  omega

/-- The unary Wick blocks enumerate every incoming occurrence once, at the
retained degree and at the actual number of fast pairs. -/
theorem nativeSquareUnaryPlacement_of_balanced
    {f : ℕ} (β : Fin f → Bool × Bool) (K : Finset (Fin f))
    (hb : firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) Kᶜ) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole (fun i => (β i).2) Kᶜ) .fastBlack) :
    let q := (f - K.card)/2
    ∃ e : (Fin q ⊕ Fin q) ⊕ Fin K.card ≃ Fin f,
      (∀ i, e (.inl (.inl i)) ∉ K ∧ (β (e (.inl (.inl i)))).2 = true) ∧
      (∀ i, e (.inl (.inr i)) ∉ K ∧ (β (e (.inl (.inr i)))).2 = false) ∧
      (∀ i, e (.inr i) ∈ K) ∧
      ∀ dirs : Fin f → List (Fin 2),
        ordinaryJetOrder (fun i => dirs (e (.inr i))) +
          ((∑ i, (dirs (e (.inl (.inl i)))).length) +
           ∑ i, (dirs (e (.inl (.inr i)))).length) = ordinaryJetOrder dirs := by
  classical
  intro q
  change firstTreeRoleCount (unaryRole β K) .fastWhite =
    firstTreeRoleCount (unaryRole β K) .fastBlack at hb
  let role := unaryRole β K
  let b := firstTreeRoleCount role .fastBlack
  let n := firstTreeRoleCount role .external
  let eq := finCongr (unary_pair_count β K hb).symm
  let en := finCongr (unary_external_count β K).symm
  let e₀ : (Fin b ⊕ Fin b) ⊕ Fin n ≃ Fin f :=
    ((finSumFinEquiv.sumCongr (Equiv.refl (Fin n))).trans finSumFinEquiv).trans
      (firstTreeBalancedRoleEnum role hb)
  let e := ((eq.sumCongr eq).sumCongr en).trans e₀
  have hBlack (i : Fin q) : role (e (.inl (.inl i))) = .fastBlack := by
    simpa [e, e₀] using firstTreeBalancedRoleEnum_black role hb (eq i)
  have hWhite (i : Fin q) : role (e (.inl (.inr i))) = .fastWhite := by
    simpa [e, e₀] using firstTreeBalancedRoleEnum_white role hb (eq i)
  have hKeep (i : Fin K.card) : role (e (.inr i)) = .external := by
    simpa [e, e₀] using firstTreeBalancedRoleEnum_external role hb (en i)
  have hRole (i : Fin f) :
      (role i = .fastBlack ↔ i ∉ K ∧ (β i).2 = true) ∧
      (role i = .fastWhite ↔ i ∉ K ∧ (β i).2 = false) ∧
      (role i = .external ↔ i ∈ K) := by
    by_cases hi : i ∈ K <;> cases hc : (β i).2 <;>
      simp [role, unaryRole, firstTreeChoiceRole, hi, hc]
  refine ⟨e, fun i => ((hRole _).1).mp (hBlack i),
    fun i => ((hRole _).2.1).mp (hWhite i), fun i => ((hRole _).2.2).mp (hKeep i), ?_⟩
  intro dirs
  have hsum := Fintype.sum_equiv e (fun i => (dirs (e i)).length)
    (fun i => (dirs i).length) (fun _ => rfl)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hsum
  unfold ordinaryJetOrder
  rw [Nat.add_comm]
  exact hsum

end TiltedIsing.Impl.Reference.Packet7R1
