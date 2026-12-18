-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant
import all TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import Mathlib.Tactic

/-! # Input-tuple reduction for the all-order selected-plane majorant -/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.Packet7R1 TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

noncomputable section

private theorem tsum_inputProduct_eq_prod_tsum {X : Type*} {b : ℕ}
    (M : Fin b → X → ℝ≥0∞) :
    (∑' x : Fin b → X, ∏ i, M i (x i)) = ∏ i, ∑' z, M i z := by
  induction b with
  | zero => simp
  | succ b ih =>
      let e := Fin.consEquiv (fun _ : Fin (b+1) => X)
      have he (p : X × (Fin b → X)) :
          (∏ i, M i (e p i)) = M 0 p.1 * ∏ i : Fin b, M i.succ (p.2 i) := by
        rw [Fin.prod_univ_succ]
        rfl
      calc
        _ = ∑' p : X × (Fin b → X), ∏ i, M i (e p i) := (e.tsum_eq _).symm
        _ = ∑' x : X, M 0 x * ∑' y : Fin b → X, ∏ i, M i.succ (y i) := by
          simp_rw [he, ENNReal.tsum_prod', ENNReal.tsum_mul_left]
        _ = _ := by rw [ih, ENNReal.tsum_mul_right, Fin.prod_univ_succ]

abbrev PlaneInputIndex :=
  Σ f : ℕ, Σ m : ℕ, (Fin f → SelectedPlaneLeg) × (Fin m → Fin 3)

def inputTuple {n m : ℕ} {out : Fin n → SelectedPlaneLeg}
    (col : Fin m → Fin 3) (r : ℕ)
    (d : {d : SelectedPlaneShape (m := m) out // d.r = r}) (k : Fin (r+1)) :
    PlaneInputIndex :=
  let i := Fin.cast (congrArg Nat.succ d.property.symm) k
  ⟨d.val.fields i, d.val.sources i, d.val.legs i,
    fun a => col (d.val.sourceSlots.symm ⟨i,a⟩)⟩

def inputActivity (κ A δ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    (p : PlaneInputIndex) : ℝ≥0∞ :=
  let ⟨f,m,β,c⟩ := p
  let R := ((2 : ℝ)^j)⁻¹
  let K := ∑ i, (selectedPlaneDirections (β i)).length
  if Even f ∧ 0 < f ∧ m ≤ 2 then
    ENNReal.ofReal ((A * Real.sqrt R)^f * R^(K+m) / R^2 * δ^m / m.factorial) *
      ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(v f m β c).variation
  else 0

/-- Summable weighted input activity and the fixed-fibre estimate imply a geometric bound on
the order-summed selected-plane shape majorants. The two analytic inputs remain explicit. -/
theorem geometric_of_inputTuples (B κ : ℝ) (j : ℕ) (v : SelectedPlaneWords)
    {n m : ℕ} (out : Fin n → SelectedPlaneLeg) (col : Fin m → Fin 3)
    {A δ : ℝ} (_hA : 0 < A) (_hδ : 0 < δ) {C θ : ℝ≥0∞} (hC : C < ⊤) :
    let e := inputActivity κ A δ j v
    (∑' p, e p) < ⊤ → θ * (∑' p, e p) < 1 →
    (∀ r : ℕ, ∀ p : Fin (r+1) → PlaneInputIndex,
      (∑' d : (inputTuple (out := out) col r) ⁻¹' {p},
        shapeMajorant B κ j v col d.val.val) ≤ C * θ^r * ∏ i, e (p i)) →
    ∃ M t : ℝ≥0∞, M < ⊤ ∧ t < 1 ∧ ∀ r : ℕ,
      (∑' d : {d : SelectedPlaneShape (m := m) out // d.r = r},
        shapeMajorant B κ j v col d.val) ≤ M * t^r := by
  intro e he hsmall hrow
  refine ⟨C * ∑' p, e p, θ * ∑' p, e p, ENNReal.mul_lt_top hC he, hsmall, ?_⟩
  intro r
  rw [← ENNReal.tsum_fiberwise _ (inputTuple (out := out) col r)]
  refine (ENNReal.tsum_le_tsum (hrow r)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, tsum_inputProduct_eq_prod_tsum (fun _ : Fin (r+1) => e),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_succ, mul_pow]
  ac_rfl

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
