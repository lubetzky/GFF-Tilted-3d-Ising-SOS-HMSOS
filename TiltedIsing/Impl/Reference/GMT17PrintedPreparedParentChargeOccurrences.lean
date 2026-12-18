-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFoldedSum
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSelection
import TiltedIsing.Impl.Reference.GMT17NativeChartKineticTransport
import Mathlib.Tactic

/-! # Charge occurrences in the actual prepared parent -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- A charge field at an original physical site. The folded line uses
the real cell coordinate of this site for the chosen charge. -/
noncomputable def preparedParentPhysicalCharge (α : Fin 4) (x : Position) : PlaneField :=
  ∑ γ : Fin 4, chartMajoranaEntry α γ • planeFieldAt (x, γ)

/-- Resolve only the charge of this occurrence, keeping its complete
finite displacement stencil. -/
noncomputable def preparedParentChargeComponent (α : Fin 4) : PlaneField →ₗ[ℂ] PlaneField :=
  Finsupp.linearCombination ℂ fun v : Leg =>
    chartMajoranaInverseEntry v.2 α • preparedParentPhysicalCharge α v.1

private theorem preparedParentChargeComponent_point_sum (x : Position) (γ : Fin 4) :
    (∑ α, preparedParentChargeComponent α (planeFieldAt (x, γ))) = planeFieldAt (x, γ) := by
  classical
  have hA (δ : Fin 4) : (∑ α, chartMajoranaInverseEntry γ α * chartMajoranaEntry α δ) =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) γ δ := by
    simpa only [Matrix.mul_apply, Matrix.of_apply] using
      congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A γ δ) chartMajoranaInverseEntry_mul.2
  calc
    _ = ∑ α : Fin 4, ∑ δ : Fin 4,
        (chartMajoranaInverseEntry γ α * chartMajoranaEntry α δ) • planeFieldAt (x, δ) := by
      simp only [preparedParentChargeComponent, planeFieldAt, Finsupp.linearCombination_single,
        preparedParentPhysicalCharge, Finset.smul_sum, smul_smul, one_mul]
    _ = ∑ δ : Fin 4, ((1 : Matrix (Fin 4) (Fin 4) ℂ) γ δ) • planeFieldAt (x, δ) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro δ _
      rw [← Finset.sum_smul, hA]
    _ = _ := by
      rw [Finset.sum_eq_single γ]
      · simp
      · intro δ _ hδ
        simp [Ne.symm hδ]
      · simp

/-- The finite decomposition reconstructs every prepared native field
with its original site and Majorana coefficient. -/
theorem preparedParentChargeComponent_sum (F : PlaneField) :
    (∑ α, preparedParentChargeComponent α F) = F := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add F G hF hG => simp only [map_add, Finset.sum_add_distrib, hF, hG]
  | single v u =>
    obtain ⟨x, γ⟩ := v
    rw [← Finsupp.smul_single_one]
    simp only [map_smul, ← Finset.smul_sum]
    exact congrArg (u • ·) (preparedParentChargeComponent_point_sum x γ)

/-- The charge contraction uses the real cell coordinates of the
original physical sites. This includes charges at the opposite
sublattice after a projection or an onsite quartic insertion. -/
theorem preparedParentPhysicalCharge_pairing (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1)
    (α β : Fin 4) (x y : Position) :
    planeFieldCovariance (chartNativeFourierLine j z)
      (preparedParentPhysicalCharge α x) (preparedParentPhysicalCharge β y) =
      chartChargeFourierLine j z α β x y := by
  rw [chartNativeFourierLine_eq_of_norm_lt_one j hz,
    chartChargeFourierLine_eq_plane_of_norm_lt_one j hz]
  simp only [preparedParentPhysicalCharge, chartChargeCovariance, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, planeFieldCovariance_at,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  ring

/-- Resolve the charges in the actual signed fast parent while keeping
each child word and its insertion factorial. The retained-permutation
factor cancels the outgoing exterior average. Linearity precedes all
absolute values, including for prepared fields with several sites. -/
theorem foldedPreparedParentSymbol_eq_chargeOccurrences {s d : ℕ}
    (j : ℕ) (z : ℝ) (P : Fin (s + 1) → TreeWords)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let M (t : ∀ i, Fin (P i).length) := fun i => (P i).get (t i)
    let degree (t : ∀ i, Fin (P i).length) := fun i => (M t i).1
    let field (t : ∀ i, Fin (P i).length) (b : PlaneSlot (degree t)) := (M t b.1).2.field b.2
    foldedPreparedParentSymbol j z P c k =
      (if s = 0 then (P 0).symbol d c k else 0) +
        ((s + 1).factorial : ℂ)⁻¹ * ∑ t : ∀ i, Fin (P i).length,
          (∏ i, (M t i).2.weight) *
            ∑ α : PlaneSlot (degree t) → Fin 4,
              secondParentMultilinear (chartNativeFourierLine j z) c k
                (fun b => preparedParentChargeComponent (α b) (field t b)) := by
  classical
  intro M degree field
  dsimp only [foldedPreparedParentSymbol]
  apply congrArg (fun a : ℂ => (if s = 0 then (P 0).symbol d c k else 0) +
    ((s + 1).factorial : ℂ)⁻¹ * a)
  apply Finset.sum_congr rfl
  intro t _
  rw [parentSelectionSymbol_sum_increasing, sum_parentSelections_eq_ordered]
  have hn : ((2 * (d + 1)).factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero _
  rw [← mul_assoc ((2 * (d + 1)).factorial : ℂ)⁻¹, inv_mul_cancel₀ hn, one_mul]
  rw [← secondParentMultilinear_apply]
  have hsum := (secondParentMultilinear (chartNativeFourierLine j z) c k).map_sum
    (fun (b : PlaneSlot (degree t)) α => preparedParentChargeComponent α (field t b))
  simp only [preparedParentChargeComponent_sum] at hsum
  rw [hsum]

end TiltedIsing.Impl.Reference.GMT17Printed
