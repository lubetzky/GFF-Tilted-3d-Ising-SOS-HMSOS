-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferUVGrouped
public import TiltedIsing.Impl.RG.SelectedPlaneContractWithDensityDisc
import TiltedIsing.Impl.RG.SharpTwoEdgeWardCarrierQuartic

/-! # Matching the signed marked UV orders to the receiver seed -/

public section

open MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters

/-- At each UV order the finite-window marked rows group to the
receiver's restored seed order after the incoming field division.
The chirality sum retains the selected colour and calibration of
each source slot. -/
theorem routeB_markedUVRow_sum_eq_divided_seedOrder
    (w : Window) (g : ℝ) (c : Fin 3 → Bool → ℂ) (top : NativeUVC3TopDilation)
    {f m : ℕ} (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hβ : ∀ l, (β l).2 = JetMultiIndex.zero) (N r : ℕ) (E : Set (Pos f m)) :
    (∑ ω : Fin m → ℤˣ, finiteWindowMarkedUVRow w g top N hf
      (fun i χ => c (col i) (decide (χ = 1))) (Prod.fst ∘ β) r ω E) =
    (1 + zAt w g 0)⁻¹ ^ (f / 2) *
      seedOrder w.D g c top β col (.inl ⟨0,hf⟩) r E w.L w.pos N := by
  classical
  let e : (Fin m → Bool) ≃ (Fin m → ℤˣ) := Equiv.piCongrRight fun _ => chiralityEquiv
  have he (χ : Fin m → Bool) (i : Fin m) :
      e χ i = if χ i then 1 else -1 := by
    change chiralityEquiv (χ i) = _
    cases χ i <;> rfl
  have hb (χ : Fin m → Bool) (i : Fin m) : decide (e χ i = 1) = χ i := by
    change chiralityBool (chiralityUnit (χ i)) = χ i
    exact chiralityBool_chiralityUnit _
  unfold seedOrder
  rw [if_pos hβ, ← mul_assoc, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv e _ _ fun χ => ?_
  simp only [finiteWindowMarkedUVRow, VectorMeasure.smul_apply, smul_eq_mul, hb]
  simp_rw [he, div_eq_mul_inv, Finset.prod_mul_distrib]
  ring <;> rfl

/-- The same signed window sum may be taken in the receiver's UV-order
index after summing over the independently coloured source slots. -/
theorem routeB_dividedSeedOrder_hasSum_of_markedUVRows
    (w : Window) (g : ℝ) (c : Fin 3 → Bool → ℂ) (top : NativeUVC3TopDilation)
    {f m : ℕ} (hf : 0 < f) (β : Fin f → SelectedPlaneLeg) (col : Fin m → Fin 3)
    (hβ : ∀ l, (β l).2 = JetMultiIndex.zero) (N : ℕ) (E : Set (Pos f m)) (v : ℂ)
    (hRows : HasSum (fun p : ℕ × (Fin m → ℤˣ) => finiteWindowMarkedUVRow w g top N hf
      (fun i χ => c (col i) (decide (χ = 1))) (Prod.fst ∘ β) p.1 p.2 E) v) :
    HasSum (fun r : ℕ => (1 + zAt w g 0)⁻¹ ^ (f / 2) *
      seedOrder w.D g c top β col (.inl ⟨0,hf⟩) r E w.L w.pos N) v := by
  apply hRows.prod_fiberwise
  intro r
  rw [← routeB_markedUVRow_sum_eq_divided_seedOrder w g c top hf β col hβ N r E]
  exact hasSum_fintype _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
