-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestLimit
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The physical scalar read at a fixed ordered source allocation -/

public section

open MeasureTheory TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- For each full cut shape in the given allocation, combine its placed histories on
the physical word table. The colour word is selected by chirality before the histories
are added. The physical translation test contributes one area factor per shape. -/
theorem routeB_physicalScalarAllocation_eq_of_profileTransport
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j : ℕ)
    (Y : SelectedPlaneWords)
    (cut : Set (SelectedPlaneShape (m := m) (Fin.elim0 : Fin 0 → SelectedPlaneLeg))) :
    let test (χ : Fin m → Bool) (x : Pos 0 m) :=
      ∫ z : Plane, ∏ i, J i (χ i) (z + physical D (x (.inr i)))
    let area : ℂ := ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2
    let read (o : Packet9MarkedOccurrence m) :=
      ∫ᵛ x, (if o.2.1 = packet9MarkedChiralityColour ∘ o.1 then
        packet9MarkedPlaneTest D anchor J o.1 x else 0)
        ∂[ContinuousLinearMap.mul ℝ ℂ; packet9MarkedPlaneOccurrence D g anchor j Y o]
    (∀ χ x, packet9MarkedPlaneTest D anchor J χ x = area * test χ x) →
    (∀ χ, Measurable (test χ) ∧ ∃ C : ℝ, ∀ x, ‖test χ x‖ ≤ C) →
    Summable read →
    (∑' o : {o : Packet9MarkedOccurrence m // o.2.2.1 ∈ cut}, read o.val) =
      ∑' d : cut, area * ∑ χ : Fin m → Bool,
        ∫ᵛ x, test χ x ∂[ContinuousLinearMap.mul ℝ ℂ;
          selectedPlaneOccurrenceRow d.val D g j Y
            (packet9MarkedChiralityColour ∘ χ) (.inr anchor)] := by
  classical
  intro test area read hProfile hBound hSum
  let Fibre := {o : Packet9MarkedOccurrence m // o.2.2.1 ∈ cut}
  let Hist (d : cut) := JetKernelOneStepWickHistories
    (selectedPlaneOccurrenceFamily d.val).blackVertex (selectedPlaneOccurrenceFamily d.val).whiteVertex
  let e : Fibre ≃ Σ d : cut, (Fin m → Bool) × ((Fin m → Fin 3) × Hist d) :=
    { toFun := fun o => ⟨⟨o.val.2.2.1, o.property⟩, o.val.1, o.val.2.1, o.val.2.2.2⟩
      invFun := fun o => ⟨⟨o.2.1, o.2.2.1, o.1.val, o.2.2.2⟩, o.1.property⟩
      left_inv := by rintro ⟨⟨χ, col, d, h⟩, hd⟩; rfl
      right_inv := by rintro ⟨⟨d, hd⟩, χ, col, h⟩; rfl }
  let f (o : Fibre) := read o.val
  have hRead : Summable (f ∘ e.symm) :=
    hSum.comp_injective (Subtype.val_injective.comp e.symm.injective)
  change (∑' o : Fibre, f o) = _
  have hEach (d : cut) : Summable (fun h : (Fin m → Bool) × ((Fin m → Fin 3) × Hist d) =>
      (f ∘ e.symm) ⟨d, h⟩) := hRead.comp_injective (by
        intro h k hk
        cases hk
        rfl)
  rw [← e.symm.tsum_eq f]
  change (∑' o, (f ∘ e.symm) o) = _
  rw [hRead.tsum_sigma' hEach]
  apply tsum_congr
  intro d
  simp only [tsum_fintype, Fintype.sum_prod_type, Function.comp_apply, f, e]
  change (∑ χ : Fin m → Bool, ∑ col : Fin m → Fin 3, ∑ H : Hist d,
    read ⟨χ, col, d.val, H⟩) = _
  have hre (χ : Fin m → Bool) (col : Fin m → Fin 3) (H : Hist d) :
      read ⟨χ, col, d.val, H⟩ =
        if col = packet9MarkedChiralityColour ∘ χ then
          area * ∫ᵛ x, test χ x ∂[ContinuousLinearMap.mul ℝ ℂ;
            packet9MarkedPlaneOccurrence D g anchor j Y ⟨χ, col, d.val, H⟩]
        else 0 := by
    by_cases h : col = packet9MarkedChiralityColour ∘ χ
    · simp only [read, h, ite_true, hProfile,
        referenceTorus_vectorIntegral_const_mul]
    · simp only [read, h, ite_false, VectorMeasure.integral_zero]
  simp_rw [hre]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  have hselect (col : Fin m → Fin 3) :
      (∑ H : Hist d, if col = packet9MarkedChiralityColour ∘ χ then
          area * ∫ᵛ x, test χ x ∂[ContinuousLinearMap.mul ℝ ℂ;
            packet9MarkedPlaneOccurrence D g anchor j Y ⟨χ, col, d.val, H⟩]
        else 0) =
      if col = packet9MarkedChiralityColour ∘ χ then
        area * ∑ H : Hist d, ∫ᵛ x, test χ x ∂[ContinuousLinearMap.mul ℝ ℂ;
          packet9MarkedPlaneOccurrence D g anchor j Y ⟨χ, col, d.val, H⟩]
      else 0 := by
    split <;> simp [*, Finset.mul_sum]
  simp_rw [hselect]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  congr 1
  unfold selectedPlaneOccurrenceRow planeHistoryRowSum
  rw [VectorMeasure.integral_finsetSum_vectorMeasure]
  · rfl
  · intro H _
    let ν := packet9MarkedPlaneOccurrence D g anchor j Y
      ⟨χ, packet9MarkedChiralityColour ∘ χ, d.val, H⟩
    let : IsFiniteMeasure ν.variation := complexMeasure_isFiniteMeasure_variation _
    obtain ⟨hMeas, C, hC⟩ := hBound χ
    change ν.Integrable (test χ)
    exact Integrable.of_bound hMeas.aestronglyMeasurable C (ae_of_all _ hC)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
