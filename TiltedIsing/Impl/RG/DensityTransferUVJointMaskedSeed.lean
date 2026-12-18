-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointEvaluatedRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.SelectedCenteredConnected

/-! # Masked transfer representation of the centered joint UV seed -/

public section

open Filter MeasureTheory
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The positive even transfer words account for every masked coordinate
of the centered cutoff seed. Each retained degree selects a finite
fibre of field-color labels. -/
theorem nativeUVJointCentered_masked_hasSum_of_transferRead
    (w : Window) (g η : ℂ) (ω : Fin 2 → ℤˣ) (n : Fin 2 → ℤ × ℤ)
    (H : Alg (irDim (packet7InitialRadius w.D) w.L))
    (hScalar : scalarPart H = 0) (hParity : parityMap _ H = H)
    (U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) →
      VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius w.D
    let cut (u : Finset (Fin (4 * irDim c w.L))) (N : ℤ) :=
      let mode := nativeUVJointDensityMode w.D g w.L N (ω 0) (ω 1) (n 0) (n 1)
      (basis _).coord u (mode - algebraMap ℂ _ (scalarPart mode))
    let I := Σ f : {f : ℕ // 2 ≤ f ∧ Even f}, Fin f.val → Bool × Bool
    let word (i : I) := finiteWindowTransferWord w i.2 (fun _ => []) n (U i.1.val i.1.property i.2)
    let Q := nativeReceivingLowModeProjection c w.L 0
    (∀ u, Tendsto (cut u) atTop (𝓝 ((basis _).coord u H))) →
    (∀ u (hu : 2 ≤ u.card ∧ Even u.card),
      Tendsto (cut u) atTop
        (𝓝 (η * ∑ β, (basis _).coord u (word ⟨⟨u.card, hu⟩, β⟩)))) →
    ∀ u, HasSum (fun i : I => (basis _).coord u (Q (η • word i))) ((basis _).coord u (Q H)) := by
  classical
  intro c cut I word Q hCut hRead u
  obtain ⟨factor, _, hQ⟩ := coord_receivingProjection c w.L 0 u
  simp only [Q, hQ, map_smul, smul_eq_mul, mul_left_comm η factor]
  apply HasSum.mul_left
  by_cases hu : 2 ≤ u.card ∧ Even u.card
  · let degree : {f : ℕ // 2 ≤ f ∧ Even f} := ⟨u.card, hu⟩
    let embed : (Fin u.card → Bool × Bool) ↪ I :=
      ⟨fun β => ⟨degree, β⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp h).2⟩
    have hZero (i : I) (hi : i ∉ Finset.univ.map embed) :
        η * (basis _).coord u (word i) = 0 := by
      apply mul_eq_zero.mpr
      right
      apply finiteWindowTransferWord_coord_eq_zero_of_card_ne
      intro hiDegree
      have he : degree = i.1 := Subtype.ext hiDegree
      rcases i with ⟨f, β⟩
      change degree = f at he
      subst f
      exact hi (Finset.mem_map.mpr ⟨β, Finset.mem_univ _, rfl⟩)
    have hValue := tendsto_nhds_unique (hCut u) (hRead u hu)
    rw [hValue]
    have hSum : HasSum (fun i => η * (basis _).coord u (word i))
        (∑ i ∈ Finset.univ.map embed, η * (basis _).coord u (word i)) :=
      hasSum_sum_of_ne_finset_zero hZero
    rw [Finset.sum_map, ← Finset.mul_sum] at hSum
    exact hSum
  · have hZero (i : I) : (basis _).coord u (word i) = 0 := by
      apply finiteWindowTransferWord_coord_eq_zero_of_card_ne
      intro h
      exact hu (by simpa only [h] using i.1.property)
    have hValue : (basis _).coord u H = 0 := by
      by_cases hEven : Even u.card
      · have hSmall : ¬ 2 ≤ u.card := fun h => hu ⟨h, hEven⟩
        have hEmpty : u = ∅ := Finset.card_eq_zero.mp (by
          obtain ⟨k, hk⟩ := hEven
          omega)
        simpa only [hEmpty, scalarPart] using hScalar
      · exact coord_eq_zero_of_parity_of_odd (Nat.not_even_iff_odd.mp hEven) hParity
    simp only [hZero, hValue, mul_zero]
    exact hasSum_zero

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
