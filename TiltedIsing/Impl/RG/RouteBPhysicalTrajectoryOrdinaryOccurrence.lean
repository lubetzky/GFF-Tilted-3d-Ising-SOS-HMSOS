-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryColourGlueMarked
public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedOccurrenceWords

/-! # The setwise row sums of the ordinary occurrences, indexed by occurrences

A row-sum table in source degree zero is indexed by the occurrence shapes at each receiving label;
the conserved cut lemmas index the same sums by the positive occurrences with that label. -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The table equal to `V` in positive receiving degree and zero in degree zero. -/
@[expose] noncomputable def ordV (V : SelectedPlaneWords) : SelectedPlaneWords := by
  classical
  exact fun f n β col => if 0 < f then V f n β col else 0

theorem ordV_pos (V : SelectedPlaneWords) {f n : ℕ} (hf : 0 < f) (β : ReceiverLegs f)
    (col : Fin n → Fin 3) : ordV V f n β col = V f n β col := by
  unfold ordV
  simp [hf]

/-- The shapes at a receiving label are the positive occurrences with that label. -/
theorem occurrence_fibre_hasSum (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U V : SelectedPlaneWords)
    (hV : ∀ {f : ℕ} (hf : 0 < f) (β : ReceiverLegs f) (col : Fin 0 → Fin 3) (E : Set _),
      MeasurableSet E → HasSum (fun d : SelectedPlaneShape (m := 0) β =>
        selectedPlaneOccurrenceRow d D g j U col (.inl ⟨0, hf⟩) E) (V f 0 β col E)) :
    let Occ := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
    let word (x : Occ) : SectorWord 0 := ⟨x.2.1.val, x.2.2.1, x.1⟩
    let occurrence (x : Occ) : VM (word x).1 0 :=
      selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0, x.2.1.property⟩)
    ∀ q : SectorWord 0, ∀ E, MeasurableSet E → HasSum (fun x : word ⁻¹' {q} =>
      (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) x.property) (occurrence x.val)) E)
      (ordV V q.1 0 q.2.1 q.2.2 E) := by
  intro Occ word occurrence q E hE
  obtain ⟨f, β, col⟩ := q
  by_cases hf : 0 < f
  · rw [ordV_pos V hf]
    let j₀ : SelectedPlaneShape (m := 0) β → word ⁻¹' {⟨f, β, col⟩} :=
      fun d => ⟨(col, ⟨⟨f, hf⟩, β, d⟩), rfl⟩
    have hj : Function.Bijective j₀ := by
      refine ⟨fun d d' h => ?_, ?_⟩
      · have h1 := congrArg Subtype.val h
        have h2 := (Prod.mk.inj h1).2
        have h3 := Sigma.mk.inj_iff.mp h2
        have h4 := Sigma.mk.inj_iff.mp (eq_of_heq h3.2)
        exact eq_of_heq h4.2
      · rintro ⟨⟨col', ⟨⟨n, hn⟩, out, d⟩⟩, h⟩
        have h : (⟨n, out, col'⟩ : SectorWord 0) = ⟨f, β, col⟩ := h
        obtain ⟨hn', h2⟩ := Sigma.mk.inj_iff.mp h
        subst hn'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (eq_of_heq h2)
        exact ⟨d, rfl⟩
    refine ((Equiv.ofBijective j₀ hj).hasSum_iff).mp ?_
    convert hV hf β col E hE using 1
    funext d
    rfl
  · have hempty : IsEmpty (word ⁻¹' {⟨f, β, col⟩}) := by
      refine ⟨?_⟩
      rintro ⟨⟨col', ⟨⟨n, hn⟩, out, d⟩⟩, h⟩
      have h : (⟨n, out, col'⟩ : SectorWord 0) = ⟨f, β, col⟩ := h
      have e : n = f := congrArg Sigma.fst h
      exact hf (e ▸ hn)
    have h0 : ordV V f 0 β col = 0 := by
      unfold ordV
      simp [hf]
    rw [h0]
    simpa using hasSum_empty

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
