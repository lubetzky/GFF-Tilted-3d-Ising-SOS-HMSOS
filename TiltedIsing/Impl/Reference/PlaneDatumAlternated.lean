-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRetainedVanishing
import Mathlib.Tactic

/-! # The plane rows of one lattice datum, colour-robust, and their alternation over the output

Step (b4-datum). `planeRows_readout_eq_latticeDatum_colour` is
`planeRows_readout_eq_latticeDatum_uniform` with the plane colour leaf `planeColourLeaf` at the
output instead of the bare readout: the identity holds for every output label tuple `α`, since if
the retained plane colours do not match, both sides vanish
(`latticeRoutedSumT_exchRelabel_eq_zero_of_unmatched`). `planeOutputTerm` is the signed
permutation sum of the output leaves and `planeOutputTerm_eq_latticeAlternated` states that it is
the alternation of the lattice routed sum of the datum: the retained order `κt` is absorbed by the
alternation. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section Colour

variable {r : ℕ} {d : Fin (r + 1) → ℕ} {β : ∀ v, Fin (d v + 2) → Bool × Bool}

theorem planeRows_readout_eq_latticeDatum_colour
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2))
    (U : ∀ v, VectorMeasure ((Fin (d v + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (dirs : ∀ v, Fin (d v + 2) → List (Fin 2))
    (anchor : Fin K.degree ⊕ Fin 0) (factor : ℂ) (root : Fin (r + 1))
    (hint : ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex
        K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => d v + 2) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (β v)) :
    ∃ κt : Equiv.Perm (Fin K.degree), ∀ (α : Fin K.degree → Fin 4) (u : Fin K.degree → ℝ × ℝ)
      (hκ : ∑ k, planeRetainedMomenta α u k = 0)
      (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0),
      jetKernelOneStepDatumNormalization (planeLatticeDatum K π' hfe).family *
          planeColourLeaf (r := 0) (f := fun _ => K.degree) (v := 0) D K.colors
            (planeHistoryRowSum D g j K.occurrences K.pick root
              (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
              (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
              (noSource r) anchor U factor)
            (K.directions dirs) α u =
        (factor * (Equiv.Perm.sign κt : ℂ)) *
          ((planeLatticeDatum K π' hfe).family.wickSign *
            (((∏ v, Equiv.Perm.sign (π' v) : ℤˣ) : ℤ) : ℂ)) *
          (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
              K.pairs) *
            latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
              (planeLatticeDatum K π' hfe).family
              (fun i => α (κt (finCongr (planeLatticeDatum_external K π' hfe) i)))
              (fun i => u (κt (finCongr (planeLatticeDatum_external K π' hfe) i)))
              d (planeLatticeDatum_length K π' hfe)
              (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
                planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
                  (fun x : Fin (d v + 2) => β' ((π' v).symm x))
                  (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
              (fun _ _ => True)) := by
  obtain ⟨κb, κw, κt, hheq, hsign⟩ := planeLatticeDatum_wickSign K π' hfe
  refine ⟨κt, ?_⟩
  intro α u hκ hcons
  have ht0 : 0 < K.degree := K.degree_pos
  have ht0' := planeLatticeDatum_external_pos K π' hfe
  have hext := planeLatticeDatum_external K π' hfe
  have hpairs := planeLatticeDatum_pairs K π' hfe
  have hdE : ∀ v, ((exchangedFamily (relabelledFamily K.occurrences κb κw κt)).words v).length =
      d v + 2 := fun v => by
    change (((K.occurrences.words v).map _).map _).length = _
    simp [K.occurrences_words]
  have hdD := planeLatticeDatum_length K π' hfe
  have hd' : ∀ v, ((permuteWords (planeLatticeDatum K π' hfe).family
      (planeWordPerm K π' hfe)).words v).length = d v + 2 := fun v => by
    rw [permuteWords_length, hdD]
  have hint' : ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex
      K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => d v + 2) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H
            ((relabelledFamily K.occurrences κb κw κt).owner
              (Fin.natAdd (K.pairs + K.pairs) ⟨0, ht0⟩)) p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))) := by
    intro H
    have e := planeHistoryDensity_placement_root_independent (src := fun _ => 0) D g j K.occurrences K.pick
      (fun i => K.pick_black_vertex i) (fun i => K.pick_white_vertex i) H root
      ((relabelledFamily K.occurrences κb κw κt).owner (Fin.natAdd (K.pairs + K.pairs) ⟨0, ht0⟩))
      (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
      (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs factor
    rw [← e]
    exact hint H
  have hdn : jetKernelOneStepDatumNormalization (planeLatticeDatum K π' hfe).family =
      jetKernelOneStepDatumNormalization
        (exchangedFamily (relabelledFamily K.occurrences κb κw κt)) :=
    datumNormalization_of_lengths hext _ _ (fun v => (hdD v).trans (hdE v).symm)
  have h1 := latticeRoutedSumT_heq D z j hpairs hext ht0 ht0'
    (exchangedFamily (relabelledFamily K.occurrences κb κw κt))
    (permuteWords (planeLatticeDatum K π' hfe).family (planeWordPerm K π' hfe)) hheq
    (α ∘ κt) (fun i => α (κt (finCongr hext i))) (heq_comp_finCongr hext (α ∘ κt))
    (u ∘ κt) (fun i => u (κt (finCongr hext i))) (heq_comp_finCongr hext (u ∘ κt)) d hdE hd'
    (fun v β' ℓ => planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
      (fun x => β' (Fin.cast rfl x)) (fun x => ℓ (Fin.cast rfl x)))
    (fun _ _ => True)
  have h2 := latticeRoutedSumT_permuteWords D z j ht0' (planeLatticeDatum K π' hfe).family
    (planeWordPerm K π' hfe) (fun i => α (κt (finCongr hext i)))
    (fun i => u (κt (finCongr hext i))) d hdD hd'
    (fun v β' ℓ => planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
      (fun x => β' (Fin.cast rfl x)) (fun x => ℓ (Fin.cast rfl x)))
    (fun _ _ => True)
  have hF : (fun (v : Fin (r + 1)) (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
      planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
        (fun x => (β' ∘ wordPosPerm (planeWordPerm K π' hfe) d hdD v) (Fin.cast rfl x))
        (fun x => (ℓ ∘ wordPosPerm (planeWordPerm K π' hfe) d hdD v) (Fin.cast rfl x))) =
      (fun (v : Fin (r + 1)) (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
        planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
          (fun x : Fin (d v + 2) => β' ((π' v).symm x))
          (fun x : Fin (d v + 2) => ℓ ((π' v).symm x))) := by
    funext v β' ℓ
    rw [wordPosPerm_planeWordPerm]
    rfl
  have h3 := h2.trans (congrArg (fun F => latticeRoutedSumT D z j ht0'
    (planeLatticeDatum K π' hfe).family (fun i => α (κt (finCongr hext i)))
    (fun i => u (κt (finCongr hext i))) d hdD F (fun _ _ => True)) hF)
  have h4 := h1.symm.trans h3
  by_cases hretc : ∀ a, β (K.pick (.inr (.inr a))).1 (K.pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a)
  · have hPL := planeRows_readout_eq_latticeRoutedT D g z j hzj hz ht0 K.occurrences K.pick
        (fun i => K.pick_black_vertex i) (fun i => K.pick_white_vertex i)
        (fun v => K.occurrences_words v) (fun a => K.pick_retained_vertex a) κb κw κt d (fun v => rfl)
        hdE α u U dirs β (fun i => K.colour_black i) (fun i => K.colour_white i) hretc anchor factor
        root hint' hκ hcons hflav
    have hLHS : planeColourLeaf (r := 0) (f := fun _ => K.degree) (v := 0) D K.colors
        (planeHistoryRowSum D g j K.occurrences K.pick root
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          (noSource r) anchor U factor)
        (K.directions dirs) α u =
        (∏ a : Fin K.degree, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
              (planeRetainedMomenta α u (.inl a))
              (dirs (K.pick (.inr (.inr a))).1 (K.pick (.inr (.inr a))).2)) *
            ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
              (planeRetainedMomenta α u) x
              ∂[ContinuousLinearMap.mul ℝ ℂ;
                planeHistoryRowSum D g j K.occurrences K.pick root
                  (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
                  (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
                  (noSource r) anchor U factor] := by
      unfold planeColourLeaf
      have hm : ∀ x : Fin ((fun _ : Fin (0 + 1) => K.degree) 0),
          planeColourOfLabel D (α x) = K.colors x := fun a => (hretc a).symm
      rw [if_pos hm]
      rfl
    rw [hLHS, hdn, hPL, ← hsign, card_ne_eq]
    congr 3
  · have h0 := latticeRoutedSumT_exchRelabel_eq_zero_of_unmatched D z j ht0 K.occurrences K.pick
      (fun v => K.occurrences_words v) κb κw κt d (fun v => rfl) hdE α u U dirs
      (fun v => β v) hretc
    have hL0 : planeColourLeaf (r := 0) (f := fun _ => K.degree) (v := 0) D K.colors
        (planeHistoryRowSum D g j K.occurrences K.pick root
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
          (noSource r) anchor U factor)
        (K.directions dirs) α u = 0 := by
      unfold planeColourLeaf
      rw [if_neg]
      intro h
      exact hretc fun a => (h a).symm
    rw [hL0, mul_zero]
    have h5 := h4.symm.trans h0
    rw [h5]
    simp

/-- The signed permutation sum of the output leaves of a block: the plane side of the alternation
of an output kernel. -/
@[expose] noncomputable def planeOutputTerm (D : AdaptedInfraredCutoffData) {N : ℕ}
    (col : Fin N → Bool × Bool) (rows : VectorMeasure ((Fin N ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : Fin N → List (Fin 2)) (α : Fin N → Fin 4) (u : Fin N → ℝ × ℝ) : ℂ :=
  ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
    planeColourLeaf (r := 0) (f := fun _ => N) (v := 0) D col rows dirs (fun x => α (π x))
      (fun x => u (π x))

theorem planeOutputTerm_eq_latticeAlternated
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2))
    (U : ∀ v, VectorMeasure ((Fin (d v + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (dirs : ∀ v, Fin (d v + 2) → List (Fin 2))
    (anchor : Fin K.degree ⊕ Fin 0) (factor : ℂ) (root : Fin (r + 1))
    (hint : ∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex
        K.occurrences.whiteVertex,
      Integrable (fun p : PlacedBlocks (fun v => d v + 2) (fun _ => 0) ×
          (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j K.occurrences K.pick
          (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
          (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hflav : ∀ v, PlaneFlavourNeutral D (β v))
    (α : Fin K.degree → Fin 4) (u : Fin K.degree → ℝ × ℝ)
    (hκ : ∑ k, planeRetainedMomenta α u k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0) :
    jetKernelOneStepDatumNormalization (planeLatticeDatum K π' hfe).family *
        planeOutputTerm D K.colors
          (planeHistoryRowSum D g j K.occurrences K.pick root
            (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
            (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
            (noSource r) anchor U factor)
          (K.directions dirs) α u =
      factor * ((planeLatticeDatum K π' hfe).family.wickSign *
          (((∏ v, Equiv.Perm.sign (π' v) : ℤˣ) : ℤ) : ℂ)) *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
            K.pairs) *
          ∑ π : Equiv.Perm (Fin K.degree), (Equiv.Perm.sign π : ℂ) *
            latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
              (planeLatticeDatum K π' hfe).family
              (fun i => α (π (finCongr (planeLatticeDatum_external K π' hfe) i)))
              (fun i => u (π (finCongr (planeLatticeDatum_external K π' hfe) i)))
              d (planeLatticeDatum_length K π' hfe)
              (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
                planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
                  (fun x : Fin (d v + 2) => β' ((π' v).symm x))
                  (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
              (fun _ _ => True)) := by
  obtain ⟨κt, H⟩ := planeRows_readout_eq_latticeDatum_colour D g z j hzj hz K π' hfe U dirs anchor
    factor root hint hflav
  have hπ : ∀ π : Equiv.Perm (Fin K.degree),
      (∑ k, planeRetainedMomenta (α ∘ π) (u ∘ π) k = 0) ∧
        ∑ i, infraredPhysicalMomenta D.shell.p (α ∘ π) (u ∘ π) i = 0 := by
    intro π
    refine ⟨?_, ?_⟩
    · rw [planeRetainedMomenta_comp]
      rw [← hκ]
      exact (Equiv.sum_comp (Equiv.sumCongr π (Equiv.refl (Fin 0)))
        (fun k => planeRetainedMomenta α u k))
    · rw [← hcons]
      exact Equiv.sum_comp π (fun i => infraredPhysicalMomenta D.shell.p α u i)
  unfold planeOutputTerm
  rw [Finset.mul_sum]
  have h1 : ∀ π : Equiv.Perm (Fin K.degree),
      jetKernelOneStepDatumNormalization (planeLatticeDatum K π' hfe).family *
        ((Equiv.Perm.sign π : ℂ) * planeColourLeaf (r := 0) (f := fun _ => K.degree) (v := 0) D
          K.colors
          (planeHistoryRowSum D g j K.occurrences K.pick root
            (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
            (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
            (noSource r) anchor U factor)
          (K.directions dirs) (α ∘ π) (u ∘ π)) =
        (Equiv.Perm.sign (π * κt) : ℂ) *
          (factor * ((planeLatticeDatum K π' hfe).family.wickSign *
            (((∏ v, Equiv.Perm.sign (π' v) : ℤˣ) : ℤ) : ℂ)) *
          (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
            ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^
              K.pairs) *
            latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
              (planeLatticeDatum K π' hfe).family
              (fun i => α ((π * κt) (finCongr (planeLatticeDatum_external K π' hfe) i)))
              (fun i => u ((π * κt) (finCongr (planeLatticeDatum_external K π' hfe) i)))
              d (planeLatticeDatum_length K π' hfe)
              (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
                planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
                  (fun x : Fin (d v + 2) => β' ((π' v).symm x))
                  (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
              (fun _ _ => True))) := by
    intro π
    have h := H (α ∘ π) (u ∘ π) (hπ π).1 (hπ π).2
    rw [mul_left_comm, h]
    simp only [Equiv.Perm.sign_mul, Units.val_mul, Int.cast_mul, Function.comp_apply,
      Equiv.Perm.coe_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign κt) with h1 | h1 <;>
      simp only [h1, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg] <;> ring
  refine (Finset.sum_congr rfl (fun π _ => h1 π)).trans ?_
  set Y : ℂ := factor * ((planeLatticeDatum K π' hfe).family.wickSign *
    (((∏ v, Equiv.Perm.sign (π' v) : ℤˣ) : ℤ) : ℂ)) with hY
  set C : ℂ := ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r) *
    ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ K.pairs)
    with hC
  set L : Equiv.Perm (Fin K.degree) → ℂ := fun π =>
    latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
      (planeLatticeDatum K π' hfe).family
      (fun i => α (π (finCongr (planeLatticeDatum_external K π' hfe) i)))
      (fun i => u (π (finCongr (planeLatticeDatum_external K π' hfe) i)))
      d (planeLatticeDatum_length K π' hfe)
      (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
        planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
          (fun x : Fin (d v + 2) => β' ((π' v).symm x))
          (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
      (fun _ _ => True) with hL
  have h2 := Equiv.sum_comp (Equiv.mulRight κt)
    (fun π : Equiv.Perm (Fin K.degree) => (Equiv.Perm.sign π : ℂ) * (Y * (C * L π)))
  simp only [Equiv.coe_mulRight] at h2
  refine h2.trans ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => by ring

end Colour

end TiltedIsing.Impl.Reference.Packet7R1
