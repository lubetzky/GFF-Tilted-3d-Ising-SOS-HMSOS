-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRoutedSumT
import Mathlib.Tactic

/-! # The plane rows of one lattice datum

Step (b4-datum). For the lattice datum `planeLatticeDatum K π'` of a plane datum
`(K, π')`, the plane rows of `(K.occurrences, K.pick)` read out against the retained test are,
up to explicit constants and the retained sign, the sum over the matchings and the line flavours
of the lattice routed integrals of the lattice family of the datum, with the plane leaf symbol
read in the order of `π'` as the leaf of each vertex. CONDITIONAL on the finite-mass input `hint`
for `(K.occurrences, K.pick)`, on `hκ`, `hcons` and on the flavour neutrality of the plane labels,
exactly as `planeRows_readout_eq_latticeRouted_of_relabel_anyRoot`. -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section PlaneT

variable {r q t : ℕ} {f : Fin (r + 1) → ℕ}

/-- `planeRows_readout_eq_latticeRouted_of_relabel_anyRoot` for a retained word of positive degree
`t` (the lattice routed sum `latticeRoutedSumT` replaces the sum of routed integrals). -/
theorem planeRows_readout_eq_latticeRoutedT
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (ht0 : 0 < t)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ i, (pick (.inl i)).1 = A.blackVertex i)
    (hw : ∀ i, (pick (.inr (.inl i))).1 = A.whiteVertex i)
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q t (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (κb κw : Equiv.Perm (Fin q)) (κt : Equiv.Perm (Fin t))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2)
    (hd : ∀ v, ((exchangedFamily (relabelledFamily A κb κw κt)).words v).length = d v + 2)
    (α : Fin t → Fin 4) (u : Fin t → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (col : ∀ v, Fin (f v) → Bool × Bool)
    (hblk : ∀ i : Fin q, (col (pick (.inl i)).1 (pick (.inl i)).2).2 = true)
    (hwht : ∀ i : Fin q, (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).2 = false)
    (hretc : ∀ a, col (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
    (anchor : Fin t ⊕ Fin 0) (factor : ℂ) (root : Fin (r + 1))
    (hint : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        1 * (factor * planeHistoryDensityAt D g j A pick
          (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
          (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H
            ((relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) ⟨0, ht0⟩)) p.1 p.2)))
        ((referenceUV_coefficientProduct U).variation.prod
          (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))))
    (hκ : ∑ k, planeRetainedMomenta α u k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hflav : ∀ v, PlaneFlavourNeutral D (col v)) :
    jetKernelOneStepDatumNormalization (exchangedFamily (relabelledFamily A κb κw κt)) *
        ((∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u) x
            ∂[ContinuousLinearMap.mul ℝ ℂ;
              planeHistoryRowSum D g j A pick root
                (fun i => (col (pick (.inl i)).1 (pick (.inl i)).2).1)
                (fun i => (col (pick (.inr (.inl i))).1 (pick (.inr (.inl i))).2).1) dirs
                (noSource r) anchor U factor]) =
      (factor * (Equiv.Perm.sign κt : ℂ)) * (exchangedFamily (relabelledFamily A κb κw κt)).wickSign *
        (((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
            Fintype.card {v : Fin (r + 1) //
              v ≠ (relabelledFamily A κb κw κt).owner (Fin.natAdd (q + q) ⟨0, ht0⟩)}) *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        latticeRoutedSumT D z j ht0 (exchangedFamily (relabelledFamily A κb κw κt))
          (α ∘ κt) (u ∘ κt) d hd
          (fun v β ℓ => planeColourLeaf D (col v) (U v) (dirs v)
            (fun x => β (Fin.cast (hf v) x)) (fun x => ℓ (Fin.cast (hf v) x)))
          (fun _ _ => True)) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [latticeRoutedSumT_succ]
  exact planeRows_readout_eq_latticeRouted_of_relabel_anyRoot D g z j hzj hz A pick hb hw hwords
    hret κb κw κt d hf hd α u U dirs col hblk hwht hretc anchor factor root hint hκ hcons hflav

end PlaneT

section Datum

variable {r : ℕ} {d : Fin (r + 1) → ℕ} {β : ∀ v, Fin (d v + 2) → Bool × Bool}

/-- The datum normalization depends only on the retained degree and the word lengths. -/
theorem datumNormalization_of_lengths {q₁ t₁ q₂ t₂ : ℕ} (ht : t₂ = t₁)
    (A₁ : GaussianOccurrenceFamily (Fin (r + 1)) (q₁ + q₁ + t₁))
    (A₂ : GaussianOccurrenceFamily (Fin (r + 1)) (q₂ + q₂ + t₂))
    (h : ∀ v, (A₂.words v).length = (A₁.words v).length) :
    jetKernelOneStepDatumNormalization A₂ = jetKernelOneStepDatumNormalization A₁ := by
  subst ht
  unfold jetKernelOneStepDatumNormalization
  simp only [h]

theorem planeLatticeDatum_external_pos (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) :
    0 < (planeLatticeDatum K π' hfe).external :=
  lt_of_lt_of_eq K.degree_pos (planeLatticeDatum_external K π' hfe).symm

theorem card_ne_eq (w : Fin (r + 1)) : Fintype.card {v : Fin (r + 1) // v ≠ w} = r := by
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  simp

/-- The plane rows of the pair `(K.occurrences, K.pick)` read out as the lattice routed sum of the
lattice family of the datum `planeLatticeDatum K π'`, with the plane leaf symbol read in the order
of `π'`.  CONDITIONAL on `hint` (finite mass of the placed history densities), `hκ`, `hcons` and
`hflav`; the block orders of the matchings and the retained order are absorbed by `κt`. -/
theorem planeRows_readout_eq_latticeDatum
    (D : AdaptedInfraredCutoffData) (g : ℂ) (z : ℕ → ℂ) (j : ℕ)
    (hzj : z j = nativeStepRatio D g j) (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2))
    (α : Fin K.degree → Fin 4) (u : Fin K.degree → ℝ × ℝ)
    (U : ∀ v, VectorMeasure ((Fin (d v + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (dirs : ∀ v, Fin (d v + 2) → List (Fin 2))
    (hretc : ∀ a, β (K.pick (.inr (.inr a))).1 (K.pick (.inr (.inr a))).2 =
      planeColourOfLabel D (α a))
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
    (hκ : ∑ k, planeRetainedMomenta α u k = 0)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hflav : ∀ v, PlaneFlavourNeutral D (β v)) :
    ∃ κt : Equiv.Perm (Fin K.degree),
      jetKernelOneStepDatumNormalization (planeLatticeDatum K π' hfe).family *
          ((∏ a : Fin K.degree, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
              (planeRetainedMomenta α u (.inl a))
              (dirs (K.pick (.inr (.inr a))).1 (K.pick (.inr (.inr a))).2)) *
            ∫ᵛ x, planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D)
              (planeRetainedMomenta α u) x
              ∂[ContinuousLinearMap.mul ℝ ℂ;
                planeHistoryRowSum D g j K.occurrences K.pick root
                  (fun i => (β (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
                  (fun i => (β (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
                  (noSource r) anchor U factor]) =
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
  have hPL := planeRows_readout_eq_latticeRoutedT D g z j hzj hz ht0 K.occurrences K.pick
    (fun i => K.pick_black_vertex i) (fun i => K.pick_white_vertex i)
    (fun v => K.occurrences_words v) (fun a => K.pick_retained_vertex a) κb κw κt d (fun v => rfl)
    hdE α u U dirs β (fun i => K.colour_black i) (fun i => K.colour_white i) hretc anchor factor
    root hint' hκ hcons hflav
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
  rw [hdn, hPL, ← hsign, card_ne_eq]
  congr 3

/-- The colour mask of a lattice datum on the jet labels of the slots of the word `v`: the label of
the slot `y` is of black parity exactly when the Grassmann colour of the datum at `y` is black. -/
@[expose] def latticeDatumMask {r : ℕ} (c : JetKernelOneStepColorDatum (r + 1)) (v : Fin (r + 1))
    (β' : Fin (c.degree v + 2) → Fin 4) : Prop :=
  ∀ y, (β' y).val % 2 = 0 ↔ c.color v y = true

/-- The plane leaf of the lattice datum of a plane datum is supported in the colour mask of the
datum. -/
theorem planeLatticeLeaf_support_mask (D : AdaptedInfraredCutoffData)
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2)) (v : Fin (r + 1))
    (U : ∀ v, VectorMeasure ((Fin (d v + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (d v + 2) → List (Fin 2))
    (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ)
    (h : ¬ latticeDatumMask (planeLatticeDatum K π' hfe) v β') :
    planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
      (fun x : Fin (d v + 2) => β' ((π' v).symm x))
      (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)) = 0 := by
  unfold planeColourLeaf
  rw [if_neg]
  intro hc
  apply h
  have key : ∀ y : Fin (d v + 2), (β' y).val % 2 = 0 ↔ planeLatticeColor β π' v y = true := by
    intro y
    have hsy : ∀ y : Fin (d v + 2), (π' v).symm (π' v y) = y :=
      fun y => Equiv.symm_apply_apply _ _
    have hy := congrArg Prod.snd (hc (π' v y))
    simp only [planeColourOfLabel, packet7C3NativeModeColour, Bool.not_eq_eq_eq_not] at hy
    simp only [hsy] at hy
    unfold planeLatticeColor
    rw [← hy]
    simp
  exact key

/-- `planeRows_readout_eq_latticeDatum` with the colour mask of the datum. -/
theorem latticeRoutedSumT_datum_mask (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (K : NativePositionRetainedSubset (fun v => d v + 2) β)
    (π' : ∀ v, Equiv.Perm (Fin (d v + 2))) (hfe : ∀ v, Even (d v + 2))
    (U : ∀ v, VectorMeasure ((Fin (d v + 2) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (d v + 2) → List (Fin 2))
    (α : Fin (planeLatticeDatum K π' hfe).external → Fin 4)
    (u : Fin (planeLatticeDatum K π' hfe).external → ℝ × ℝ) :
    latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
        (planeLatticeDatum K π' hfe).family α u d (planeLatticeDatum_length K π' hfe)
        (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
          planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
            (fun x : Fin (d v + 2) => β' ((π' v).symm x))
            (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
        (latticeDatumMask (planeLatticeDatum K π' hfe)) =
      latticeRoutedSumT D z j (planeLatticeDatum_external_pos K π' hfe)
        (planeLatticeDatum K π' hfe).family α u d (planeLatticeDatum_length K π' hfe)
        (fun v (β' : Fin (d v + 2) → Fin 4) (ℓ : Fin (d v + 2) → ℝ × ℝ) =>
          planeColourLeaf (f := fun v => d v + 2) D (v := v) (β v) (U v) (dirs v)
            (fun x : Fin (d v + 2) => β' ((π' v).symm x))
            (fun x : Fin (d v + 2) => ℓ ((π' v).symm x)))
        (fun _ _ => True) :=
  latticeRoutedSumT_mask_true D z j _ _ α u d _ _ _
    (fun v β' ℓ h => planeLatticeLeaf_support_mask D K π' hfe v U dirs β' ℓ h)

end Datum

end TiltedIsing.Impl.Reference.Packet7R1
