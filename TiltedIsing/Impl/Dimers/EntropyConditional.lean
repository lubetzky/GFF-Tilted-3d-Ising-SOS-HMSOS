-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.EntropyBoundary
public import TiltedIsing.Impl.Dimers.EntropySpecific
import Mathlib.Tactic

/-!
# Conditioning on the entropy-square boundary

The interior matching is encoded by an optional orientation at each square vertex;
`none` means the vertex was removed. The crossing record stores the optional orientation
at each potential boundary vertex. These are finite encodings of the source's `M` and `η`,
including crossings incident to white vertices (the proof of Lemma 5.3 [`lem:entropy-patch`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory
open TiltedIsing.Impl.Lozenge

/-- Optional orientations carry the discrete sigma algebra, as finite edge data. -/
instance entropyOptionalOrientationMeasurableSpace : MeasurableSpace (Option (Fin 3)) := ⊤

instance entropyOptionalOrientationDiscrete : DiscreteMeasurableSpace (Option (Fin 3)) := ⟨fun _ => trivial⟩

/-- The matching inside `D(η)`, recorded with its actual vertex positions. -/
@[expose] noncomputable def entropyInteriorRecord (L : ℕ) (T : PlaneHoneycombMatching) :
    entropySquare L → Option (Fin 3) := fun v =>
  if T.mate v.1 ∈ entropySquare L then some (T.val v.1) else none

/-- The boundary-crossing edge set as an optional orientation at each inside endpoint.
There are no crossings at vertices assigned `none`. -/
@[expose] noncomputable def entropyBoundaryRecord (L : ℕ) (T : PlaneHoneycombMatching) :
    entropyBoundary L → Option (Fin 3) := fun v =>
  if v.1 ∈ entropySquare L ∧ T.mate v.1 ∉ entropySquare L then some (T.val v.1) else none

theorem measurable_entropyInteriorRecord (L : ℕ) : Measurable (entropyInteriorRecord L) := by
  classical
  apply measurable_pi_iff.mpr
  intro v
  let f : Fin 3 → Option (Fin 3) := fun i =>
    if lozengeNeighbor v.1 i ∈ entropySquare L then some i else none
  exact (measurable_of_countable f).comp
    ((measurable_pi_apply v.1).comp measurable_subtype_coe)

theorem measurable_entropyBoundaryRecord (L : ℕ) : Measurable (entropyBoundaryRecord L) := by
  classical
  apply measurable_pi_iff.mpr
  intro v
  let f : Fin 3 → Option (Fin 3) := fun i =>
    if v.1 ∈ entropySquare L ∧ lozengeNeighbor v.1 i ∉ entropySquare L then some i else none
  exact (measurable_of_countable f).comp
    ((measurable_pi_apply v.1).comp measurable_subtype_coe)

/-- Decode the actual crossing-edge set; thus the finite optional-orientation record is
an encoding of `η`, rather than additional boundary information. -/
theorem entropyCrossings_eq_of_boundaryRecord_eq (L : ℕ) (T U : PlaneHoneycombMatching)
    (h : entropyBoundaryRecord L T = entropyBoundaryRecord L U) :
    entropyCrossings L T = entropyCrossings L U := by
  classical
  have hsub (V W : PlaneHoneycombMatching)
      (hh : entropyBoundaryRecord L V = entropyBoundaryRecord L W) :
      entropyCrossings L V ⊆ entropyCrossings L W := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hv,hout⟩ := Finset.mem_filter.mp hv
    have hb := entropyCrossing_boundary L V v hv hout
    have hc := congrFun hh ⟨v,hb⟩
    change (if v ∈ entropySquare L ∧ V.mate v ∉ entropySquare L then some (V.val v) else none) =
      (if v ∈ entropySquare L ∧ W.mate v ∉ entropySquare L then some (W.val v) else none) at hc
    rw [if_pos (show v ∈ entropySquare L ∧ V.mate v ∉ entropySquare L from ⟨hv,hout⟩)] at hc
    split_ifs at hc with hw
    · have hi : V.val v = W.val v := Option.some.inj hc
      refine Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hv,hw.2⟩, ?_⟩
      change (v, lozengeNeighbor v (W.val v)) = (v,lozengeNeighbor v (V.val v))
      rw [hi]
  exact Finset.Subset.antisymm (hsub T U h) (hsub U T h.symm)

/-- The crossing-edge set also determines the optional boundary record. Thus the two
representations of the source boundary datum have exactly the same information. -/
theorem entropyBoundaryRecord_eq_of_crossings_eq (L : ℕ) (T U : PlaneHoneycombMatching)
    (h : entropyCrossings L T = entropyCrossings L U) :
    entropyBoundaryRecord L T = entropyBoundaryRecord L U := by
  classical
  have hstep (V W : PlaneHoneycombMatching)
      (hh : entropyCrossings L V = entropyCrossings L W) (v : HexVertex)
      (hv : v ∈ entropySquare L ∧ V.mate v ∉ entropySquare L) :
      (v ∈ entropySquare L ∧ W.mate v ∉ entropySquare L) ∧ V.val v = W.val v := by
    have he : (v,V.mate v) ∈ entropyCrossings L V :=
      Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr hv,rfl⟩
    rw [hh] at he
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp he
    have hwv : w = v := congrArg Prod.fst he
    subst w
    have hm : W.mate v = V.mate v := congrArg Prod.snd he
    exact ⟨Finset.mem_filter.mp hw, (entropyNeighbor_injective v hm).symm⟩
  funext v
  by_cases hv : v.1 ∈ entropySquare L ∧ T.mate v.1 ∉ entropySquare L
  · obtain ⟨hu,he⟩ := hstep T U h v.1 hv
    simp [entropyBoundaryRecord, hv, hu, he]
  · have hu : ¬(v.1 ∈ entropySquare L ∧ U.mate v.1 ∉ entropySquare L) :=
      fun hu => hv (hstep U T h.symm v.1 hu).1
    simp [entropyBoundaryRecord, hv, hu]

/-- The finite records `(M,η)` determine the sampled matching throughout the square. -/
theorem entropyInterior_boundary_determine (L : ℕ) (T U : PlaneHoneycombMatching)
    (hM : entropyInteriorRecord L T = entropyInteriorRecord L U)
    (hη : entropyBoundaryRecord L T = entropyBoundaryRecord L U) :
    ∀ v ∈ entropySquare L, T.val v = U.val v := by
  classical
  apply entropySquare_data_determined L T U (entropyCrossings_eq_of_boundaryRecord_eq L T U hη)
  intro v hv
  have hh := congrFun hM ⟨v, ((mem_entropyInterior L T v).mp hv).1⟩
  change (if T.mate v ∈ entropySquare L then some (T.val v) else none) =
    (if U.mate v ∈ entropySquare L then some (U.val v) else none) at hh
  rw [if_pos ((mem_entropyInterior L T v).mp hv).2] at hh
  split_ifs at hh with hi
  · exact Option.some.inj hh

/-- The law of the joint interior/boundary record. -/
@[expose] noncomputable def entropyJointLaw (μ : Measure PlaneHoneycombMatching) (L : ℕ) :
    ((entropySquare L → Option (Fin 3)) × (entropyBoundary L → Option (Fin 3))) → ℝ :=
  finiteRecordLaw μ (fun T => (entropyInteriorRecord L T, entropyBoundaryRecord L T))

/-- Conditional entropy of the interior matching given its boundary crossings. -/
@[expose] noncomputable def entropyInteriorGivenBoundary
    (μ : Measure PlaneHoneycombMatching) (L : ℕ) : ℝ :=
  recordEntropy μ (fun T => (entropyInteriorRecord L T, entropyBoundaryRecord L T)) -
    recordEntropy μ (entropyBoundaryRecord L)

/-- The number of removed vertices of either color is bounded by the absolute boundary
budget. The bound is sample-independent and weight-independent. -/
theorem entropyInterior_removed_card_le (L : ℕ) (T : PlaneHoneycombMatching) (c : Bool) :
    (((entropySquare L \ entropyInterior L T).filter fun v => v.2 = c).card) ≤ 8*L := by
  classical
  apply (Finset.card_le_card (show
    ((entropySquare L \ entropyInterior L T).filter fun v => v.2 = c) ⊆ entropyBoundary L from ?_)).trans
      (entropyBoundary_card_le L)
  intro v hv
  have hvD := (Finset.mem_filter.mp hv).1
  obtain ⟨hvQ,hvD⟩ := Finset.mem_sdiff.mp hvD
  apply entropyCrossing_boundary L T v hvQ
  intro hin
  exact hvD ((mem_entropyInterior L T v).mpr ⟨hvQ,hin⟩)

/-- The black-vertex block record is a deterministic function of the two finite records. -/
theorem entropyJoint_dominates_block (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (L : ℕ) :
    matchingRectangleEntropy μ L L ≤
      recordEntropy μ (fun T => (entropyInteriorRecord L T, entropyBoundaryRecord L T)) := by
  classical
  have hQ (v : entropyRectangle L L) : v.1 ∈ entropySquare L := by
    have hv := (mem_entropyRectangle L L v.1).mp v.2
    exact (mem_entropySquare_iff L v.1).mpr ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1⟩
  let f : ((entropySquare L → Option (Fin 3)) × (entropyBoundary L → Option (Fin 3))) →
      (entropyRectangle L L → Fin 3) := fun z v =>
    (z.1 ⟨v.1,hQ v⟩).getD
      (if hb : v.1 ∈ entropyBoundary L then (z.2 ⟨v.1,hb⟩).getD 0 else 0)
  have he : matchingRecord (entropyRectangle L L) = f ∘
      (fun T => (entropyInteriorRecord L T, entropyBoundaryRecord L T)) := by
    funext T v
    by_cases hi : T.mate v.1 ∈ entropySquare L
    · simp [f, entropyInteriorRecord, hi, matchingRecord]
    · have hb := entropyCrossing_boundary L T v.1 (hQ v) hi
      simp [f, entropyInteriorRecord, entropyBoundaryRecord, hi, hb, hQ v, matchingRecord]
  unfold matchingRectangleEntropy matchingRecordEntropy
  rw [he]
  exact recordEntropy_comp_le μ _
    ((measurable_entropyInteriorRecord L).prodMk (measurable_entropyBoundaryRecord L)) f

/-- Recording at most `8L` optional orientations costs at most `8L log 4` nats. -/
theorem entropyBoundaryRecord_entropy_le (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] (L : ℕ) :
    recordEntropy μ (entropyBoundaryRecord L) ≤ (8*Real.log 4)*L := by
  have h := shannonEntropy_le_log_card
    (finiteRecordLaw_isProbability μ _ (measurable_entropyBoundaryRecord L))
  have he : recordEntropy μ (entropyBoundaryRecord L) ≤
      (entropyBoundary L).card * Real.log 4 := by
    simpa [recordEntropy, Fintype.card_fun, Real.log_pow] using h
  calc
    _ ≤ (entropyBoundary L).card * Real.log 4 := he
    _ ≤ (8*L : ℕ) * Real.log 4 := by
      gcongr
      exact_mod_cast entropyBoundary_card_le L
    _ = _ := by push_cast; ring

end TiltedIsing.Impl.Dimers

end
