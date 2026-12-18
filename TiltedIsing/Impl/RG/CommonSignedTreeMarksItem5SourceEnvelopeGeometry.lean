-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceCovarianceCheck
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourcePinExchange

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource

/-! # Translation of the paid endpoint cost and the positive local source -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The displacement shared by the ordered source word and its field
positions. Edge directions and repeated source labels are retained. -/
@[expose] def Item5RemainderSlot.translateSources (s : Item5RemainderSlot) (t : Pt) : Item5RemainderSlot :=
  ⟨s.word.map (fun e => item5SourceAt (anchor e + t) e.2), s.degree, s.legs,
    fun i => s.positions i + t⟩

/-- The paid initial endpoint length is invariant under translation.
The minimum value suffices and needs no tie-breaking choice of tree. -/
theorem item5_positionTreeLength_translate {n : ℕ} (s : ℝ) (x : Fin n → Pt) (t : Pt) :
    conditionalRGPositionTreeLength s (fun i => x i + t) = conditionalRGPositionTreeLength s x := by
  simp only [conditionalRGPositionTreeLength, conditionalRGPositionTreeCost,
    conditionalRGScaledEdgeLength, Prod.fst_add, Prod.snd_add, Int.cast_add, add_sub_add_right_eq_sub]

private theorem item5_positionTreeLength_cast {n m : ℕ} (s : ℝ) (h : m = n)
    (x : Fin n → Pt) :
    conditionalRGPositionTreeLength s (fun i => x (Fin.cast h i)) =
      conditionalRGPositionTreeLength s x := by
  subst m
  rfl

private theorem item5_append_cast_translate {n m k : ℕ} (h : k = m)
    (x : Fin n → Pt) (y : Fin m → Pt) (t : Pt) :
    Fin.append (fun i => x i + t) (fun i => y (Fin.cast h i) + t) =
      fun i => Fin.append x y (Fin.cast (congrArg (n + ·) h) i) + t := by
  subst k
  funext i
  refine Fin.addCases (fun l => ?_) (fun l => ?_) i <;>
    simp only [Fin.cast_refl, id_eq, Fin.append_left, Fin.append_right]

/-- The internal endpoint weight on the actual slot, including all
allocated edges, is unchanged by the source translation. -/
theorem Item5RemainderSlot.endpointLinks_weight_translate (u : Item5RemainderSlot)
    (D : KernelChart) (τ : ℝ) (keep : List (Option ℕ) → Prop) (tags : List (Option ℕ)) (t : Pt) :
    Item5AddressFamily.allSegmentsWeight D τ keep tags []
        ((u.translateSources t).endpointLinks (infraredScale D.shell 0)) =
      Item5AddressFamily.allSegmentsWeight D τ keep tags []
        (u.endpointLinks (infraredScale D.shell 0)) := by
  let s := infraredScale D.shell 0
  let h : (u.translateSources t).word.length = u.word.length :=
    List.length_map (as := u.word) (fun e => item5SourceAt (anchor e + t) e.2)
  have ha (i : Fin (u.translateSources t).word.length) :
      anchor ((u.translateSources t).word.get i) = anchor (u.word.get (Fin.cast h i)) + t := by
    let shift := fun e : CoefficientRgEdge => item5SourceAt (anchor e + t) e.2
    have hi : i.val < (u.word.map shift).length := i.isLt
    change anchor ((u.word.map shift)[i.val]'hi) = anchor (u.word.get (Fin.cast h i)) + t
    rw [List.getElem_map]
    exact item5SourceAt_anchor _ _
  have hx : (u.translateSources t).endpointPositions =
      fun i => u.endpointPositions (Fin.cast (congrArg (u.degree + ·) h) i) + t := by
    simp only [endpointPositions, ha]
    exact item5_append_cast_translate h u.positions (fun i => anchor (u.word.get i)) t
  have hlen :
      conditionalRGPositionTreeLength (infraredScale D.shell 0) (u.translateSources t).endpointPositions =
        conditionalRGPositionTreeLength (infraredScale D.shell 0) u.endpointPositions :=
    (congrArg (conditionalRGPositionTreeLength s) hx).trans
      ((item5_positionTreeLength_translate s (fun i =>
        u.endpointPositions (Fin.cast (congrArg (u.degree + ·) h) i)) t).trans
        (item5_positionTreeLength_cast s _ u.endpointPositions))
  simp only [Item5AddressFamily.allSegmentsWeight, Item5RemainderSlot.endpointLinks_sum, hlen]

/-- An on-site source insertion is equivariant in position whenever the
flavor coefficients at the two edges agree. Constant schedules satisfy
the latter condition, including their signed chronological change. -/
theorem item5_sourceLocal_translate_of_coefficients (e f : CoefficientRgEdge)
    (a : Fin 2 → Fin 2 → ℂ) (t : Pt) (hf : anchor f = anchor e + t)
    (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt) :
    sourceLocal f a n l (fun i => x i + t) = sourceLocal e a n l x := by
  classical
  by_cases hn : n = 2
  · subst n
    simp only [sourceLocal, liftBilinear, sourceRGRawSector, dite_true, hf,
      add_sub_add_right_eq_sub]
  · simp [sourceLocal, liftBilinear, sourceRGRawSector, hn]

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The shell-zero positive endpoint in the actual occurrence family
has a translation-invariant weighted mass on every cutoff. -/
theorem addressRemainder_zero_positive_recenter (X : Item5PrimitivePrefix D)
    (hX : SourceTranslation D.p X.initial)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n m : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (e : Fin (m + 1) → CoefficientRgEdge) (t : Pt) :
    let u : Item5RemainderSlot := ⟨List.ofFn e, n, a, x⟩
    (X.addressRemainder 0 (u.translateSources t)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainder 0 u).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  intro u
  let f : Fin (m + 1) → CoefficientRgEdge := fun k => item5SourceAt (anchor (e k) + t) (e k).2
  have hs : (u.translateSources t).word = List.ofFn f := by
    rw [Item5RemainderSlot.translateSources, List.map_ofFn]
    rfl
  have h := hX m e f t (fun k => ⟨rfl, item5SourceAt_anchor _ _⟩) n a x
  have he : u.word ≠ [] := by simp [u, List.ofFn_succ]
  have hf : (u.translateSources t).word ≠ [] := by rw [hs]; simp [List.ofFn_succ]
  have hval : (u.translateSources t).read ⟨X.ordinary, X.initial⟩ =
      u.read ⟨X.ordinary, X.initial⟩ * renormalizedLatticeCharacter (jetWordMomentum D.p a) t := by
    unfold Item5RemainderSlot.read Item5CenteredState.remainder
    rw [hs, List.ofFn_succ]
    simpa only [u, Item5RemainderSlot.translateSources, List.ofFn_succ, Function.comp_def] using h
  rw [addressRemainder, ite_eq_right hf, addressRemainder, ite_eq_right he]
  simp only [Item5AddressFamily.cutoffMass,
    Item5AddressFamily.withEndpointLinks, Item5AddressFamily.single, List.append_nil,
    Fintype.sum_unique, u.endpointLinks_weight_translate, hval, ← ofReal_norm, norm_mul,
    renormalizedLatticeCharacter_norm, mul_one]

/-- The actual signed initial endpoint change has the same weighted
translation law. Both sides price the internal endpoint tree at shell zero. -/
theorem addressRemainderChange_zero_positive_recenter (X Y : Item5PrimitivePrefix D)
    (hX : SourceTranslation D.p X.initial) (hY : SourceTranslation D.p Y.initial)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) {n m : ℕ}
    (a : Fin n → JetLeg) (x : Fin n → Pt) (e : Fin (m + 1) → CoefficientRgEdge) (t : Pt) :
    let u : Item5RemainderSlot := ⟨List.ofFn e, n, a, x⟩
    (X.addressRemainderChange Y 0 (u.translateSources t)).cutoffMass F
        (Item5AddressFamily.allSegmentsWeight D τ keep) =
      (X.addressRemainderChange Y 0 u).cutoffMass F (Item5AddressFamily.allSegmentsWeight D τ keep) := by
  intro u
  let f : Fin (m + 1) → CoefficientRgEdge := fun k => item5SourceAt (anchor (e k) + t) (e k).2
  have hs : (u.translateSources t).word = List.ofFn f := by
    rw [Item5RemainderSlot.translateSources, List.map_ofFn]
    rfl
  have h := item5_sourceTranslation_sub hX hY m e f t (fun k => ⟨rfl, item5SourceAt_anchor _ _⟩) n a x
  have hval :
      (u.translateSources t).read ⟨Y.ordinary, Y.initial⟩ -
        (u.translateSources t).read ⟨X.ordinary, X.initial⟩ =
      (u.read ⟨Y.ordinary, Y.initial⟩ - u.read ⟨X.ordinary, X.initial⟩) *
        renormalizedLatticeCharacter (jetWordMomentum D.p a) t := by
    unfold Item5RemainderSlot.read Item5CenteredState.remainder
    rw [hs, List.ofFn_succ]
    simpa only [u, Item5RemainderSlot.translateSources, List.ofFn_succ, Function.comp_def] using h
  simp only [addressRemainderChange, Item5AddressFamily.cutoffMass,
    Item5AddressFamily.withEndpointLinks, Item5AddressFamily.single, List.append_nil,
    Fintype.sum_unique, u.endpointLinks_weight_translate, hval, ← ofReal_norm, norm_mul,
    renormalizedLatticeCharacter_norm, mul_one]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
