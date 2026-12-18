-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopOrderedSymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedTopPlacedGerms
import all TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import all TiltedIsing.Impl.Reference.GMT17NativePlaneRunningRatio
import Mathlib.Tactic

/-! # A normally convergent ordered density for the tested top-shell action -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native Filter MeasureTheory
open scoped BigOperators

/-- A top tree and its relative endpoint translations. -/
abbrev TopRelativePlacement (d : ℕ) := Σ τ : GN 0 d, Fin τ.1 → Position

private abbrev topPlacementChoices {d : ℕ} (i : TopRelativePlacement d) :=
  let slot := PlaneSlot (fun j => (i.1.2 j).degree)
  (Fin (2 * (d + 1)) ↪ slot) × (slot → Fin 4)

private def topCanonicalPlacementEquiv (d : ℕ) :
    TopCanonicalPlacement d ≃ Σ i : TopRelativePlacement d, topPlacementChoices i where
  toFun u := ⟨⟨u.1, u.2.2.2⟩, u.2.1, u.2.2.1⟩
  invFun u := ⟨u.1.1, u.2.1, u.2.2, u.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem norm_topProbeWeight_le_one {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) (w : RootedTopWord d) : ‖topProbeWeight c k w‖ ≤ 1 := by
  classical
  unfold topProbeWeight
  split_ifs
  · simp only [norm_prod, norm_positionCharacter, Finset.prod_const_one, le_refl]
  · simp

private theorem continuous_topProbeWeight {d : ℕ} (c : Fin (2 * (d + 1)) → Fin 4)
    (w : RootedTopWord d) : Continuous (fun k => topProbeWeight c k w) := by
  classical
  unfold topProbeWeight
  split_ifs
  · refine continuous_finsetProd _ fun i _ => ?_
    unfold positionCharacter
    fun_prop
  · exact continuous_const

private noncomputable def topOrderedPlacementSymbol (a : ℝ) {d : ℕ}
    (i : TopRelativePlacement d) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  ((2 * (d + 1)).factorial : ℂ) *
    ∑ choice : topPlacementChoices i,
      let u := (topCanonicalPlacementEquiv d).symm ⟨i, choice⟩
      topProbeWeight c k (topContourPlacementDatum u.1.2 u.2).1 * topPlacedCoefficient a u

private theorem topOrderedPlacementSymbol_torus (a : ℝ) {d : ℕ}
    (i : TopRelativePlacement d) (c : Fin (2 * (d + 1)) → Fin 4)
    (p : FreeMomenta (2 * d + 1)) :
    topOrderedPlacementSymbol a i c (torusConservingMomenta c p) =
      topPlacementFastSymbol a i.1.2 i.2 d c (torusConservingMomenta c p) := by
  classical
  rw [topPlacementFastSymbol_torus_eq_ordered]
  unfold topOrderedPlacementSymbol
  rw [Fintype.sum_prod_type]
  rfl

private theorem continuous_topOrderedPlacementSymbol (a : ℝ) {d : ℕ}
    (i : TopRelativePlacement d) (c : Fin (2 * (d + 1)) → Fin 4) :
    Continuous (topOrderedPlacementSymbol a i c) :=
  (continuous_finsetSum _ fun choice _ =>
    (continuous_topProbeWeight c _).mul continuous_const).const_mul _

private noncomputable def topOrderedPlacementBound (a : ℝ) {d : ℕ}
    (i : TopRelativePlacement d) : ℝ :=
  ((2 * (d + 1)).factorial : ℝ) *
    ∑ choice : topPlacementChoices i,
      let u := (topCanonicalPlacementEquiv d).symm ⟨i, choice⟩
      ‖rootedTopWeight (topContourPlacementDatum u.1.2 u.2).1 * topPlacedCoefficient a u‖

private theorem norm_topOrderedPlacementSymbol_le (a : ℝ) {d : ℕ}
    (i : TopRelativePlacement d) (c : Fin (2 * (d + 1)) → Fin 4)
    (k : Fin (2 * (d + 1)) → Momentum) :
    ‖topOrderedPlacementSymbol a i c k‖ ≤ topOrderedPlacementBound a i := by
  classical
  unfold topOrderedPlacementSymbol topOrderedPlacementBound
  rw [norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, norm_mul, norm_rootedTopWeight]
  exact mul_le_mul_of_nonneg_right ((norm_topProbeWeight_le_one c k _).trans (le_add_of_nonneg_right (norm_nonneg _)))
    (norm_nonneg _)

private theorem topOrderedPlacementBound_summable {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖)) :
    Summable (topOrderedPlacementBound a (d := d)) := by
  have hc := (topPlacedCoefficient_weighted_norm_summable h).comp_injective
    (topCanonicalPlacementEquiv d).symm.injective
  apply (hc.sigma.mul_left ((2 * (d + 1)).factorial : ℝ)).congr
  intro i
  rw [tsum_fintype]
  rfl

private theorem torusPairing_topOrderedPlacementSymbol {a : ℝ} {d : ℕ}
    (i : TopRelativePlacement d) (q : Probe 1 (2 * (d + 1))) :
    torusPairing q (topOrderedPlacementSymbol a i q.color) =
      torusPairing q (topPlacementFastSymbol a i.1.2 i.2 d q.color) := by
  unfold torusPairing
  congr 1
  apply integral_congr_ae
  filter_upwards [] with p
  exact congrArg (fun z => z * ∏ j, (q.packet j).density (torusConservingMomenta q.color p j))
    (topOrderedPlacementSymbol_torus a i q.color p)

/-- The inner placement sum of (6.58), p. 58, exists in degrees two
and four by the rooted bare bound, before any first-step assumption. -/
theorem topFast_hasSum_placements_of_rootedMass {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (τ : GN 0 d) (q : Probe 1 (2 * (d + 1))) :
    HasSum (fun t : Fin τ.1 → Position =>
      torusPairing q (topPlacementFastSymbol a τ.2 t d q.color))
      (∑' t : Fin τ.1 → Position, torusPairing q (topPlacementFastSymbol a τ.2 t d q.color)) := by
  let endpointsCountable : Countable BareEndpoint := bareEndpoint_countable
  let treesCountable : Countable (GN 0 d) :=
    show Countable (Σ s : ℕ, Fin (s + 1) → BareEndpoint) from inferInstance
  let placementsCountable : Countable (TopRelativePlacement d) := inferInstance
  have hs := torusPairing_hasSum_of_norm_bound q
    (fun i : TopRelativePlacement d => topOrderedPlacementSymbol a i q.color)
    (fun i => continuous_topOrderedPlacementSymbol a i q.color) (topOrderedPlacementBound_summable h)
    (fun i => norm_topOrderedPlacementSymbol_le a i q.color)
  apply Summable.hasSum
  refine (hs.summable.sigma_factor τ).congr fun t => ?_
  exact torusPairing_topOrderedPlacementSymbol ⟨τ, t⟩ q

/-- The rooted native output density in the ordered probe convention. -/
noncomputable def topNativeOrderedDensity (K : PlaneKernel) {d : ℕ}
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) : ℂ :=
  ((2 * (d + 1)).factorial : ℂ) *
    ∑' w : RootedTopWord d, topProbeWeight c k w *
      (∏ j, fermiPhase (w.val j).2 (w.val j).1) * K d w.val

private theorem topOrderedPlacementSymbol_tsum_eq_native {a : ℝ} {d : ℕ}
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    (∑' i : TopRelativePlacement d, topOrderedPlacementSymbol a i c k) =
      topNativeOrderedDensity (planeFastContribution 0 (planeBare a)) c k := by
  classical
  let f (u : TopCanonicalPlacement d) :=
    topProbeWeight c k (topContourPlacementDatum u.1.2 u.2).1 * topPlacedCoefficient a u
  have hf : Summable f := by
    refine (topPlacedCoefficient_weighted_norm_summable h).of_norm_bounded fun u => ?_
    dsimp only [f]
    rw [norm_mul, norm_mul, norm_rootedTopWeight]
    exact mul_le_mul_of_nonneg_right ((norm_topProbeWeight_le_one c k _).trans (le_add_of_nonneg_right (norm_nonneg _)))
      (norm_nonneg _)
  have hs := hf.comp_injective (topCanonicalPlacementEquiv d).symm.injective
  have hsum :
      (∑' i : TopRelativePlacement d, ∑ choice : topPlacementChoices i,
        f ((topCanonicalPlacementEquiv d).symm ⟨i, choice⟩)) = ∑' u, f u := by
    calc
      _ = ∑' i : TopRelativePlacement d, ∑' choice : topPlacementChoices i,
          f ((topCanonicalPlacementEquiv d).symm ⟨i, choice⟩) :=
        tsum_congr fun _ => by rw [tsum_fintype]
      _ = _ := hs.tsum_sigma.symm.trans ((topCanonicalPlacementEquiv d).symm.tsum_eq f)
  unfold topNativeOrderedDensity
  rw [← topPlacedCoefficient_tsum_eq_native h (topProbeWeight c k) (fun w =>
    (norm_topProbeWeight_le_one c k w).trans (by rw [norm_rootedTopWeight]; exact le_add_of_nonneg_right (norm_nonneg _)))]
  simp only [topOrderedPlacementSymbol, tsum_mul_left]
  rw [← hsum]

/-- The actual first step has the ordered rooted native conserving
germ on each reciprocal color sector of (6.17), p. 49. -/
theorem Step.topFast_conservingGerm_of_rootedMass {a w : ℝ} {U : Action 1} {d : ℕ}
    (hStep : Step a 0 (fun _ => (w, 0)) U)
    (h : Summable (fun i : Σ s, RootedTopWord d × PlaneWickDatum (s + 1) d =>
      ‖planeTopWeightedWickDatum a Subtype.val rootedTopWeight i.1 i.2‖))
    {c : Fin (2 * (d + 1)) → Fin 4} {m : Position}
    (hc : ∑ i, fermiPoint (c i) = momentumShift m) :
    HasConservingGerm
      (fun q : Probe 1 (2 * (d + 1)) => U d q - torusPairing q (bareSymbol a d q.color))
      c (fun p => topNativeOrderedDensity (planeFastContribution 0 (planeBare a)) c
        (conservingMomenta p)) := by
  let endpointsCountable : Countable BareEndpoint := bareEndpoint_countable
  let treesCountable : Countable (GN 0 d) :=
    show Countable (Σ s : ℕ, Fin (s + 1) → BareEndpoint) from inferInstance
  let placementsCountable : Countable (TopRelativePlacement d) := inferInstance
  have hg := hasConservingGerm_of_torusPairing_hasSum (n := 2 * d + 1) hc
    (fun i : TopRelativePlacement d => topOrderedPlacementSymbol a i c)
    (fun i => continuous_topOrderedPlacementSymbol a i c) (topOrderedPlacementBound_summable h)
    (fun i => norm_topOrderedPlacementSymbol_le a i c)
    (V := fun q => U d q - torusPairing q (bareSymbol a d q.color)) ?_
  · exact hg.congr (Eventually.of_forall fun p =>
      topOrderedPlacementSymbol_tsum_eq_native h c (conservingMomenta p))
  · intro q hq
    subst c
    have ht := torusPairing_hasSum_of_norm_bound q
      (fun i : TopRelativePlacement d => topOrderedPlacementSymbol a i q.color)
      (fun i => continuous_topOrderedPlacementSymbol a i q.color) (topOrderedPlacementBound_summable h)
      (fun i => norm_topOrderedPlacementSymbol_le a i q.color)
    have hs := ht.sigma fun τ => (ht.summable.sigma_factor τ).hasSum
    have hn := hStep.top_fast_hasSum_nested d q
    have hs' : HasSum (fun τ : GN 0 d => ∑' t : Fin τ.1 → Position,
      torusPairing q (topPlacementFastSymbol a τ.2 t d q.color)) _ := hs.congr_fun fun τ =>
        tsum_congr fun t => (torusPairing_topOrderedPlacementSymbol ⟨τ, t⟩ q).symm
    exact (hs'.unique hn) ▸ ht

end TiltedIsing.Impl.Reference.GMT17Printed
