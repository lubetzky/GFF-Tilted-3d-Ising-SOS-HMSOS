-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowLift
import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import Mathlib.Tactic

/-! # Finite-window lift: finite image and measurability facts

These lemmas begin the proof layer for the deterministic lift (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
The signed projection identity remains a separate theorem below the measurable finite selection.
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51.FiniteWindow

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

/-- The native finite-cutoff covariance line is continuous in its relative position. -/
theorem nativeLine_continuous (w : Window) (b : Bool) :
    Continuous (nativeLine w b) := by
  unfold nativeLine
  apply Continuous.mul continuous_const
  apply continuous_finsetSum
  intro i hi
  dsimp only
  split_ifs
  · apply Continuous.mul continuous_const
    exact Complex.continuous_exp.comp (by fun_prop [dot])
  · exact continuous_const

/-- The signed image character is measurable on the finite image carrier. -/
theorem measurable_liftSign {f q : ℕ} :
    Measurable (referenceUV_liftSign : (Slots f q → ℤ × ℤ) → ℂ) :=
  measurable_of_countable _

private theorem nativeWindowPotential_continuous (w : Window) (hL : 1 ≤ w.L)
    {r q : ℕ} :
    Continuous (referenceUV_barePotentialDensity (r := r) (q := q) w.L
      (referenceUV_gaussianTorusPotential w.L)) := by
  unfold referenceUV_barePotentialDensity
  apply continuous_finsetProd
  intro i hi
  have hθ : Continuous (referenceUV_theta w.L) :=
    referenceUV_thetaSum_continuous (Real.continuous_exp.comp (continuous_pow 2).neg)
      (fun x => (referenceUV_gaussJet_le x).1) hL
  have hd : Continuous fun x : ReferenceUVBarePositions r q =>
      x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1) := by
    exact (continuous_apply _).sub (continuous_apply _)
  have hfactor : Continuous fun x : ReferenceUVBarePositions r q =>
      referenceUV_gaussianTorusPotential w.L
        (referenceUV_toSquareTorus w.L
          (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1))) := by
    rw [show (fun x : ReferenceUVBarePositions r q =>
        referenceUV_gaussianTorusPotential w.L
          (referenceUV_toSquareTorus w.L
            (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)))) =
        fun x => ((Real.pi⁻¹ * referenceUV_theta w.L
          (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)).1 *
          referenceUV_theta w.L
            (x (referenceUV_barePair i 0) - x (referenceUV_barePair i 1)).2 : ℝ) : ℂ) by
      funext x
      exact referenceUV_gaussianTorusPotential_toSquareTorus w.L _]
    exact Complex.continuous_ofReal.comp <|
      (continuous_const.mul (hθ.comp (continuous_fst.comp hd))).mul
        (hθ.comp (continuous_snd.comp hd))
  exact hfactor

private noncomputable def nativeWindowSelectionDensity (w : Window) (r : ℕ)
    {f q : ℕ} (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (o : Slots f q) (x : ReferenceUVBarePositions r q) : ℂ :=
  let a := referenceUV_bareSelectedCoefficient w.L
    (referenceUV_gaussianTorusPotential w.L) η s o
  let C := Matrix.of fun i k => if a.blackChirality i = a.whiteChirality k then
    nativeLine w (a.blackChirality i) (a.blackPosition x i - a.whitePosition x k) else 0
  (monomialBasis a.probeSize).coord a.monomial
    ((MvPowerSeries.coeff (referenceUV_labelIndex (Finset.univ : Finset (Fin (r+q))))
      (referenceUV_finiteLog (r+q)
        (referenceUV_gaussianPartitionSeries C
          (a.occurrences.insertion
            (gaussianPhysicalSourceVectors id id (a.retainedProbes x)))
          (a.occurrences.insertion_parityMap _ a.evenWords) - 1)) :
          Grassmann.Algebra.even a.probeSize) : Grassmann.Algebra a.probeSize)

private theorem nativeWindowSelectionDensity_continuous (w : Window) (r : ℕ)
    {f q : ℕ} (η : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (o : Slots f q) (hV : Nonempty (Fin (r+q))) :
    Continuous (nativeWindowSelectionDensity w r η s o) := by
  letI : Nonempty (Fin (r+q)) := hV
  let a := referenceUV_bareSelectedCoefficient w.L
    (referenceUV_gaussianTorusPotential w.L) η s o
  let C : ReferenceUVBarePositions r q → Matrix (Fin a.contractedPairs) (Fin a.contractedPairs) ℂ := fun x =>
    Matrix.of fun i k => if a.blackChirality i = a.whiteChirality k then
      nativeLine w (a.blackChirality i) (a.blackPosition x i - a.whitePosition x k) else 0
  have hC : ∀ i k, Continuous fun x : ReferenceUVBarePositions r q => C x i k := by
    intro i k
    dsimp [C]
    split_ifs
    · have hb : Continuous fun x : ReferenceUVBarePositions r q => a.blackPosition x i := by
        dsimp [a, referenceUV_bareSelectedCoefficient]
        exact continuous_apply _
      have hw : Continuous fun x : ReferenceUVBarePositions r q => a.whitePosition x k := by
        dsimp [a, referenceUV_bareSelectedCoefficient]
        exact continuous_apply _
      exact (nativeLine_continuous w _).comp (hb.sub hw)
    · exact continuous_const
  have he : ∀ i, Continuous fun x : ReferenceUVBarePositions r q => a.retainedProbes x i := by
    intro i
    dsimp [a, referenceUV_bareSelectedCoefficient]
    exact continuous_const
  have hterm (S : Finset (ForestPair (Fin (r+q)))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory a.contractedPairs S.toList.length) :
      Continuous (fun x : ReferenceUVBarePositions r q => referenceUV_markedDensity a.occurrences id id
        (a.retainedProbes x) (C x) a.monomial S H) :=
    referenceUV_markedDensity_continuous_of_probes a.occurrences a.retainedProbes he
      a.monomial C hC S hS H
  have hpoint (x : ReferenceUVBarePositions r q) :
      nativeWindowSelectionDensity w r η s o x =
        gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes x)
          (C x) a.monomial := by
    simpa [nativeWindowSelectionDensity, a, C] using
      referenceUV_gaussianPartitionSeries_log_eq_markedTree a.occurrences id id
        (a.retainedProbes x) (C x) a.evenWords a.monomial
  rw [show nativeWindowSelectionDensity w r η s o =
      fun x => gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes x)
        (C x) a.monomial from funext hpoint]
  unfold gaussianMarkedTreeCoefficient
  apply continuous_finsetSum
  intro S hS
  apply continuous_finsetSum
  intro H hH
  exact hterm S hS H

private theorem nativeWindowPinnedIntegrable {f q r : ℕ} (w : Window) (hL : 1 ≤ w.L)
    (anchor : Fin (2*r+q)) (D : ReferenceUVBarePositions r q → ℂ)
    (hD : Continuous D) :
    (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) anchor).Integrable D := by
  let K : Set (ReferenceUVBarePositions r q) :=
    Set.univ.pi (fun _ => Metric.closedBall 0 (w.L/2))
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall _ _)
  let m (i : Fin (2*r+q)) : Measure (ℝ × ℝ) :=
    if i = anchor then Measure.dirac 0 else volume.restrict (Metric.closedBall 0 (w.L/2))
  have hm (i : Fin (2*r+q)) : IsFiniteMeasure (m i) := by
    dsimp [m]
    split_ifs
    · infer_instance
    · exact isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
  have hk : ∀ᵐ x ∂Measure.pi m, x ∈ K := by
    have hi (i : Fin (2*r+q)) : ∀ᵐ u ∂m i, u ∈ Metric.closedBall (0 : ℝ × ℝ) (w.L/2) := by
      dsimp [m]
      split_ifs
      · rw [ae_dirac_eq]
        exact Metric.mem_closedBall_self (by positivity)
      · exact ae_restrict_mem Metric.isClosed_closedBall.measurableSet
    filter_upwards [Filter.eventually_all.mpr (fun i =>
      Measure.tendsto_eval_ae_ae.eventually (hi i))]
      with x hx
    exact fun i _ => hx i
  have hP : Continuous (referenceUV_barePotentialDensity (r := r) (q := q) w.L
      (referenceUV_gaussianTorusPotential w.L)) := by
    exact nativeWindowPotential_continuous w hL
  have hPi : Integrable (referenceUV_barePotentialDensity (r := r) (q := q) w.L
      (referenceUV_gaussianTorusPotential w.L)) (Measure.pi m) := by
    rw [← Measure.restrict_eq_self_of_ae_mem hk]
    exact hP.continuousOn.integrableOn_compact hK
  change Integrable D ((Measure.pi m).withDensityᵥ
    (referenceUV_barePotentialDensity (r := r) (q := q) w.L
      (referenceUV_gaussianTorusPotential w.L))).variation
  rw [Measure.variation_withDensityᵥ hPi]
  have hk' : ∀ᵐ x ∂((Measure.pi m).withDensity fun x =>
      ‖referenceUV_barePotentialDensity (r := r) (q := q) w.L
        (referenceUV_gaussianTorusPotential w.L) x‖ₑ), x ∈ K :=
    (withDensity_absolutelyContinuous _ _).ae_le hk
  have hweightFinite : IsFiniteMeasure ((Measure.pi m).withDensity fun x =>
      ‖referenceUV_barePotentialDensity (r := r) (q := q) w.L
        (referenceUV_gaussianTorusPotential w.L) x‖ₑ) := by
    refine ⟨?_⟩
    rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hPi.2
  letI : IsFiniteMeasure ((Measure.pi m).withDensity fun x =>
      ‖referenceUV_barePotentialDensity (r := r) (q := q) w.L
        (referenceUV_gaussianTorusPotential w.L) x‖ₑ) := hweightFinite
  rw [← Measure.restrict_eq_self_of_ae_mem hk']
  exact hD.continuousOn.integrableOn_compact hK

private theorem nativeWindow_finsetSum_finiteVariation {X I : Type*} [MeasurableSpace X]
    (s : Finset I) (μ : I → VectorMeasure X ℂ)
    (hμ : ∀ i, IsFiniteMeasure (μ i).variation) :
    IsFiniteMeasure (∑ i ∈ s, μ i).variation := by
  have hsum : IsFiniteMeasure (∑ i ∈ s, (μ i).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun i hi => (hμ i).measure_univ_lt_top
  exact isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s μ)

/-- The custom ordered native finite-window kernel has finite total variation. Its density is the
actual finite Gaussian logarithm, identified with the finite marked-tree expansion; the pinned
base measure is supported on the compact product cell. -/
private theorem ordered_finiteVariation_of_vertex_nonempty (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (hL : 1 ≤ w.L) (hV : Nonempty (Fin (r+q))) :
    IsFiniteMeasure (ordered w r η β o).variation := by
  classical
  letI : Nonempty (Fin (r+q)) := hV
  unfold ordered
  let v := referenceUV_gaussianTorusPotential w.L
  let S := Finset.univ.filter
    (fun s : {s // s ∈ referenceUV_bareSelections r q f} =>
      referenceUV_bareRetainedWord η s = β)
  let term (s : {s // s ∈ referenceUV_bareSelections r q f}) : VM f q :=
    let a := referenceUV_bareSelectedCoefficient w.L v η s o
    let F := nativeWindowSelectionDensity w r η s o
    (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_reanchor o ∘ a.positions)
  have hterm (s : {s // s ∈ referenceUV_bareSelections r q f}) :
      IsFiniteMeasure (term s).variation := by
    let a := referenceUV_bareSelectedCoefficient w.L v η s o
    let F := nativeWindowSelectionDensity w r η s o
    have hD : Continuous F := by
      exact nativeWindowSelectionDensity_continuous w r η s o hV
    have hI : a.measure.Integrable F := by
      change (referenceUV_barePinnedMeasure w.L v
        (referenceUV_bareOutputSites s o)).Integrable F
      exact nativeWindowPinnedIntegrable (f := f) (q := q) (r := r) w hL
        (referenceUV_bareOutputSites s o) F hD
    have hV := referenceUV_withComplexDensity_finiteVariation a.measure F hI
    change IsFiniteMeasure
      ((a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
        (referenceUV_reanchor o ∘ a.positions)).variation
    infer_instance
  have hsum : IsFiniteMeasure (∑ s ∈ S, term s).variation :=
    nativeWindow_finsetSum_finiteVariation S term hterm
  letI : IsFiniteMeasure (∑ s ∈ S, term s).variation := hsum
  have hresult : IsFiniteMeasure (((((-((packet7C3Parameters w.D).Z : ℂ)⁻¹)^q) /
      ((r.factorial : ℂ) * q.factorial)) • ∑ s ∈ S, term s).variation) := by
    infer_instance
  exact hresult

/-- The custom ordered kernel has finite variation on the whole source carrier. When there are no
bare vertices, the anchor forces a positive field degree and the selected family is empty. -/
theorem ordered_finiteVariation (w : Window) (r : ℕ) {f q : ℕ}
    (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (hL : 1 ≤ w.L) :
    IsFiniteMeasure (ordered w r η β o).variation := by
  classical
  by_cases hV : Nonempty (Fin (r+q))
  · exact ordered_finiteVariation_of_vertex_nonempty w r η β o hL hV
  · have hz : r+q = 0 := by
      by_contra hn
      exact hV ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    have hr : r = 0 := by omega
    have hq : q = 0 := by omega
    subst r q
    have hf : 0 < f := by
      cases o with
      | inl i => exact Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
      | inr i => exact Fin.elim0 i
    have hnum : Fintype.card (JetKernelOneStepInputSlots
        (referenceUV_bareDegree 0 0)) = 0 := by
      simp [JetKernelOneStepInputSlots, referenceUV_bareDegree]
    have hslot : IsEmpty (ReferenceUVBareSlot 0 0) := by
      change IsEmpty (Fin (Fintype.card (JetKernelOneStepInputSlots
        (referenceUV_bareDegree 0 0))))
      rw [hnum]
      infer_instance
    have hcount (s : Finset (ReferenceUVBareSlot 0 0))
        (role : FirstTreeFieldRole) :
        firstTreeRoleCount (referenceUV_bareRole s) role = 0 := by
      letI := hslot
      unfold firstTreeRoleCount
      exact Fintype.card_eq_zero
    have hsel : referenceUV_bareSelections 0 0 f = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro s hs
      rw [referenceUV_bareSelections, Finset.mem_filter] at hs
      have hext := hs.2.2
      rw [hcount s .external] at hext
      omega
    have hattach : (referenceUV_bareSelections 0 0 f).attach = ∅ := by
      rw [hsel]
      simp
    simpa [ordered, hattach] using
      (inferInstance : IsFiniteMeasure (0 : Measure (Pos f 0)))

/-- The finite image search always contains the zero assignment. -/
theorem images_nonempty {f q : ℕ} (o : Slots f q) : (images o).Nonempty := by
  classical
  refine ⟨fun _ => (0, 0), ?_⟩
  simp only [images, Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · intro i
    simp only [Finset.mem_product, Finset.mem_Icc]
    constructor <;> omega
  · rfl

/-- The tree cost is continuous in the positions. -/
theorem cost_continuous {f q : ℕ} (T : Finset (ForestPair (Fin (f + q)))) :
    Continuous (fun x : Pos f q => cost T x) := by
  unfold cost planeNorm
  fun_prop

/-- Moving a finite configuration and evaluating its tree cost is continuous. -/
theorem movedCost_continuous {f q : ℕ} (L : ℝ) (T : Finset (ForestPair (Fin (f + q))))
    (a : Slots f q → ℤ × ℤ) :
    Continuous (fun x : Pos f q => cost T (moved L a x)) := by
  unfold cost moved planeNorm
  fun_prop

/-- Reanchoring after an image move gives the same wrapped configuration. -/
theorem moved_wrapReanchor_eq {f q : ℕ} (L : ℝ) [Fact (0 < L)] (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) (x : Pos f q) :
    referenceUV_wrapReanchor L o (moved L a x) = referenceUV_wrapReanchor L o x := by
  have hm : moved L a x = fun i => x i + (0 : ℝ × ℝ) +
      referenceUV_imageDisplacement L (a i) := by
    funext i
    simp [moved]
  rw [hm]
  exact referenceUV_wrapReanchor_add_images L o x (0 : ℝ × ℝ) a

/-- The image sign of the wrapped configuration records the lifted fermion character. -/
theorem moved_wrapSign_eq {f q : ℕ} (L : ℝ) [Fact (0 < L)] (hf : Even f)
    (o : Slots f q) (a : Slots f q → ℤ × ℤ) (x : Pos f q) :
    referenceUV_liftSign (referenceUV_wrapImages L o (moved L a x)) =
      referenceUV_liftSign a * referenceUV_liftSign (referenceUV_wrapImages L o x) := by
  have hm : moved L a x = fun i => x i + (0 : ℝ × ℝ) +
      referenceUV_imageDisplacement L (a i) := by
    funext i
    simp [moved]
  rw [hm]
  exact referenceUV_wrapSign_add_images_of_even L hf o x (0 : ℝ × ℝ) a

/-- If a spanning tree is available, the finite image/tree search has a minimizing assignment.
The unconditional spanning-tree existence proof is still required to discharge this helper for the
source lift. -/
theorem best_nonempty_of_spanningTrees {f q : ℕ} (L : ℝ) (o : Slots f q)
    (x : Pos f q)
    (hTrees : (wickSpanningTrees (V := Fin (f + q))).Nonempty) :
    (best L o x).Nonempty := by
  classical
  let Trees := wickSpanningTrees (V := Fin (f + q))
  let Pairs := images o ×ˢ Trees
  have hPairs : Pairs.Nonempty := by
    obtain ⟨a, ha⟩ := images_nonempty o
    obtain ⟨t, ht⟩ := hTrees
    exact ⟨(a, t), Finset.mem_product.mpr ⟨ha, ht⟩⟩
  obtain ⟨p, hp, hmin⟩ := Pairs.exists_min_image
    (fun p => cost p.2 (moved L p.1 x)) hPairs
  have hp' := Finset.mem_product.mp hp
  refine ⟨p.1, Finset.mem_filter.mpr ⟨hp'.1, ?_⟩⟩
  refine ⟨p.2, hp'.2, ?_⟩
  intro b hb u hu
  exact hmin (b, u) (Finset.mem_product.mpr ⟨hb, hu⟩)

/-- The finite Wick carrier contains a spanning tree on every nonempty finite linearly ordered
vertex set: the edge set of the star at a chosen root. -/
theorem wickSpanningTrees_nonempty {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] :
    (wickSpanningTrees (V := V)).Nonempty := by
  classical
  let root : V := Classical.choice ‹Nonempty V›
  let S : Finset (ForestPair V) := Finset.univ.filter fun e =>
    (SimpleGraph.starGraph root).Adj e.1.1 e.1.2
  have hgraph : forestEdgeSetGraph (fun e : ForestPair V => e.1.1)
      (fun e => e.1.2) S = SimpleGraph.starGraph root := by
    ext u v
    change s(u, v) ∈ (forestHistoryGraph (fun e : ForestPair V => e.1.1)
      (fun e => e.1.2) ⊥ S.toList).edgeSet ↔ _
    rw [forestHistoryGraph_edgeSet]
    simp [S, SimpleGraph.starGraph_adj, ForestPair, Sym2.eq_iff]
    constructor
    · rintro ⟨a, b, ⟨hab, hroot⟩, hlt, heq⟩
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hab, hroot⟩
      · exact ⟨Ne.symm hab, hroot.symm⟩
    · rintro ⟨hne, hroot⟩
      rcases hroot with hu | hv
      · by_cases huv : u < v
        · exact ⟨u, v, ⟨hne, Or.inl hu⟩, huv, Or.inl ⟨rfl, rfl⟩⟩
        · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) (Ne.symm hne)
          exact ⟨v, u, ⟨Ne.symm hne, Or.inr hu⟩, hvu, Or.inr ⟨rfl, rfl⟩⟩
      · by_cases huv : u < v
        · exact ⟨u, v, ⟨hne, Or.inr hv⟩, huv, Or.inl ⟨rfl, rfl⟩⟩
        · have hvu : v < u := lt_of_le_of_ne (le_of_not_gt huv) (Ne.symm hne)
          exact ⟨v, u, ⟨Ne.symm hne, Or.inl hv⟩, hvu, Or.inr ⟨rfl, rfl⟩⟩
  have htree := SimpleGraph.isTree_starGraph root
  have hreach : (forestEdgeSetGraph (fun e : ForestPair V => e.1.1)
      (fun e => e.1.2) S).reachableSetoid = ⊤ := by
    ext u v
    rw [hgraph]
    exact iff_of_true (htree.connected u v) trivial
  have hS : S ∈ wickSpanningTrees (V := V) := by
    rw [wickSpanningTrees, Finset.mem_filter]
    constructor
    · rw [mem_forestEdgeSets, hgraph]
      exact htree.isAcyclic
    · exact hreach
  exact ⟨S, hS⟩

/-- The image and spanning-tree minimizer set in the lift is nonempty for every actual output
anchor. -/
theorem best_nonempty {f q : ℕ} (L : ℝ) (o : Slots f q) (x : Pos f q) :
    (best L o x).Nonempty := by
  apply best_nonempty_of_spanningTrees L o x
  have hV : Nonempty (Fin (f + q)) := by
    cases o with
    | inl i => exact ⟨⟨i.val, by omega⟩⟩
    | inr i => exact ⟨⟨f + i.val, by omega⟩⟩
  exact wickSpanningTrees_nonempty (V := Fin (f + q))

/-- The reciprocal cardinal weights over the minimizing images sum to one; this is the pointwise
normalization used when projecting the signed lift back to the torus. -/
theorem best_reciprocalWeights_sum_one {f q : ℕ} (L : ℝ) (o : Slots f q) (x : Pos f q) :
    (∑ a ∈ images o, if a ∈ best L o x then
      ((best L o x).card : ℂ)⁻¹ else 0) = 1 := by
  classical
  let B := best L o x
  have hsub : B ⊆ images o := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hfilter : (images o).filter (fun a => a ∈ B) = B := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro ha
      exact ⟨hsub ha, ha⟩
  have hpos : 0 < B.card := Finset.card_pos.mpr (best_nonempty L o x)
  have hcard : (B.card : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hpos)
  change (∑ a ∈ images o, if a ∈ B then (B.card : ℂ)⁻¹ else 0) = 1
  rw [← Finset.sum_filter, hfilter]
  simp [hcard]

/-- Applying the fermion image character twice removes it. -/
theorem liftSign_mul_self {f q : ℕ} (a : Slots f q → ℤ × ℤ) :
    referenceUV_liftSign a * referenceUV_liftSign a = 1 := by
  unfold referenceUV_liftSign
  rw [← Finset.prod_mul_distrib]
  simp_rw [← pow_two, referenceUV_imageSign_sq]
  simp

/-- The minimizing-image weights still sum to one after pairing each lifted coefficient with its
own fermion image character. This is the pointwise sign cancellation in the wrapped projection. -/
theorem best_signedWeights_sum_one {f q : ℕ} (L : ℝ) (o : Slots f q) (x : Pos f q) :
    (∑ a ∈ images o, if a ∈ best L o x then
      referenceUV_liftSign a * ((best L o x).card : ℂ)⁻¹ * referenceUV_liftSign a else 0) = 1 := by
  classical
  calc
    _ = ∑ a ∈ images o, if a ∈ best L o x then
          ((best L o x).card : ℂ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hb : a ∈ best L o x
      · simp only [if_pos hb]
        calc
          referenceUV_liftSign a * ((best L o x).card : ℂ)⁻¹ *
              referenceUV_liftSign a =
              (referenceUV_liftSign a * referenceUV_liftSign a) *
                ((best L o x).card : ℂ)⁻¹ := by ring
          _ = ((best L o x).card : ℂ)⁻¹ := by
            rw [liftSign_mul_self]
            simp
      · simp [hb]
    _ = 1 := best_reciprocalWeights_sum_one L o x

/-- The wrapped characters of all minimizing image contributions sum to the original wrapped
character. This is the finite pointwise identity underlying the signed projection. -/
theorem moved_wrapDensityWeight_sum_eq {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (hf : Even f) (o : Slots f q) (x : Pos f q) :
    (∑ a ∈ images o, referenceUV_liftSign (referenceUV_wrapImages L o (moved L a x)) *
      (if a ∈ best L o x then
        referenceUV_liftSign a / ((best L o x).card : ℂ) else 0)) =
      referenceUV_liftSign (referenceUV_wrapImages L o x) := by
  classical
  let s := referenceUV_liftSign (referenceUV_wrapImages L o x)
  calc
    _ = ∑ a ∈ images o, if a ∈ best L o x then
          referenceUV_liftSign (referenceUV_wrapImages L o (moved L a x)) *
            (referenceUV_liftSign a / ((best L o x).card : ℂ)) else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hb : a ∈ best L o x <;> simp [hb]
    _ = ∑ a ∈ images o, if a ∈ best L o x then
          s * ((best L o x).card : ℂ)⁻¹ else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hb : a ∈ best L o x
      · simp only [if_pos hb]
        rw [moved_wrapSign_eq L hf o a x]
        change (referenceUV_liftSign a * s) *
          (referenceUV_liftSign a * ((best L o x).card : ℂ)⁻¹) =
            s * ((best L o x).card : ℂ)⁻¹
        calc
          _ = s * ((referenceUV_liftSign a * referenceUV_liftSign a) *
              ((best L o x).card : ℂ)⁻¹) := by ring
          _ = _ := by rw [liftSign_mul_self]; simp
      · simp [hb]
    _ = s * (∑ a ∈ images o, if a ∈ best L o x then
          ((best L o x).card : ℂ)⁻¹ else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hb : a ∈ best L o x <;> simp [hb]
    _ = s := by rw [best_reciprocalWeights_sum_one, mul_one]
    _ = _ := by rfl

/-- For a fixed image assignment, the minimizing-image predicate is measurable. -/
theorem measurableSet_mem_best {f q : ℕ} (L : ℝ) (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) :
    MeasurableSet {x : Pos f q | a ∈ best L o x} := by
  classical
  let Is := images o
  let Ts := wickSpanningTrees (V := Fin (f + q))
  have hcost (t : Finset (ForestPair (Fin (f + q))))
      (b : Slots f q → ℤ × ℤ) :
      Continuous (fun x : Pos f q => cost t (moved L b x)) :=
    movedCost_continuous L t b
  have hineq (t : Finset (ForestPair (Fin (f + q))))
      (b : Slots f q → ℤ × ℤ) (u : Finset (ForestPair (Fin (f + q)))) :
      MeasurableSet {x : Pos f q | cost t (moved L a x) ≤ cost u (moved L b x)} := by
    exact measurableSet_le (hcost t a).measurable (hcost u b).measurable
  have hleast (t : Finset (ForestPair (Fin (f + q)))) :
      MeasurableSet {x : Pos f q | ∀ b ∈ Is, ∀ u ∈ Ts,
        cost t (moved L a x) ≤ cost u (moved L b x)} := by
    have hsub : MeasurableSet
        (⋂ b : {b // b ∈ Is}, ⋂ u : {u // u ∈ Ts},
          {x : Pos f q | cost t (moved L a x) ≤ cost u.1 (moved L b.1 x)}) := by
      exact MeasurableSet.iInter fun b => MeasurableSet.iInter fun u => hineq t b.1 u.1
    have heq : {x : Pos f q | ∀ b ∈ Is, ∀ u ∈ Ts,
        cost t (moved L a x) ≤ cost u (moved L b x)} =
        ⋂ b : {b // b ∈ Is}, ⋂ u : {u // u ∈ Ts},
          {x : Pos f q | cost t (moved L a x) ≤ cost u.1 (moved L b.1 x)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro h b u
        exact h b.1 b.2 u.1 u.2
      · intro h b hb u hu
        exact h ⟨b, hb⟩ ⟨u, hu⟩
    rw [heq]
    exact hsub
  have hexists : MeasurableSet {x : Pos f q | ∃ t ∈ Ts, ∀ b ∈ Is, ∀ u ∈ Ts,
      cost t (moved L a x) ≤ cost u (moved L b x)} := by
    have hsub : MeasurableSet
        (⋃ t : {t // t ∈ Ts},
          {x : Pos f q | ∀ b ∈ Is, ∀ u ∈ Ts,
            cost t.1 (moved L a x) ≤ cost u (moved L b x)}) := by
      exact MeasurableSet.iUnion fun t => hleast t.1
    have heq : {x : Pos f q | ∃ t ∈ Ts, ∀ b ∈ Is, ∀ u ∈ Ts,
        cost t (moved L a x) ≤ cost u (moved L b x)} =
        ⋃ t : {t // t ∈ Ts},
          {x : Pos f q | ∀ b ∈ Is, ∀ u ∈ Ts,
            cost t.1 (moved L a x) ≤ cost u (moved L b x)} := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨⟨t, ht⟩, h⟩
      · rintro ⟨⟨t, ht⟩, h⟩
        exact ⟨t, ht, h⟩
    rw [heq]
    exact hsub
  by_cases ha : a ∈ Is
  · have heq : {x : Pos f q | a ∈ best L o x} =
        {x : Pos f q | ∃ t ∈ Ts, ∀ b ∈ Is, ∀ u ∈ Ts,
          cost t (moved L a x) ≤ cost u (moved L b x)} := by
      ext x
      simp [best, Is, Ts, ha]
    rw [heq]
    exact hexists
  · have heq : {x : Pos f q | a ∈ best L o x} = (∅ : Set (Pos f q)) := by
      ext x
      simp [best, Is, ha]
    rw [heq]
    exact MeasurableSet.empty

/-- The cardinality of the minimizing assignment set is a measurable integer-valued function. -/
theorem measurable_card_best {f q : ℕ} (L : ℝ) (o : Slots f q) :
    Measurable (fun x : Pos f q => (best L o x).card) := by
  classical
  let Is := images o
  have hsub (x : Pos f q) : best L o x ⊆ Is := by
    intro a ha
    exact (Finset.mem_filter.mp ha).1
  have hfilter (x : Pos f q) : Is.filter (fun a => a ∈ best L o x) = best L o x := by
    ext a
    simp only [Finset.mem_filter]
    constructor
    · exact And.right
    · intro ha
      exact ⟨hsub x ha, ha⟩
  have hcard (x : Pos f q) : (best L o x).card =
      ∑ a ∈ Is, if a ∈ best L o x then (1 : ℕ) else 0 := by
    rw [← Finset.sum_filter, hfilter]
    simp
  rw [show (fun x : Pos f q => (best L o x).card) =
      fun x => ∑ a ∈ Is, if a ∈ best L o x then (1 : ℕ) else 0 from funext hcard]
  apply Finset.measurable_sum
  intro a ha
  exact Measurable.ite (measurableSet_mem_best L o a) measurable_const measurable_const

/-- Each normalized minimizing-image density is integrable against an arbitrary finite vector
measure. The reciprocal cardinality is bounded by one because the minimizer set is nonempty. -/
theorem best_density_integrable_of_finiteVariation {f q : ℕ} (L : ℝ) (o : Slots f q)
    (a : Slots f q → ℤ × ℤ) (μ : VectorMeasure (Pos f q) ℂ)
    [IsFiniteMeasure μ.variation] :
    μ.Integrable (fun x => if a ∈ best L o x then
      referenceUV_liftSign a / ((best L o x).card : ℂ) else 0) := by
  classical
  let w := fun x : Pos f q => if a ∈ best L o x then
    referenceUV_liftSign a / ((best L o x).card : ℂ) else 0
  have hw : Measurable w := by
    have hc : Measurable (fun x : Pos f q => ((best L o x).card : ℂ)) :=
      (measurable_of_countable (fun n : ℕ => (n : ℂ))).comp (measurable_card_best L o)
    exact Measurable.ite (measurableSet_mem_best L o a) (measurable_const.div hc) measurable_const
  have hnorm : ∀ x, ‖w x‖ ≤ 1 := by
    intro x
    by_cases hx : a ∈ best L o x
    · have hcard : 0 < (best L o x).card := Finset.card_pos.mpr (best_nonempty L o x)
      have hcardR : (1 : ℝ) ≤ ((best L o x).card : ℝ) := by exact_mod_cast hcard
      have hsign : ‖referenceUV_liftSign a‖ = 1 := by
        have hs : ‖referenceUV_liftSign a‖ * ‖referenceUV_liftSign a‖ = 1 := by
          simpa only [norm_mul, norm_one] using congrArg norm (liftSign_mul_self a)
        have hn := norm_nonneg (referenceUV_liftSign a)
        nlinarith [hs]
      rw [show w x = referenceUV_liftSign a / ((best L o x).card : ℂ) from if_pos hx]
      rw [norm_div, hsign]
      simp only [Complex.norm_natCast]
      have hcardPosR : (0 : ℝ) < (best L o x).card := by exact_mod_cast hcard
      rw [div_le_iff₀ hcardPosR]
      nlinarith [hcardR]
    · simp [w, hx]
  have hOne : μ.Integrable (fun _ : Pos f q => (1 : ℂ)) := integrable_const 1
  have hmul := hOne.bdd_mul (c := 1) hw.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hnorm x)
  simpa [w] using hmul

/-- The minimizing-image tree lift preserves the signed wrapped projection, provided its input
coefficient has finite variation. This is the finite signed projection step in the deterministic
lift construction. -/
theorem treeLift_wrappedProjection_of_finiteVariation {f q : ℕ} (L : ℝ)
    [Fact (0 < L)] (hf : Even f) (o : Slots f q) (μ : VectorMeasure (Pos f q) ℂ)
    [IsFiniteMeasure μ.variation] :
    referenceUV_wrappedCoefficientReanchor L o (treeLift L o μ) =
      referenceUV_wrappedCoefficientReanchor L o μ := by
  classical
  let B := ContinuousLinearMap.mul ℝ ℂ
  let wt (a : Slots f q → ℤ × ℤ) (x : Pos f q) :=
    if a ∈ best L o x then referenceUV_liftSign a / ((best L o x).card : ℂ) else 0
  let sg (a : Slots f q → ℤ × ℤ) (x : Pos f q) :=
    referenceUV_liftSign (referenceUV_wrapImages L o (moved L a x))
  let dens (a : Slots f q → ℤ × ℤ) (x : Pos f q) := sg a x * wt a x
  have hmoved (a : Slots f q → ℤ × ℤ) : Measurable (moved L a) := by
    apply Measurable.of_eval
    intro i
    simp only [moved]
    exact (measurable_pi_apply i).add measurable_const
  have hwt (a : Slots f q → ℤ × ℤ) : μ.Integrable (wt a) := by
    exact best_density_integrable_of_finiteVariation L o a μ
  have hsg (a : Slots f q → ℤ × ℤ) : Measurable (sg a) := by
    exact (measurable_of_countable referenceUV_liftSign).comp
      ((referenceUV_wrapImages_measurable L o).comp (hmoved a))
  have hsgBound (a : Slots f q → ℤ × ℤ) : ∀ x, ‖sg a x‖ ≤ 1 := by
    intro x
    rcases referenceUV_wrapSign_one_or_neg_one
      (referenceUV_wrapImages L o (moved L a x)) with h | h <;> simp [sg, h]
  have hdensInt (a : Slots f q → ℤ × ℤ) : μ.Integrable (dens a) := by
    have hmul := (hwt a).bdd_mul (c := 1) (hsg a).aestronglyMeasurable
      (Filter.Eventually.of_forall (hsgBound a))
    simpa [dens, wt, mul_comm] using hmul
  have hsumInt : μ.Integrable (fun x => ∑ a ∈ images o, dens a x) := by
    apply VectorMeasure.Integrable.fun_finsetSum (μ := μ) (images o)
    intro a ha
    exact hdensInt a
  have hsumPoint (x : Pos f q) : ∑ a ∈ images o, dens a x =
      referenceUV_liftSign (referenceUV_wrapImages L o x) := by
    simpa [dens, sg, wt] using moved_wrapDensityWeight_sum_eq L hf o x
  have hsgZero (x : Pos f q) : sg (fun _ => 0) x =
      referenceUV_liftSign (referenceUV_wrapImages L o x) := by
    change referenceUV_liftSign (referenceUV_wrapImages L o
      (moved L (fun _ => 0) x)) = _
    rw [moved_wrapSign_eq L hf o (fun _ => 0) x]
    simp [referenceUV_liftSign, referenceDensityTorusImageSign]
  have hsumDensityFor : ∀ (s : Finset (Slots f q → ℤ × ℤ)),
      (∀ a ∈ s, μ.Integrable (dens a)) →
      μ.withDensity (fun x => ∑ a ∈ s, dens a x) B =
        ∑ a ∈ s, μ.withDensity (dens a) B := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      ext E hE
      simp [VectorMeasure.withDensity_zero]
    | @insert a s ha ih =>
      intro hs
      have hrest : μ.Integrable (fun x => ∑ b ∈ s, dens b x) :=
        VectorMeasure.Integrable.fun_finsetSum (μ := μ) s
          (fun b hb => hs b (Finset.mem_insert_of_mem hb))
      have hA := hs a (Finset.mem_insert_self a s)
      have hIH := ih (fun b hb => hs b (Finset.mem_insert_of_mem hb))
      have hfun : (fun x => ∑ b ∈ insert a s, dens b x) =
          dens a + (fun x => ∑ b ∈ s, dens b x) := by
        funext x
        simp [Finset.sum_insert, ha]
      have hmeasureEval (E : Set (Pos f q)) :
          (∑ b ∈ insert a s, μ.withDensity (dens b) B) E =
          (μ.withDensity (dens a) B +
            μ.withDensity (fun x => ∑ b ∈ s, dens b x) B) E := by
        rw [Finset.sum_insert ha, _root_.add_apply, ← hIH]
        rfl
      ext E hE
      rw [hfun, VectorMeasure.withDensity_apply (hA.add hrest), hmeasureEval E,
        _root_.add_apply, VectorMeasure.withDensity_apply hA,
        VectorMeasure.withDensity_apply hrest]
      change ∫ᵛ x, (dens a x + ∑ b ∈ s, dens b x) ∂[B; μ.restrict E] = _
      exact VectorMeasure.integral_add (μ := μ.restrict E) (B := B)
        hA.integrableOn hrest.integrableOn
  have hsumDensity := hsumDensityFor (images o) (fun a ha => hdensInt a)
  have hmapSum (s : Finset (Slots f q → ℤ × ℤ))
      (ν : (Slots f q → ℤ × ℤ) → VectorMeasure (Pos f q) ℂ)
      (p : Pos f q → Pos f q) :
      (∑ a ∈ s, ν a).map p = ∑ a ∈ s, (ν a).map p := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp [Finset.sum_insert, ha, VectorMeasure.map_add, ih]
  have hsumMap :
      ∑ a ∈ images o, (μ.withDensity (dens a) B).map (referenceUV_wrapReanchor L o) =
        (μ.withDensity (fun x => ∑ a ∈ images o, dens a x) B).map
          (referenceUV_wrapReanchor L o) := by
    calc
      _ = (∑ a ∈ images o, μ.withDensity (dens a) B).map
          (referenceUV_wrapReanchor L o) := (hmapSum (images o) _ _).symm
      _ = _ := by rw [hsumDensity]
  have hsumDensEq : μ.withDensity (fun x => ∑ a ∈ images o, dens a x) B =
      μ.withDensity (sg (fun _ => 0)) B := by
    apply VectorMeasure.withDensity_congr
    filter_upwards with x
    rw [hsumPoint]
    exact (hsgZero x).symm
  have hbaseInt : μ.Integrable (fun _ : Pos f q => (1 : ℂ)) := integrable_const 1
  have hwithOne : μ.withDensity (fun _ : Pos f q => (1 : ℂ)) B = μ := by
    ext E hE
    rw [VectorMeasure.withDensity_apply hbaseInt]
    simp [B, VectorMeasure.setIntegral_const, hE]
  have hbase := referenceUV_signedPushforward_of_density_transform L o μ
    (fun _ : Pos f q => (1 : ℂ)) (sg (fun _ => 0)) hbaseInt id measurable_id
    (by intro x; simpa using hsgZero x)
  have hbase' : (μ.withDensity (sg (fun _ => 0)) B).map (referenceUV_wrapReanchor L o) =
      referenceUV_wrappedCoefficientReanchor L o μ := by
    calc
      _ = referenceUV_wrappedCoefficientReanchor L o
          ((μ.withDensity (fun _ : Pos f q => (1 : ℂ)) B).map id) := hbase
      _ = _ := by rw [hwithOne, VectorMeasure.map_id]
  have hTree : referenceUV_wrappedCoefficientReanchor L o (treeLift L o μ) =
      (μ.withDensity (sg (fun _ => 0)) B).map (referenceUV_wrapReanchor L o) := by
    rw [treeLift]
    simp only [map_sum]
    calc
      _ = ∑ a ∈ images o, (μ.withDensity (dens a) B).map (referenceUV_wrapReanchor L o) := by
        apply Finset.sum_congr rfl
        intro a ha
        have hterm := referenceUV_signedPushforward_of_density_transform L o μ
          (wt a) (dens a) (hwt a) (moved L a) (hmoved a) (by intro x; rfl)
        have hcomp : referenceUV_wrapReanchor L o ∘ moved L a = referenceUV_wrapReanchor L o := by
          funext x
          exact moved_wrapReanchor_eq L o a x
        rw [hcomp] at hterm
        exact hterm.symm
      _ = _ := by rw [hsumMap, hsumDensEq]
  rw [hTree]
  exact hbase'

/-- The deterministic lift recovers the actual ordered finite-window coefficient after signed
projection, provided that coefficient has finite variation. -/
theorem ordered_treeLift_wrappedProjection_of_finiteVariation (w : Window) (r : ℕ)
    {f q : ℕ} (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (hf : Even f)
    (hvariation : IsFiniteMeasure (ordered w r η β o).variation) :
    referenceUV_wrappedCoefficientReanchor w.L o
        (treeLift w.L o (ordered w r η β o)) =
      referenceUV_wrappedCoefficientReanchor w.L o (ordered w r η β o) := by
  letI : Fact (0 < w.L) := ⟨w.pos⟩
  letI : IsFiniteMeasure (ordered w r η β o).variation := hvariation
  exact treeLift_wrappedProjection_of_finiteVariation w.L hf o (ordered w r η β o)

/-- Signed projection of the deterministic lift recovers the actual ordered finite-window kernel,
including the source and coupling factorials built into `ordered` (Lemma 5.49 [`lem:gaussian-uv-input`]; the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem ordered_treeLift_wrappedProjection (w : Window) (r : ℕ)
    {f q : ℕ} (η : Fin q → Bool) (β : Fin f → Bool × Bool) (o : Slots f q)
    (hL : 1 ≤ w.L) (hf : Even f) :
    referenceUV_wrappedCoefficientReanchor w.L o
        (treeLift w.L o (ordered w r η β o)) =
      referenceUV_wrappedCoefficientReanchor w.L o (ordered w r η β o) := by
  letI : Fact (0 < w.L) := ⟨w.pos⟩
  exact ordered_treeLift_wrappedProjection_of_finiteVariation w r η β o hf
    (ordered_finiteVariation w r η β o hL)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
