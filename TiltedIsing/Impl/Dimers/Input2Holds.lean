-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.WeightedBulkLocalStatistics
public import TiltedIsing.Impl.Dimers.Input2PatternLimit
public import TiltedIsing.Impl.Dimers.EntropyTorusGibbs
public import TiltedIsing.Impl.HoneycombParity.SignFormula

import Mathlib.Tactic

/-!
# Weighted bulk local statistics

This module is stage F, the final assembly, of the proof of the weighted bulk local statistics
input `WeightedBulkLocalStatisticsInput` (Kenyon–Okounkov–Sheffield, Dimers and
amoebae, 2006, arXiv:math-ph/0311005, Theorem 4.3, equation (8)).

A plane pattern of edges `(b i, u i)` is, by adjacency, a pattern of orientations
`M.val (blackVertex (b i)) = o i` with `u i = b i + honeycombOffset (o i)`; it is a finite orientation
cylinder (`isFreeTorusLocalLimit_pattern`), whose probability under the free torus law is the
probability of the pattern matchings in the torus PMF (`freeSquareTorusMeasure_cylinder_toReal`).
Along the subsequence `φ` of stage D this probability is the four-seam combination of stage C
(`squareTorusPatternProbability_eq_fourSeam_patternTerm`, with the parity-sign input
`honeycombTorusParitySignInput_holds`), whose four pattern terms converge to the product of the
plane edge weights times the determinant of the plane inverse kernel
(`exists_strictMono_squareTorusPatternTerm_tendsto`); the weights sum to one and have modulus at most
one. The hypothesis `IsFreeTorusLocalLimit` gives the convergence of the left-hand side to the
`μ`-probability, and limits are unique.
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open MeasureTheory Filter
open TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.RG
open scoped BigOperators Topology

/-- The white neighbor coordinate of a black triangle is the base point plus the offset. -/
theorem honeycombNeighborCoord_eq_add_offset (p : HexCoord) (o : Fin 3) :
    honeycombNeighborCoord p o = p + honeycombOffset o := by
  fin_cases o <;> simp [honeycombNeighborCoord, honeycombOffset, sub_eq_add_neg]

/-- Distinct orientations give distinct white neighbors. -/
theorem add_honeycombOffset_injective (p : HexCoord) {i j : Fin 3}
    (h : p + honeycombOffset i = p + honeycombOffset j) : i = j := by
  have h' := add_left_cancel h
  fin_cases i <;> fin_cases j <;> simp [honeycombOffset, Prod.ext_iff] at h' ⊢

/-- Adjacency of a black and a white triangle of the honeycomb gives an orientation. -/
theorem exists_honeycombOffset_of_adj {p q : HexCoord}
    (h : honeycomb.Adj (blackVertex p) (whiteVertex q)) :
    ∃ o : Fin 3, q = p + honeycombOffset o := by
  have h' : honeycombForward (blackVertex p) (whiteVertex q) ∨
      honeycombForward (whiteVertex q) (blackVertex p) := h
  rcases h' with ⟨_, _, o, ho⟩ | ⟨h1, _⟩
  · exact ⟨o, by simpa [blackVertex, whiteVertex, honeycombNeighborCoord_eq_add_offset] using ho⟩
  · simp [whiteVertex] at h1

/-- A black triangle is matched with the white triangle `p + offset o` exactly when its
orientation is `o`. -/
theorem mate_blackVertex_eq_iff (M : PlaneHoneycombMatching) (p : HexCoord) (o : Fin 3) :
    M.mate (blackVertex p) = whiteVertex (p + honeycombOffset o) ↔
      M.val (blackVertex p) = o := by
  have hmate : M.mate (blackVertex p) =
      whiteVertex (p + honeycombOffset (M.val (blackVertex p))) := by
    simp [PeriodicHoneycombMatching.mate, lozengeNeighbor, blackVertex,
      honeycombNeighborCoord_eq_add_offset]
  rw [hmate]
  constructor
  · intro h
    have h2 : p + honeycombOffset (M.val (blackVertex p)) = p + honeycombOffset o := by
      simpa [whiteVertex] using h
    exact add_honeycombOffset_injective p h2
  · intro h
    rw [h]

/-- A plane pattern of edges is an orientation cylinder. -/
theorem planePatternEvent_eq {k : ℕ} (b u : Fin k → HexCoord) (o : Fin k → Fin 3)
    (hu : ∀ i, u i = b i + honeycombOffset (o i)) :
    {M : PlaneHoneycombMatching | ∀ i, M.mate (blackVertex (b i)) = whiteVertex (u i)} =
      {M : PlaneHoneycombMatching | ∀ i, M.val (blackVertex (b i)) = o i} := by
  ext M
  simp only [Set.mem_ofPred_eq]
  refine forall_congr' fun i => ?_
  rw [hu i]
  exact mate_blackVertex_eq_iff M (b i) (o i)

/-- For an injective family of base points, the pattern cylinder is a cylinder over a finite set
of triangles, so the full-sequence local limit applies to it. -/
theorem isFreeTorusLocalLimit_pattern {w : LiquidHoneycombWeights}
    {μ : Measure PlaneHoneycombMatching} (hlim : IsFreeTorusLocalLimit w μ) {k : ℕ}
    (b : Fin k → HexCoord) (hb : Function.Injective b) (o : Fin k → Fin 3) :
    Tendsto (fun n : ℕ =>
      (freeSquareTorusMeasure n w {M | ∀ i, M.val (blackVertex (b i)) = o i}).toReal)
      atTop (nhds ((μ {M | ∀ i, M.val (blackVertex (b i)) = o i}).toReal)) := by
  classical
  let S : Finset HexVertex := Finset.univ.image fun i => blackVertex (b i)
  let η : S → Fin 3 := fun v =>
    if h : ∃ i, blackVertex (b i) = v.1 then o h.choose else 0
  have hη : ∀ i (hi : blackVertex (b i) ∈ S), η ⟨blackVertex (b i), hi⟩ = o i := by
    intro i hi
    have h : ∃ i', blackVertex (b i') = blackVertex (b i) := ⟨i, rfl⟩
    have hc : h.choose = i := by
      have := h.choose_spec
      apply hb
      simpa [blackVertex] using this
    simp only [η, h, hc, dite_true]
  have hset : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.1 = η v} =
      {M : PlaneHoneycombMatching | ∀ i, M.val (blackVertex (b i)) = o i} := by
    ext M
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h i
      have hi : blackVertex (b i) ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have := h ⟨blackVertex (b i), hi⟩
      rw [hη i hi] at this
      exact this
    · intro h v
      obtain ⟨i, -, hiv⟩ := Finset.mem_image.mp v.2
      have hi : blackVertex (b i) ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hv : v = ⟨blackVertex (b i), hi⟩ := Subtype.ext hiv.symm
      rw [hv, hη i hi]
      exact h i
  have := hlim S η
  rw [hset] at this
  exact this

/-- The free torus probability of a pattern cylinder is the PMF mass of the torus matchings whose
row permutation realizes the pattern, in the reflected coordinates of stage A. -/
theorem freeSquareTorusMeasure_cylinder_toReal (n : ℕ) (w : LiquidHoneycombWeights) {k : ℕ}
    (b : Fin k → HexCoord) (o : Fin k → Fin 3) :
    (freeSquareTorusMeasure n w {M | ∀ i, M.val (blackVertex (b i)) = o i}).toReal =
      ∑ M ∈ Finset.univ.filter (fun M : SquareTorusOrientationMatching n =>
          ∀ i, squareTorusOrientationMatchingPerm M (squareTorusBlackRow n (b i)) =
            squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)),
        (freeSquareTorusPMF n w M).toReal := by
  classical
  let F : SquareTorusOrientationMatching n → PlaneHoneycombMatching := squareTorusPlaneLift n
  have hF : Measurable F := measurable_of_finite F
  have hs : MeasurableSet {M : PlaneHoneycombMatching |
      ∀ i, M.val (blackVertex (b i)) = o i} := by
    have h : {M : PlaneHoneycombMatching | ∀ i, M.val (blackVertex (b i)) = o i} =
        ⋂ i, {M : PlaneHoneycombMatching | M.val (blackVertex (b i)) = o i} := by
      ext M
      simp
    rw [h]
    refine MeasurableSet.iInter fun i => ?_
    have hcoord : Measurable (fun M : PlaneHoneycombMatching => M.val (blackVertex (b i))) :=
      (measurable_pi_apply (blackVertex (b i))).comp measurable_subtype_coe
    exact (measurableSet_singleton (o i)).preimage hcoord
  rw [freeSquareTorusMeasure_eq_planeLift]
  rw [PMF.toMeasure_map_apply F (freeSquareTorusPMF n w) _ hF hs]
  rw [(freeSquareTorusPMF n w).toMeasure_apply (measurableSet_preimage hF hs)]
  rw [tsum_fintype]
  rw [ENNReal.toReal_sum]
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro M _
    have hiff : (F M ∈ {M : PlaneHoneycombMatching | ∀ i, M.val (blackVertex (b i)) = o i}) ↔
        ∀ i, squareTorusOrientationMatchingPerm M (squareTorusBlackRow n (b i)) =
          squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i) := by
      simp only [Set.mem_ofPred_eq, F]
      refine forall_congr' fun i => ?_
      rw [squareTorusPlaneLift_black, squareTorusOrientationMatchingPerm_apply_eq_iff,
        squareTorusBlackRow_eq_reflected, Equiv.symm_apply_apply]
    by_cases h : ∀ i, squareTorusOrientationMatchingPerm M (squareTorusBlackRow n (b i)) =
          squareTorusBlackRow n (b i) + squareTorusFourierOffset n (o i)
    · have h' : M ∈ F ⁻¹' {M : PlaneHoneycombMatching | ∀ i, M.val (blackVertex (b i)) = o i} :=
        hiff.mpr h
      rw [Set.indicator_of_mem h']
      simp only [eq_true h, ↓reduceIte]
    · have h' : M ∉ F ⁻¹' {M : PlaneHoneycombMatching | ∀ i, M.val (blackVertex (b i)) = o i} :=
        fun hh => h (hiff.mp hh)
      rw [Set.indicator_of_notMem h']
      simp only [eq_false h, ↓reduceIte, ENNReal.toReal_zero]
  · intro M _
    by_cases h : M ∈ F ⁻¹' {M : PlaneHoneycombMatching | ∀ i, M.val (blackVertex (b i)) = o i}
    · rw [Set.indicator_of_mem h]
      exact PMF.apply_ne_top (freeSquareTorusPMF n w) M
    · rw [Set.indicator_of_notMem h]
      simp

/-- Weighted bulk local statistics: every full-sequence local limit of the free torus
laws has the determinantal pattern probabilities of
Kenyon–Okounkov–Sheffield, Dimers and amoebae, 2006 (arXiv:math-ph/0311005), Theorem 4.3,
equation (8). -/
theorem weightedBulkLocalStatisticsInput_holds : WeightedBulkLocalStatisticsInput := by
  classical
  intro w μ _ hlim k b u hb _ hadj
  choose o hou using fun i => exists_honeycombOffset_of_adj (hadj i)
  rw [planePatternEvent_eq b u o hou]
  have hInput := TiltedIsing.Impl.HoneycombParity.honeycombTorusParitySignInput_holds
  obtain ⟨φ, hφ, hdet, hT⟩ := exists_strictMono_squareTorusPatternTerm_tendsto w
  set L : ℂ := (∏ i, (planeEdgeWeight w (b i) (u i) : ℂ)) *
    Matrix.det (Matrix.of fun i j => planeInverseKernel w (u j) (b i)) with hL
  -- the left-hand side along `φ`
  have hP : Tendsto (fun j : ℕ =>
      ((freeSquareTorusMeasure (φ j) w
        {M | ∀ i, M.val (blackVertex (b i)) = o i}).toReal : ℂ)) atTop
      (𝓝 (((μ {M | ∀ i, M.val (blackVertex (b i)) = o i}).toReal : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.tendsto _).comp
      ((isFreeTorusLocalLimit_pattern hlim b hb o).comp hφ.tendsto_atTop)
  -- the four-seam combination along `φ`
  have hR : Tendsto (fun j : ℕ => ∑ τ : Bool × Bool,
      squareTorusFourSeamWeight (φ j) w hInput τ * squareTorusPatternTerm (φ j) w τ b o)
      atTop (𝓝 L) := by
    have hzero : Tendsto (fun j : ℕ => ∑ τ : Bool × Bool,
        squareTorusFourSeamWeight (φ j) w hInput τ *
          (squareTorusPatternTerm (φ j) w τ b o - L)) atTop (𝓝 0) := by
      have hsum : Tendsto (fun j : ℕ => ∑ τ : Bool × Bool,
          ‖squareTorusPatternTerm (φ j) w τ b o - L‖) atTop (𝓝 0) := by
        have := tendsto_finsetSum (Finset.univ : Finset (Bool × Bool))
          (fun τ _ => tendsto_iff_norm_sub_tendsto_zero.mp (hT b u o hou τ))
        simpa using this
      refine squeeze_zero_norm (fun j => ?_) hsum
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (squareTorusFourSeamWeight_norm_le_one (φ j) w hInput τ)
    have hid : ∀ j : ℕ, ∑ τ : Bool × Bool,
        squareTorusFourSeamWeight (φ j) w hInput τ * squareTorusPatternTerm (φ j) w τ b o =
        ∑ τ : Bool × Bool, squareTorusFourSeamWeight (φ j) w hInput τ *
          (squareTorusPatternTerm (φ j) w τ b o - L) + L := by
      intro j
      have h1 : ∑ τ : Bool × Bool, squareTorusFourSeamWeight (φ j) w hInput τ * L = L := by
        rw [← Finset.sum_mul, squareTorusFourSeamWeight_sum, one_mul]
      simp only [mul_sub, Finset.sum_sub_distrib, h1]
      ring
    simp_rw [hid]
    simpa using hzero.add_const L
  -- the two sequences agree for large `j`
  have hwin : ∀ᶠ j in atTop, ∀ i, TorusWindow (φ j) (b i).1 ∧ TorusWindow (φ j) (b i).2 := by
    rw [Filter.eventually_all]
    intro i
    exact (eventually_torusWindow hφ _).and (eventually_torusWindow hφ _)
  have heq : ∀ᶠ j in atTop,
      ((freeSquareTorusMeasure (φ j) w
        {M | ∀ i, M.val (blackVertex (b i)) = o i}).toReal : ℂ) =
        ∑ τ : Bool × Bool,
          squareTorusFourSeamWeight (φ j) w hInput τ * squareTorusPatternTerm (φ j) w τ b o := by
    filter_upwards [hwin] with j hj
    rw [freeSquareTorusMeasure_cylinder_toReal]
    exact squareTorusPatternProbability_eq_fourSeam_patternTerm (φ j) w hInput (hdet j) b o
      (squareTorusBlackRow_injective_of_window (φ j) b hb hj)
  exact tendsto_nhds_unique (hP.congr' heq) hR

end TiltedIsing.Impl.Dimers

end
