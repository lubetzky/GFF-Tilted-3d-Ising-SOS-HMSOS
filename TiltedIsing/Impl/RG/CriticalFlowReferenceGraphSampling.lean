-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowReferenceSamplingPairing
public import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic

/-! # Replacing lattice vertex sums in an absolutely integrable graph -/

public section
open MeasureTheory
open scoped FourierTransform ContDiff RealInnerProductSpace
namespace TiltedIsing.Impl.RG

private noncomputable def mixedVertexMeasure {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) (s : Finset (Fin n)) (i : Fin n) : Measure X :=
  if i ∈ s then μ else ν

/-- One-coordinate Fubini in a finite product. The other vertex measures
can be any mixture of the continuum and the lattice measures. -/
theorem reference_integral_pi_vertex {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ : Fin (n + 1) → Measure X) [∀ i, SigmaFinite (μ i)]
    (i : Fin (n + 1)) (f : (Fin (n + 1) → X) → ℂ)
    (hf : Integrable f (Measure.pi μ)) :
    (∫ x, f x ∂Measure.pi μ) =
      ∫ y, (∫ x, f (i.insertNth x y) ∂μ i) ∂Measure.pi (fun j => μ (i.succAbove j)) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) i).symm
  have he := (measurePreserving_piFinSuccAbove μ i).symm e.symm
  have h := he.integrable_comp_emb e.measurableEmbedding |>.mpr hf
  calc
    _ = ∫ v, (f ∘ e) v ∂(μ i).prod (Measure.pi fun j => μ (i.succAbove j)) :=
      (he.integral_comp' f).symm
    _ = _ := integral_prod_symm _ h

/-- Successive per-vertex Poisson replacements in one fixed graph.
Pointwise equality of the one-vertex slices suffices. Absolute
integrability for mixed products justifies changing the order of
the integrations at each replacement. -/
theorem reference_integral_pi_eq_of_vertex_sampling {n : ℕ} {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) [SigmaFinite μ] [SigmaFinite ν]
    (f : (Fin (n + 1) → X) → ℂ)
    (hf : ∀ s : Finset (Fin (n + 1)), Integrable f
      (Measure.pi (fun i => if i ∈ s then μ else ν)))
    (hvertex : ∀ (i : Fin (n + 1)) (y : Fin n → X),
      (∫ x, f (i.insertNth x y) ∂μ) = ∫ x, f (i.insertNth x y) ∂ν) :
    (∫ x, f x ∂Measure.pi (fun _ => μ)) = ∫ x, f x ∂Measure.pi (fun _ => ν) := by
  have hI (s : Finset (Fin (n + 1))) :
      (∫ x, f x ∂Measure.pi (mixedVertexMeasure μ ν s)) =
        ∫ x, f x ∂Measure.pi (fun _ => ν) := by
    induction s using Finset.induction_on with
    | empty =>
      have h : mixedVertexMeasure μ ν (∅ : Finset (Fin (n + 1))) = fun _ => ν :=
        funext fun _ => by simp [mixedVertexMeasure]
      rw [h]
    | @insert i s hi ih =>
      let A := mixedVertexMeasure μ ν (insert i s)
      let B := mixedVertexMeasure μ ν s
      have hfinite (t : Finset (Fin (n + 1))) (k : Fin (n + 1)) :
          SigmaFinite (mixedVertexMeasure μ ν t k) := by
        by_cases hk : k ∈ t <;> simp only [mixedVertexMeasure, hk, ite_true, ite_false] <;>
          infer_instance
      letI : ∀ k, SigmaFinite (A k) := hfinite _
      letI : ∀ k, SigmaFinite (B k) := hfinite _
      have hrest : (fun j => A (i.succAbove j)) = fun j => B (i.succAbove j) := by
        funext j
        have hj : i.succAbove j ≠ i := Fin.succAbove_ne _ _
        simp [A, B, mixedVertexMeasure, hj]
      have hAi : A i = μ := by simp [A, mixedVertexMeasure]
      have hBi : B i = ν := by simp [B, mixedVertexMeasure, hi]
      change (∫ x, f x ∂Measure.pi A) = _
      rw [← ih, reference_integral_pi_vertex A i f (hf _),
        reference_integral_pi_vertex B i f (hf _), hrest, hAi, hBi]
      exact integral_congr_ae (Filter.Eventually.of_forall (hvertex i))
  have h : mixedVertexMeasure μ ν (Finset.univ : Finset (Fin (n + 1))) = fun _ => μ :=
    funext fun _ => by simp [mixedVertexMeasure]
  rw [← h]
  exact hI Finset.univ

private theorem referenceLatticePoint_embedding : MeasurableEmbedding referenceLatticePoint where
  injective := by
    intro z w h
    funext k
    have hk := congrArg (fun x : ReferenceSamplingPlane => x k) h
    change (z k : ℝ) = (w k : ℝ) at hk
    exact_mod_cast hk
  measurable := measurable_of_countable _
  measurableSet_image' s _ := ((Set.to_countable s).image _).measurableSet

/-- Counting measure on the embedded lattice in cycles-per-unit coordinates. -/
@[expose] noncomputable def referenceSamplingCounting : Measure ReferenceSamplingPlane :=
  Measure.count.map referenceLatticePoint

instance : SigmaFinite referenceSamplingCounting :=
  referenceLatticePoint_embedding.sigmaFinite_map

private theorem reference_integral_samplingCounting
    (f : ReferenceSamplingPlane → ℂ)
    (hf : Summable (fun z : Fin 2 → ℤ => ‖f (referenceLatticePoint z)‖)) :
    (∫ x, f x ∂referenceSamplingCounting) = ∑' z : Fin 2 → ℤ, f (referenceLatticePoint z) := by
  rw [referenceSamplingCounting, referenceLatticePoint_embedding.integral_map]
  have hi : Integrable (fun z : Fin 2 → ℤ => f (referenceLatticePoint z)) Measure.count :=
    integrable_count_iff.mpr hf
  simp only [integral_countable hi, count_real_singleton, one_smul]

/-- Fixed-graph lattice/continuum transport for the causal reference
propagators, including derivative insertions. One-dimensional slices
are products over the incident lines with the other positions fixed.
Connectedness and shell decay are used to supply mixed integrability. -/
theorem criticalReferenceGraph_sampling_of_incident_slices
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1)
    (hsmall : 8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ <
      2 * Real.pi)
    {n : ℕ} (F : (Fin (n + 1) → ReferenceSamplingPlane) → ℂ)
    (hF : ∀ s : Finset (Fin (n + 1)), Integrable F
      (Measure.pi (fun i => if i ∈ s then referenceSamplingCounting else volume)))
    (hslice : ∀ (i : Fin (n + 1)) (y : Fin n → ReferenceSamplingPlane),
      ∃ (a : ℂ) (e : CriticalReferenceIncidentLine) (es : List CriticalReferenceIncidentLine),
        es.length + 1 ≤ 4 ∧ ∀ x,
        let C := D.cutoffConvention hdet
        let f := fun l : CriticalReferenceIncidentLine => (l.factor D hdet z hz).spectrum C
        F (i.insertNth x y) = a * referenceVertexAmplitude (f e) (es.map f) x) :
    (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) = ∫ x, F x := by
  change (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) =
    ∫ x, F x ∂Measure.pi (fun _ => volume)
  apply reference_integral_pi_eq_of_vertex_sampling _ _ F hF
  intro i y
  obtain ⟨a, e, es, he, hprod⟩ := hslice i y
  let C := D.cutoffConvention hdet
  let f := fun l : CriticalReferenceIncidentLine => (l.factor D hdet z hz).spectrum C
  let W := referenceVertexAmplitude (f e) (es.map f)
  have hnorm : Summable (fun l : Fin 2 → ℤ => ‖W (referenceLatticePoint l)‖) := by
    simpa only [W, referenceVertexAmplitude_eq_fourier] using
      referenceSchwartz_lattice_norm_summable (𝓕 (referenceVertexSpectrum (f e) (es.map f)))
  have hs := (criticalReference_vertexSampling D hdet z hz e es hsmall he).2
  change (∑' l : Fin 2 → ℤ, W (referenceLatticePoint l)) = ∫ x, W x at hs
  simp only [hprod]
  change (∫ x, a * W x ∂referenceSamplingCounting) = ∫ x, a * W x
  rw [integral_const_mul, integral_const_mul, reference_integral_samplingCounting W hnorm, hs]

/-- A line of a rooted reference contraction graph. The root position
is fixed at zero. Endpoint derivatives are included in the spectrum. -/
structure ReferenceSamplingGraphLine (C : AdaptedCutoffConvention) (n : ℕ) where
  tail : Option (Fin n)
  head : Option (Fin n)
  propagator : ReferenceCutoffFactor C

/-- A relative-position assignment with the root fixed at zero. -/
@[expose] def referenceSamplingGraphPosition {n : ℕ} (x : Fin n → ReferenceSamplingPlane) :
    Option (Fin n) → ReferenceSamplingPlane
  | none => 0
  | some i => x i

/-- Position amplitude of an oriented, possibly differentiated line. -/
@[expose] noncomputable def ReferenceSamplingGraphLine.amplitude
    {C : AdaptedCutoffConvention} {n : ℕ} (e : ReferenceSamplingGraphLine C n)
    (x : Fin n → ReferenceSamplingPlane) : ℂ :=
  𝓕 (e.propagator.spectrum C)
    (referenceSamplingGraphPosition x e.tail - referenceSamplingGraphPosition x e.head)

/-- The line is incident to the variable vertex, with the two endpoints
on different vertices. Tadpoles are constant in that position. -/
@[expose] def ReferenceSamplingGraphLine.Incident
    {C : AdaptedCutoffConvention} {n : ℕ} (e : ReferenceSamplingGraphLine C n) (i : Fin n) : Prop :=
  (e.tail = some i ∧ e.head ≠ some i) ∨ (e.head = some i ∧ e.tail ≠ some i)

private theorem referenceSamplingGraphPosition_insertNth_of_ne
    {n : ℕ} (i : Fin (n + 1)) (p : Option (Fin (n + 1))) (hp : p ≠ some i)
    (x : ReferenceSamplingPlane) (y : Fin n → ReferenceSamplingPlane) :
    referenceSamplingGraphPosition (i.insertNth x y) p =
      referenceSamplingGraphPosition (i.insertNth 0 y) p := by
  cases p with
  | none => rfl
  | some j =>
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (fun h : j = i => hp (congrArg some h))
    simp only [referenceSamplingGraphPosition, Fin.insertNth_apply_succAbove]

private noncomputable def ReferenceSamplingGraphLine.incidentFactor
    {C : AdaptedCutoffConvention} {n : ℕ} (e : ReferenceSamplingGraphLine C (n + 1))
    (i : Fin (n + 1)) (y : Fin n → ReferenceSamplingPlane) : ReferenceCutoffFactor C :=
  if e.tail = some i then
    e.propagator.withPositionShift (referenceSamplingGraphPosition (i.insertNth 0 y) e.head)
  else e.propagator.reverseMomentum.withPositionShift
    (referenceSamplingGraphPosition (i.insertNth 0 y) e.tail)

private theorem ReferenceSamplingGraphLine.amplitude_eq_incidentFactor
    {C : AdaptedCutoffConvention} {n : ℕ} (e : ReferenceSamplingGraphLine C (n + 1))
    (i : Fin (n + 1)) (y : Fin n → ReferenceSamplingPlane) (x : ReferenceSamplingPlane)
    (he : e.Incident i) :
    e.amplitude (i.insertNth x y) = 𝓕 ((e.incidentFactor i y).spectrum C) x := by
  rcases he with ⟨ht, hh⟩ | ⟨hh, ht⟩
  · rw [ReferenceSamplingGraphLine.amplitude, ReferenceSamplingGraphLine.incidentFactor,
      if_pos ht, ReferenceCutoffFactor.withPositionShift_fourier, ht,
      referenceSamplingGraphPosition_insertNth_of_ne i _ hh x y]
    simp only [referenceSamplingGraphPosition, Fin.insertNth_apply_same]
  · rw [ReferenceSamplingGraphLine.amplitude, ReferenceSamplingGraphLine.incidentFactor,
      if_neg ht, ReferenceCutoffFactor.withPositionShift_fourier,
      ReferenceCutoffFactor.reverseMomentum_fourier, SchwartzMap.fourierInv_coe,
      Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe, neg_sub, hh,
      referenceSamplingGraphPosition_insertNth_of_ne i _ ht x y]
    simp only [referenceSamplingGraphPosition, Fin.insertNth_apply_same]

private theorem ReferenceSamplingGraphLine.amplitude_eq_of_not_incident
    {C : AdaptedCutoffConvention} {n : ℕ} (e : ReferenceSamplingGraphLine C (n + 1))
    (i : Fin (n + 1)) (y : Fin n → ReferenceSamplingPlane) (x : ReferenceSamplingPlane)
    (he : ¬ e.Incident i) :
    e.amplitude (i.insertNth x y) = e.amplitude (i.insertNth 0 y) := by
  by_cases ht : e.tail = some i
  · have hh : e.head = some i := by
      by_contra h
      exact he (Or.inl ⟨ht, h⟩)
    simp only [ReferenceSamplingGraphLine.amplitude, ht, hh, sub_self]
  · have hh : e.head ≠ some i := fun h => he (Or.inr ⟨h, ht⟩)
    simp only [ReferenceSamplingGraphLine.amplitude,
      referenceSamplingGraphPosition_insertNth_of_ne i _ ht x y,
      referenceSamplingGraphPosition_insertNth_of_ne i _ hh x y]

set_option backward.isDefEq.respectTransparency false in
/-- Position factors for a list of external frequency directions at
a vertex. The frequencies use the same cycles-per-unit coordinates
as the Poisson summation theorem. -/
@[expose] noncomputable def referenceVertexJetWeight (vs : List ReferenceSamplingPlane)
    (x : ReferenceSamplingPlane) : ℂ :=
  (vs.map fun v => 2 * (Real.pi : ℂ) * Complex.I * (inner ℝ x v : ℂ)).prod

private theorem referenceSpectralJet_fourier_eq_weight
    (f : SchwartzMap ReferenceSamplingPlane ℂ) (vs : List ReferenceSamplingPlane)
    (x : ReferenceSamplingPlane) :
    𝓕 (referenceSpectralJet f vs) x = referenceVertexJetWeight vs x * 𝓕 f x := by
  induction vs with
  | nil => simp [referenceSpectralJet, referenceVertexJetWeight]
  | cons v vs ih =>
    rw [referenceSpectralJet_fourier_cons, ih]
    simp only [referenceVertexJetWeight, List.map_cons, List.prod_cons, mul_assoc]

/-- Fixed-graph Poisson replacement with all external Taylor factors.
Only the incident propagators enter the support radius at a vertex.
The local polynomial is absorbed by spectral differentiation. -/
theorem referenceSampling_graphProductTaylor_eq_integral
    (C : AdaptedCutoffConvention) {n : ℕ} {E : Type*} [Fintype E]
    (line : E → ReferenceSamplingGraphLine C (n + 1)) (weight : ℂ)
    (jets : Fin (n + 1) → List ReferenceSamplingPlane)
    (hsmall : 8 * C.s0.val * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ < 2 * Real.pi) :
    let F := fun x => (weight * ∏ e, (line e).amplitude x) *
      ∏ i, referenceVertexJetWeight (jets i) (x i)
    (∀ i : Fin (n + 1), ∃ S : Finset E, (∀ e, e ∈ S ↔ (line e).Incident i) ∧
      S.Nonempty ∧ S.card ≤ 4) →
    (∀ s : Finset (Fin (n + 1)), Integrable F
      (Measure.pi (fun i => if i ∈ s then referenceSamplingCounting else volume))) →
    (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) = ∫ x, F x := by
  classical
  intro F hdegree hF
  change (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) =
    ∫ x, F x ∂Measure.pi (fun _ => volume)
  apply reference_integral_pi_eq_of_vertex_sampling referenceSamplingCounting volume F hF
  intro i y
  obtain ⟨S, hS, ⟨e, he⟩, hd⟩ := hdegree i
  let O := Finset.univ.filter (fun a : E => a ∉ S)
  let c := weight * ∏ a ∈ O, (line a).amplitude (i.insertNth 0 y)
  let L := (S.erase e).toList
  let factor (a : E) := (line a).incidentFactor i y
  let A := referenceVertexAmplitude ((factor e).spectrum C) (L.map fun a => (factor a).spectrum C)
  have hsplit : S ∪ O = Finset.univ := by
    ext a
    by_cases ha : a ∈ S <;> simp [O, ha]
  have hdisjoint : Disjoint S O := Finset.disjoint_left.mpr (by simp [O])
  have heq (x : ReferenceSamplingPlane) :
      (weight * ∏ a, (line a).amplitude (i.insertNth x y)) = c * A x := by
    have hO : (∏ a ∈ O, (line a).amplitude (i.insertNth x y)) =
        ∏ a ∈ O, (line a).amplitude (i.insertNth 0 y) := by
      apply Finset.prod_congr rfl
      intro a ha
      have hn : a ∉ S := (Finset.mem_filter.mp ha).2
      exact (line a).amplitude_eq_of_not_incident i y x (fun h => hn ((hS a).mpr h))
    have hI : (∏ a ∈ S, (line a).amplitude (i.insertNth x y)) =
        ∏ a ∈ S, 𝓕 ((factor a).spectrum C) x := by
      apply Finset.prod_congr rfl
      exact fun a ha => (line a).amplitude_eq_incidentFactor i y x ((hS a).mp ha)
    have hL : (L.map (fun a => 𝓕 ((factor a).spectrum C) x)).prod =
        ∏ a ∈ S.erase e, 𝓕 ((factor a).spectrum C) x := by
      exact Finset.prod_map_toList _ _
    change weight * (∏ a, (line a).amplitude (i.insertNth x y)) = _
    rw [← hsplit, Finset.prod_union hdisjoint, hO, hI]
    have hP := Finset.mul_prod_erase S (fun a => 𝓕 ((factor a).spectrum C) x) he
    simp only [c, A, referenceVertexAmplitude, List.map_map, Function.comp_def, hL]
    rw [← hP]
    ring
  have hlen : (L.map factor).length + 1 ≤ 4 := by
    simpa only [List.length_map, L, Finset.length_toList,
      Finset.card_erase_add_one he] using hd
  let J := referenceSpectralJet
    (referenceVertexSpectrum ((factor e).spectrum C)
      (L.map fun a => (factor a).spectrum C)) (jets i)
  let b := ∏ j : Fin n, referenceVertexJetWeight (jets (i.succAbove j)) (y j)
  have hslice (x : ReferenceSamplingPlane) :
      F (i.insertNth x y) = (c * b) * (𝓕 J) x := by
    change (weight * ∏ a, (line a).amplitude (i.insertNth x y)) *
      (∏ j, referenceVertexJetWeight (jets j) ((i.insertNth x y : Fin (n + 1) → ReferenceSamplingPlane) j)) = _
    rw [heq, Fin.prod_univ_succAbove _ i, Fin.insertNth_apply_same]
    simp only [Fin.insertNth_apply_succAbove, J, referenceSpectralJet_fourier_eq_weight,
      A, b, referenceVertexAmplitude_eq_fourier]
    ring
  have hp := (allOrderReferenceSampling_adaptedTaylorJet C (factor e) (L.map factor)
    hsmall hlen (jets i)).2
  have hs : (∑' z : Fin 2 → ℤ, (𝓕 J) (referenceLatticePoint z)) = ∫ x, (𝓕 J) x := by
    simpa only [J, List.map_map, Function.comp_def] using hp
  have hnorm := referenceSchwartz_lattice_norm_summable (𝓕 J)
  simp only [hslice]
  rw [integral_const_mul, integral_const_mul, reference_integral_samplingCounting _ hnorm, hs]

/-- The graph replacement specialized to undifferentiated external
momenta. Endpoint derivatives are included in the propagators. -/
theorem referenceSampling_graphProduct_eq_integral
    (C : AdaptedCutoffConvention) {n : ℕ} {E : Type*} [Fintype E]
    (line : E → ReferenceSamplingGraphLine C (n + 1)) (weight : ℂ)
    (hsmall : 8 * C.s0.val * ‖(referenceEuclideanA C).symm.toContinuousLinearMap‖ < 2 * Real.pi) :
    let F := fun x => weight * ∏ e, (line e).amplitude x
    (∀ i : Fin (n + 1), ∃ S : Finset E, (∀ e, e ∈ S ↔ (line e).Incident i) ∧
      S.Nonempty ∧ S.card ≤ 4) →
    (∀ s : Finset (Fin (n + 1)), Integrable F
      (Measure.pi (fun i => if i ∈ s then referenceSamplingCounting else volume))) →
    (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) = ∫ x, F x := by
  simpa only [referenceVertexJetWeight, List.map_nil, List.prod_nil, Finset.prod_const_one,
    mul_one] using referenceSampling_graphProductTaylor_eq_integral C line weight (fun _ => []) hsmall

/-- Use a shell of the causal absorbed reference, with any actual
endpoint derivatives, as a line in the relative-coordinate graph. -/
@[expose] noncomputable def criticalReferenceSamplingGraphLine
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1) {n : ℕ}
    (tail head : Option (Fin n)) (shell : ℕ) (flavor : Fin 2)
    (derivatives : List ReferenceSamplingPlane) :
    ReferenceSamplingGraphLine (D.cutoffConvention hdet) n :=
  ⟨tail, head, derivatives.foldl ReferenceCutoffFactor.withPositionDerivative
    (criticalReferenceSamplingFactor D hdet z hz flavor shell)⟩

/-- A black-to-white Wick line with the exact lattice endpoint jets.
Reversing the spectral momentum realizes the positive inverse phase
in the common Fourier amplitude representation. -/
@[expose] noncomputable def criticalReferenceWickGraphLine
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz : ∀ k, |z k| < 1) {n : ℕ}
    (tail head : Option (Fin n)) (shell : ℕ) (w : Fin 2)
    (m m' : JetMultiIndex) : ReferenceSamplingGraphLine (D.cutoffConvention hdet) n :=
  let f := criticalReferenceSamplingFactor D hdet z hz w shell
  let q := fun p : ReferenceSamplingPlane => referencePairCoordinates ((2 * Real.pi) • p)
  let J := fun p => jetLegMultiplier (jetBlackLabel w) m (q p) *
    jetLegMultiplier (jetWhiteLabel w) m' (q p)
  let hq : ContDiff ℝ ∞ q := referencePairCoordinates.toContinuousLinearMap.contDiff.comp
    (by fun_prop)
  ⟨tail, head, (f.withMultiplier J
    (((jetLegMultiplier_contDiff (jetBlackLabel w) m).comp hq).mul
      ((jetLegMultiplier_contDiff (jetWhiteLabel w) m').comp hq))).reverseMomentum⟩

/-- Each Wick edge in the rooted graph agrees with the exact normalized
lattice contraction evaluated at the difference of its two sites. -/
theorem criticalReferenceWickGraphLine_amplitude_lattice
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1) {n : ℕ}
    (tail head : Option (Fin n)) (shell : ℕ) (w : Fin 2)
    (m m' : JetMultiIndex) (x : Fin n → ℤ × ℤ) :
    let d := criticalHalfCutoff D
    let g := criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff D 0) true)
      z (criticalCumulativeNormalization z) true shell
    let y := fun i => referenceLatticePoint ![(x i).1, (x i).2]
    let atSite : Option (Fin n) → ℤ × ℤ := fun i => i.elim 0 x
    (criticalReferenceWickGraphLine D hdet z hz tail head shell w m m').amplitude y =
      jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g v)) m m' w
        (atSite tail - atSite head) := by
  intro d g y atSite
  have hpos (i : Option (Fin n)) : referenceSamplingGraphPosition y i =
      referenceLatticePoint ![(atSite i).1, (atSite i).2] := by
    cases i with
    | none =>
      apply WithLp.ofLp_injective
      funext a
      fin_cases a <;> simp [referenceSamplingGraphPosition, referenceLatticePoint, atSite]
    | some i => rfl
  have hdif : referenceSamplingGraphPosition y tail - referenceSamplingGraphPosition y head =
      referenceLatticePoint ![(atSite tail - atSite head).1, (atSite tail - atSite head).2] := by
    rw [hpos, hpos]
    apply WithLp.ofLp_injective
    funext a
    fin_cases a <;> simp [referenceLatticePoint]
  unfold ReferenceSamplingGraphLine.amplitude
  dsimp only [criticalReferenceWickGraphLine]
  rw [ReferenceCutoffFactor.reverseMomentum_fourier, hdif,
    criticalReference_latticePairing_eq_samplingFactor D hdet z hz₀ hz]
  rw [SchwartzMap.fourierInv_coe]
  apply congrArg (fun F : ReferenceSamplingPlane → ℂ => 𝓕⁻ F
    (referenceLatticePoint ![(atSite tail - atSite head).1, (atSite tail - atSite head).2]))
  funext p
  rw [ReferenceCutoffFactor.withMultiplier_spectrum]

private theorem reference_integral_pi_samplingCounting
    {n : ℕ} (F : (Fin n → ReferenceSamplingPlane) → ℂ)
    (hF : Integrable F (Measure.pi (fun _ => referenceSamplingCounting))) :
    (∫ x, F x ∂Measure.pi (fun _ => referenceSamplingCounting)) =
      ∑' z : Fin n → Fin 2 → ℤ, F (fun i => referenceLatticePoint (z i)) := by
  let μ := Measure.pi (fun _ : Fin n => (Measure.count : Measure (Fin 2 → ℤ)))
  have hμ : μ = Measure.count := by
    apply Measure.ext_of_singleton
    intro x
    simp only [μ, Measure.pi_singleton, Measure.count_singleton, Finset.prod_const_one]
  let e (z : Fin n → Fin 2 → ℤ) (i : Fin n) := referenceLatticePoint (z i)
  have he : MeasurableEmbedding e :=
    { injective := fun x y h => funext fun i =>
        referenceLatticePoint_embedding.injective (congrFun h i)
      measurable := measurable_of_countable _
      measurableSet_image' := fun u _ => ((Set.to_countable u).image _).measurableSet }
  have hmap : μ.map e = Measure.pi (fun _ => referenceSamplingCounting) :=
    (measurePreserving_pi (fun _ : Fin n => Measure.count)
      (fun _ => referenceSamplingCounting) (fun _ =>
        ⟨referenceLatticePoint_embedding.measurable, rfl⟩)).map_eq
  have hi := he.integrable_map_iff.mp (hmap.symm ▸ hF)
  rw [hμ] at hi
  rw [← hmap, he.integral_map, hμ]
  change (∫ x, (F ∘ e) x ∂Measure.count) = ∑' x, (F ∘ e) x
  rw [integral_countable hi]
  simp only [count_real_singleton, one_smul]

/-- Fixed-order replacement for a rooted product of actual Wick lines.
The endpoints and both derivative labels are used without moving the
field normalization. All scalar graph weights pass through unchanged.
The valence and mixed integrability hypotheses are graph properties. -/
theorem criticalReferenceWickGraph_tsum_eq_continuum_of_mixed
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2)
    (z : ℕ → ℝ) (hz₀ : z 0 = 0) (hz : ∀ k, |z k| < 1)
    {n : ℕ} {E : Type*} [Fintype E] (tail head : E → Option (Fin (n + 1)))
    (shell : E → ℕ) (w : E → Fin 2) (black white : E → JetMultiIndex) (a : ℂ)
    (hsmall : 8 * D.shell.dStar.val *
      ‖(referenceEuclideanA (D.cutoffConvention hdet)).symm.toContinuousLinearMap‖ <
      2 * Real.pi) :
    let line e := criticalReferenceWickGraphLine D hdet z hz (tail e) (head e)
      (shell e) (w e) (black e) (white e)
    let F x := a * ∏ e, (line e).amplitude x
    let g := criticalCausalShells (criticalHalfCutoff D)
      (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) true)
      z (criticalCumulativeNormalization z) true
    (∀ i : Fin (n + 1), ∃ S : Finset E, (∀ e, e ∈ S ↔ (line e).Incident i) ∧
      S.Nonempty ∧ S.card ≤ 4) →
    (∀ S : Finset (Fin (n + 1)), Integrable F
      (Measure.pi (fun i => if i ∈ S then referenceSamplingCounting else volume))) →
    (∑' x : Fin (n + 1) → Fin 2 → ℤ,
      let atSite : Option (Fin (n + 1)) → ℤ × ℤ := fun i => i.elim 0 (fun j => (x j 0, x j 1))
      a * ∏ e, jetShellMultiplierJets (fun v => jetShellInverseDensity 1 (g (shell e) v))
        (black e) (white e) (w e) (atSite (tail e) - atSite (head e))) = ∫ x, F x := by
  classical
  intro line F g hdeg hF
  have hgraph := referenceSampling_graphProduct_eq_integral (D.cutoffConvention hdet)
    line a hsmall hdeg hF
  have hlat : Integrable F (Measure.pi (fun _ => referenceSamplingCounting)) := by
    simpa only [Finset.mem_univ, ite_true] using hF Finset.univ
  rw [reference_integral_pi_samplingCounting F hlat] at hgraph
  refine Eq.trans (tsum_congr fun x => ?_) hgraph
  change a * (∏ e, _) = a * ∏ e, (line e).amplitude (fun i => referenceLatticePoint (x i))
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  have hvec (i : Fin (n + 1)) : ![x i 0, x i 1] = x i := by
    funext j
    fin_cases j <;> rfl
  have h := criticalReferenceWickGraphLine_amplitude_lattice D hdet z hz₀ hz (tail e) (head e)
    (shell e) (w e) (black e) (white e) (fun i => (x i 0, x i 1))
  simpa only [hvec] using h.symm

/-- A product decay majorant with summable lattice restrictions and
integrable continuum factors supplies all mixed-measure integrability
conditions at once, including intermediate Poisson replacements. -/
theorem referenceSampling_integrable_mixed_of_product_bound
    {n : ℕ} (F : (Fin n → ReferenceSamplingPlane) → ℂ)
    (hF : Measurable F) (m : Fin n → ReferenceSamplingPlane → ℝ)
    (hvol : ∀ i, Integrable (m i) volume)
    (hlat : ∀ i, Integrable (m i) referenceSamplingCounting)
    (hbound : ∀ x, ‖F x‖ ≤ ∏ i, ‖m i (x i)‖) (S : Finset (Fin n)) :
    Integrable F (Measure.pi (fun i => if i ∈ S then referenceSamplingCounting else volume)) := by
  let μ (i : Fin n) := if i ∈ S then referenceSamplingCounting else volume
  letI (i : Fin n) : SigmaFinite (μ i) := by
    by_cases h : i ∈ S <;> simp only [μ, h, ite_true, ite_false] <;> infer_instance
  have hi (i : Fin n) : Integrable (m i) (μ i) := by
    by_cases h : i ∈ S
    · simpa only [μ, ite_eq_left h] using hlat i
    · simpa only [μ, ite_eq_right h] using hvol i
  have hp : Integrable (fun x : Fin n → ReferenceSamplingPlane => ∏ i, ‖m i (x i)‖)
      (Measure.pi μ) := MeasureTheory.Integrable.fintype_prod (fun i => (hi i).norm)
  exact hp.mono' hF.aestronglyMeasurable (Filter.Eventually.of_forall hbound)

end TiltedIsing.Impl.RG
