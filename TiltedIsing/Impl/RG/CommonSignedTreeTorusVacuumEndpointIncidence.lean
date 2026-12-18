-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumAllocatedOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumSourceIncidence
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningAllocation
import Mathlib.Tactic

/-! # Source incidences of the actual allocated endpoint amplitudes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge

private theorem directional_exponential_linear
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X →L[ℂ] ℂ) (c d : ℂ) (vs : List X) (x : X) :
    sourceDirectionalDerivative vs (fun y => c * Complex.exp (L y) - d) x =
      c * (vs.map L).prod * Complex.exp (L x) - (if vs = [] then d else 0) := by
  induction vs generalizing x with
  | nil => simp [sourceDirectionalDerivative]
  | cons v vs ih =>
    rw [sourceDirectionalDerivative]
    have he :
        sourceDirectionalDerivative vs (fun y => c * Complex.exp (L y) - d) =
          fun y => c * (vs.map L).prod * Complex.exp (L y) - (if vs = [] then d else 0) := funext ih
    rw [he]
    let C := c * (vs.map L).prod
    have h := ((L.hasFDerivAt (x := x)).cexp.const_mul C).sub_const (if vs = [] then d else 0)
    change fderiv ℂ (fun y => C * Complex.exp (L y) - (if vs = [] then d else 0)) x v = _
    rw [h.fderiv]
    simp only [smul_apply, smul_eq_mul, List.map_cons, List.prod_cons,
      List.cons_ne_nil, ite_false, sub_zero, C]
    ring

/-- The finite source projection adds every source label with the
specified orbit. The corresponding linear functional evaluates a
single labelled direction by the original incidence indicator. -/
private noncomputable def vacuumEndpointSourceLinear
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (P : Finset (RGTorusEdgeOrbit T)) :
    CoefficientRgFiniteSource E →L[ℂ] ℂ :=
  ∑ e : E, if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) ∈ P then
    ContinuousLinearMap.proj e else 0

private theorem vacuumEndpointSourceLinear_apply
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (P : Finset (RGTorusEdgeOrbit T))
    (X : CoefficientRgFiniteSource E) :
    vacuumEndpointSourceLinear T E P X = ∑ q ∈ P, torusFirstStepProjectSources T E X q := by
  unfold vacuumEndpointSourceLinear torusFirstStepProjectSources
  rw [Finset.sum_comm]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs with h
  · rw [ContinuousLinearMap.proj_apply, Finset.sum_eq_single_of_mem _ h]
    · simp
    · intro q _ hq
      simp [Ne.symm hq]
  · rw [zero_apply]
    symm
    apply Finset.sum_eq_zero
    intro q hq
    have hne : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) ≠ q :=
      fun he => h (he.symm ▸ hq)
    simp [hne]

private theorem vacuumEndpointSourceLinear_single
    (T : RGTorusShape) (E : Finset CoefficientRgEdge) (P : Finset (RGTorusEdgeOrbit T)) (e : E) :
    vacuumEndpointSourceLinear T E P (Pi.single e 1) =
      if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) ∈ P then 1 else 0 := by
  unfold vacuumEndpointSourceLinear
  simp only [sum_apply]
  rw [Finset.sum_eq_single e]
  · by_cases h : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) ∈ P <;> simp [h]
  · intro v _ hv
    by_cases h : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge v.val) ∈ P <;>
      simp [h, Pi.single_eq_of_ne hv]
  · simp

/-- The allocated coefficient of the actual physical endpoint is zero
unless each source label is incident to that input. An unmarked free
input contributes zero. For every allowed labelled allocation the
source contributes one, with the bare signed activity unchanged.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalTorusOuterAmplitude_directional_eq_incidence
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (p : TorusFirstTreesInput T J)
    {E : Finset CoefficientRgEdge} (vs : List E) :
    let c := torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar D β ξ hT cut.cutoff.weights y p
    let footprint := torusFirstTreesInputSourceEdges p
    let row (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) p
    sourceDirectionalDerivative (vs.map (fun e => Pi.single e 1)) row 0 =
      if torusFirstTreesPureSource p = true ∧ vs = [] then 0
      else c * (vs.map (fun e => if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val) ∈
        footprint then (1 : ℂ) else 0)).prod := by
  intro c footprint row
  let L := vacuumEndpointSourceLinear T E footprint
  let d : ℂ := if torusFirstTreesPureSource p then c else 0
  have hr : row = fun X => c * Complex.exp (L X) - d := by
    funext X
    rw [show L X = _ from vacuumEndpointSourceLinear_apply T E footprint X]
    cases p with
    | inl P =>
      simp [row, physicalTorusOuterAmplitude, torusFirstTreesInputSourceFactor, footprint, d, c,
        torusFirstTreesInputSourceEdges, torusFirstTreesPureSource, rgTorusPatternSourceMultiplier,
        Complex.exp_sum, mul_assoc]
    | inr z =>
      simp [row, physicalTorusOuterAmplitude, torusFirstTreesInputSourceFactor, footprint, d, c,
        torusFirstTreesInputSourceEdges, torusFirstTreesPureSource]
      ring
  rw [hr, directional_exponential_linear]
  simp only [map_zero, Complex.exp_zero, mul_one, List.map_map, Function.comp_def, L,
    vacuumEndpointSourceLinear_single]
  by_cases h : vs = [] <;> by_cases hp : torusFirstTreesPureSource p = true <;> simp [h,hp,d]

/-- A nonzero coefficient of an actual allocation determines each source
incidence on the chosen embedded endpoints. This supplies the offsets
of the source-rooted tree change of variables, including the two labels
in a repeated derivative. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem physicalVacuumAllocatedEndpoint_exists_sourceIncidences
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} {r m : ℕ}
    (p : Fin (r+1) → TorusFirstTreesInput T J)
    (P : Fin (r+1) → TorusFirstTreesPlanarInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis)) ((P v).support : Set HexVertex))
    (hp : ∀ v, (p v).map id Subtype.val = (P v).project T (hi v))
    {E : Finset CoefficientRgEdge} (e : Fin (m+1) → E) (owner : Fin (m+1) → Fin (r+1)) :
    let row v (X : CoefficientRgFiniteSource E) :=
      physicalTorusOuterAmplitude D β ξ hT cut y (torusFirstStepProjectSources T E X) (p v)
    let direction (j : Fin (m+1)) : CoefficientRgFiniteSource E := Pi.single (e j) 1
    (∏ v, sourceDirectionalDerivative (sourceAllocatedDirections owner direction v) (row v) 0) ≠ 0 →
    ∃! a : Fin (m+1) → CoefficientRgEdge, ∀ j,
      torusFirstStepSourceEdge (a j) ∈ (P (owner j)).edges ∧
        (a j).2 = (e j).val.2 ∧ (a j).1 - (e j).val.1 ∈ rgPeriodLattice T.basis := by
  intro row direction hnonzero
  apply vacuumSourceIncidence_exists_unique_of_embedded T P hi (Subtype.val ∘ e) owner
  intro j
  let v := owner j
  let vs := sourceAllocatedDirections owner e v
  let U := torusFirstTreesInputSourceEdges (p v)
  have hdir : sourceAllocatedDirections owner direction v =
      vs.map (fun a : E => (Pi.single a 1 : CoefficientRgFiniteSource E)) := by
    unfold vs sourceAllocatedDirections
    rw [List.map_filterMap]
    have hWord :
        (List.ofFn fun j => (owner j, direction j)) =
          (List.ofFn fun j => (owner j, e j)).map
            (fun a => (a.1, (Pi.single a.2 1 : CoefficientRgFiniteSource E))) := by
      rw [List.map_ofFn]
      rfl
    rw [hWord, List.filterMap_map]
    apply List.filterMap_congr
    intro a _
    by_cases h : a.1 = v <;> simp [h]
  have hv : sourceDirectionalDerivative (sourceAllocatedDirections owner direction v) (row v) 0 ≠ 0 :=
    fun h => hnonzero (Finset.prod_eq_zero (Finset.mem_univ v) h)
  rw [hdir, physicalTorusOuterAmplitude_directional_eq_incidence D β ξ hT cut y (p v) vs] at hv
  have hj : e j ∈ vs := by
    apply List.mem_filterMap.mpr
    exact ⟨(owner j,e j), List.mem_ofFn.mpr ⟨j,rfl⟩, by simp [v]⟩
  have hsource : rgPlanarEdgeOrbit T (torusFirstStepSourceEdge (e j).val) ∈ U := by
    by_contra h
    apply hv
    have hz : (vs.map (fun a => if rgPlanarEdgeOrbit T (torusFirstStepSourceEdge a.val) ∈ U then
        (1 : ℂ) else 0)).prod = 0 := by
      apply List.prod_eq_zero
      exact List.mem_map.mpr ⟨e j,hj,ite_eq_right h⟩
    split_ifs <;> simp [U, hz]
  let projected := (P v).project T (hi v)
  have hedges (R : TorusFirstTreesPlanarInput)
      (hR : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (R.support : Set HexVertex)) :
      ((R.project T hR).elim id torusFirstTreesFreeSourcePattern).val =
        R.edges.image (rgPlanarEdgeOrbit T) := by
    cases R <;> rfl
  have hU : U = ((p v).map id Subtype.val).elim (fun p => p.val) (fun e => {e}) := by
    unfold U
    cases p v <;> rfl
  have hm : ((p v).map id Subtype.val).elim (fun p => p.val) (fun e => {e}) =
      (projected.elim id torusFirstTreesFreeSourcePattern).val := by
    rw [hp v]
    change projected.elim (fun p => p.val) (fun e => {e}) =
      (projected.elim id torusFirstTreesFreeSourcePattern).val
    cases projected <;> rfl
  rw [hU, hm, hedges (P v) (hi v)] at hsource
  exact hsource

end TiltedIsing.Impl.RG.Packet3

