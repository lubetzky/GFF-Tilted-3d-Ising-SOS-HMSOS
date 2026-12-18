-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletSourcePrefactor
import Mathlib.Tactic

/-! # Signed prefactors for sampled ultraviolet source increments -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann Lozenge RG
open scoped BigOperators Classical

/-- The zero-lift product of slot phases of the regular selected input charts. -/
@[expose] noncomputable def hmsosSampledUVSlotProduct (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) {r : ℕ}
    (p : Fin (r + 1) → FirstTreeCanonicalInput) (y : Fin 3 → ℂ) : ℂ :=
  ∏ v, ∏ i, torusFirstStepSlotPhase y (firstTreeCanonicalInputData L M (p v)).2.2 0 i true *
    torusFirstStepSlotPhase y (firstTreeCanonicalInputData L M (p v)).2.2 0 i false

/-- Scalars on the two charts of one regular UV history. Their relation
involves the slot phases only, including when the source increment is zero. -/
structure HmsosSampledUVPrefactors (slotProduct : ℂ) where
  torus : ℂ
  plane : ℂ
  transport : torus * slotProduct = plane

/-- The input word phase in the physical combined carrier. An interaction
uses the canonical ordering. The free vertex already has the order of
the two selected slots. Lemma 4.2 [`lem:pattern-algebra`]; Remark 4.5 [`rem:rg-sources`]; Step 6 of the proof of Proposition 5.12 [`st:first-sources`]. -/
@[expose] noncomputable def hmsosSampledUVSourceWordPhase (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) : FirstSourceCombinedInput → ℂ
  | .inl p => firstTreeCanonicalWordPhase L M p
  | .inr _ => 1

/-- The phase applies to the original combined word at every assignment to
its slots. In particular the free vertex keeps its actual paired sign. -/
theorem hmsosSampledUVSourceWordPhase_spec (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (p : FirstSourceCombinedInput) (N : Type) [AddCommGroup N] [Module ℂ N]
    (v : Fin (firstSourceCombinedData L M p).1 × Bool → N) :
    ((firstSourceCombinedWord L M p).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod =
      hmsosSampledUVSourceWordPhase L M p •
        ((List.ofFn (fun i : Fin (firstSourceCombinedData L M p).1 => (i, true)) ++
          List.ofFn (fun i : Fin (firstSourceCombinedData L M p).1 => (i, false))).map
            (fun x => ExteriorAlgebra.ι ℂ (v x))).prod := by
  cases p with
  | inl p => exact firstTreeCanonicalWordPhase_spec L M p N v
  | inr e =>
    change Fin 1 × Bool → N at v
    have hword :
        List.ofFn (fun i : Fin 1 => (i, true)) ++ List.ofFn (fun i : Fin 1 => (i, false)) =
          [(0, true), (0, false)] := rfl
    change _ = (1 : ℂ) • ((List.ofFn (fun i : Fin 1 => (i, true)) ++
      List.ofFn (fun i : Fin 1 => (i, false))).map (fun x => ExteriorAlgebra.ι ℂ (v x))).prod
    rw [hword, one_smul]
    rfl

private theorem sampledUVFreeChart_positions (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (e : FirstSourceEdge) :
    let c := firstTreeCanonicalInputData L M (hmsosSampledUVSourceChart (.inr e))
    c.1 = 1 ∧ (∀ i : Fin c.1, c.2.2.black i = e.1 ∧
      c.2.2.white i = honeycombNeighborCoord e.1 e.2) := by
  dsimp only
  rw [hmsosSampledUVSourceChart_data]
  exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

/-- The projected original torus word in selected site order. The phase
here is prior to the signed fast-colour exchange. That exchange
contributes the same power of `-1`, leaving the planar word phase. Lemma 4.2 [`lem:pattern-algebra`]; Remark 4.5 [`rem:rg-sources`]; the proof of Theorem 5.15 [`thm:torus-first-step`]. -/
theorem hmsosSampledUVProjectedSourceWordPhase_spec (T : RGTorusShape) (L : ℕ+)
    (M : Dimers.PlaneHoneycombMatching) (p : FirstSourceCombinedInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart p).1 : Set HexVertex))
    {N : Type} [AddCommGroup N] [Module ℂ N]
    (field : Fin (torusFirstStepSiteCount T) × Fin 2 → N) :
    let p' := hmsosSampledUVSourceChart p
    let P := torusFirstTrees_projectPlanarPattern T p'.1 hi
    let n := (firstTreeCanonicalInputData L M p').1
    let ST := torusFirstStepCanonicalProjectedPatch T L M p' hi
    let B (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.black i).val.1, (0 : Fin 2))
    let W (i : Fin n) := ((rgBerezinCoordinateIndex T).symm (ST.white i).val.1, (1 : Fin 2))
    ((torusFirstTreesPatternWord P).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod =
      (hmsosSampledUVSourceWordPhase L M p * (-1 : ℂ) ^ n) •
        ((List.ofFn W ++ List.ofFn B).map (fun x => ExteriorAlgebra.ι ℂ (field x))).prod := by
  cases p with
  | inl p =>
    simpa only [hmsosSampledUVSourceChart, hmsosSampledUVSourceWordPhase, mul_comm] using
      torusFirstStep_projectedWord_phase T L M p hi field
  | inr e =>
    intro p' P n ST B W
    let edge := (blackVertex e.1, whiteVertex (honeycombNeighborCoord e.1 e.2))
    let torusEdge := rgPlanarEdgeOrbit T edge
    have hedges : P.val = {torusEdge} := by
      change (torusFirstTrees_projectPlanarPattern T p'.1 hi).val = _
      rw [torusFirstStep_projectPlanarPattern_edges]
      change (rgPlanarPatternEdges (firstSourceFreePattern e)).image (rgPlanarEdgeOrbit T) = _
      have he : rgPlanarPatternEdges (firstSourceFreePattern e) = {edge} := by
        ext z
        simp [rgPlanarPatternEdges, firstSourceFreePattern, edge]
      rw [he, Finset.image_singleton]
    have hword : torusFirstTreesPatternWord P = torusFirstTreesPatternEdgeWord torusEdge := by
      unfold torusFirstTreesPatternWord
      simp only [hedges, Finset.toList_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    obtain ⟨hn, hpos⟩ := sampledUVFreeChart_positions L M e
    change n = 1 at hn
    have hB (i : Fin n) : B i = ((rgBerezinCoordinateIndex T).symm
        (rgBerezinBlackEndpoint torusEdge).1, 0) := by
      change ((rgBerezinCoordinateIndex T).symm
        (quotientHex (rgPeriodLattice T.basis)
          (blackVertex ((firstTreeCanonicalInputData L M p').2.2.black i))).1, 0) = _
      rw [(hpos i).1, torusFirstStep_planarEdgeOrbit_black]
      rfl
    have hW (i : Fin n) : W i = ((rgBerezinCoordinateIndex T).symm
        (rgBerezinWhiteEndpoint torusEdge).1, 1) := by
      change ((rgBerezinCoordinateIndex T).symm
        (quotientHex (rgPeriodLattice T.basis)
          (whiteVertex ((firstTreeCanonicalInputData L M p').2.2.white i))).1, 1) = _
      have hAdj : honeycomb.Adj edge.1 edge.2 :=
        (honeycomb_adj_black_iff e.1 _).2 ⟨e.2, rfl⟩
      rw [(hpos i).2, torusFirstStep_planarEdgeOrbit_white T edge hAdj]
      have hanchor : tileBlackAnchor edge = e.1 := rfl
      simp only [firstNodeOrientEdge, hanchor]
      rw [show edgeOrientation edge.1 edge.2 = e.2 from edgeOrientation_blackNeighbor _ _]
    have hB' : B = fun _ => ((rgBerezinCoordinateIndex T).symm
        (rgBerezinBlackEndpoint torusEdge).1, 0) := funext hB
    have hW' : W = fun _ => ((rgBerezinCoordinateIndex T).symm
        (rgBerezinWhiteEndpoint torusEdge).1, 1) := funext hW
    rw [hword, hB', hW']
    simp only [hmsosSampledUVSourceWordPhase, one_mul, torusFirstTreesPatternEdgeWord,
      hn, pow_one, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- The signed source tuple on the physical regular torus and planar charts.
The selected matrices and the slot product are fixed independently of the
amplitude. The tuple includes repeated and free-source inputs.
The proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
@[expose] noncomputable def hmsosSampledUVSourcePrefactors
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstSourceCombinedInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (hmsosSampledUVSourceChart (p v)).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (A : (HexVertex × HexVertex) → ℂ) (J : Finset FirstSourceEdge) (B : FirstSourceEdge → ℂ) :
    HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M (hmsosSampledUVSourceChart ∘ p) y) := by
  let p' v := hmsosSampledUVSourceChart (p v)
  let Sc v := (firstTreeCanonicalInputData L M (p' v)).2.2
  let K v := rgTorusPatchMatrix (torusFirstStepCanonicalProjectedPatch T L M (p' v) (hi v))
    (torusEntropyPatches_actualBerezinPatchKernel T w y)
  let φ v := hmsosSampledUVSourceWordPhase L M (p v)
  let α v := firstSourceCombinedCoefficient Q w y A J B (p v)
  let α₀ v := firstSourceCombinedCoefficient Q w (fun _ => 1) A J B (p v)
  refine ⟨∏ v, φ v * (α v / (K v).det),
    ∏ v, φ v * (α₀ v / (selectedPatchMatrix (Sc v) w).det), ?_⟩
  unfold hmsosSampledUVSlotProduct
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have h := hmsosSampledUVSourcePrefactor_eq F T hT Q L M (p v) (hi v) (hsmall v) w y
    hy0 hy1 hy2 A J B
  let phase := ∏ i, torusFirstStepSlotPhase y (Sc v) 0 i true *
    torusFirstStepSlotPhase y (Sc v) 0 i false
  change φ v * (α v / (K v).det) * phase = _
  change α v / (K v).det * phase = α₀ v / (selectedPatchMatrix (Sc v) w).det at h
  rw [mul_assoc, h]

/-- Subtracting two amplitudes on the same charts commutes with transport.
The zero-amplitude specialization carries the source increment through
the winding estimate inside the sum over lifts. -/
@[expose] def HmsosSampledUVPrefactors.sub {s : ℂ}
    (a b : HmsosSampledUVPrefactors s) : HmsosSampledUVPrefactors s where
  torus := a.torus - b.torus
  plane := a.plane - b.plane
  transport := by rw [sub_mul, a.transport, b.transport]

/-- The physical signed coefficient at the given sources minus its
zero-source value, on both charts of the same history. The same chart
carries the subtraction when one or more inputs are free edges. -/
@[expose] noncomputable def hmsosSampledUVSourceIncrementPrefactors
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) {r : ℕ} (p : Fin (r + 1) → FirstSourceCombinedInput)
    (hi : ∀ v, Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset (hmsosSampledUVSourceChart (p v)).1 : Set HexVertex))
    (hsmall : ∀ v, (rgPlanarPatternSize (hmsosSampledUVSourceChart (p v)).1 : ℝ) <
      (18 * F.shapeConstant)⁻¹ * (T.scale : ℝ))
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy0 : y 0 = 1) (hy1 : ‖y 1‖ = 1) (hy2 : ‖y 2‖ = 1)
    (A : (HexVertex × HexVertex) → ℂ) (J : Finset FirstSourceEdge) (B : FirstSourceEdge → ℂ) :
    HmsosSampledUVPrefactors (hmsosSampledUVSlotProduct L M (hmsosSampledUVSourceChart ∘ p) y) :=
  (hmsosSampledUVSourcePrefactors F T hT Q L M p hi hsmall w y hy0 hy1 hy2 A J B).sub
    (hmsosSampledUVSourcePrefactors F T hT Q L M p hi hsmall w y hy0 hy1 hy2 0 J 0)

end TiltedIsing.Impl.Transfer

end
