-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneHistoryReadout
public import TiltedIsing.Impl.Reference.PlaneBranchSum
public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
public import TiltedIsing.Impl.Reference.PlaneWickReadout
public import TiltedIsing.Impl.Reference.PositionShellSubsets
public import TiltedIsing.Impl.Reference.PlanePlacedComplexScale
public import TiltedIsing.Impl.Reference.PlaneCoefficientProductDilation
public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter
import Mathlib.Tactic

/-! # Marginalising the source coordinates of a placed history

The pinned pushforward of a signed history density along a measurable map of the incoming
coordinate commutes with a measurable retained map when the density and the retained positions
factor through the map (`pinnedHistoryPushforward_map_proj`). For a placed Wick history whose
retained anchor is a field slot, the density and the retained field positions only read the field
coordinates of the incoming blocks; hence the fermion restriction of the history row with source
slots is the history row of the fermion restrictions of the incoming blocks
(`nativePositionPlacedHistoryRow_map_fermionRestrict`). -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

section proj

variable {X X' Y Z Z' : Type*} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace Y]
  [MeasurableSpace Z] [MeasurableSpace Z']

private theorem pinned_apply_indicator
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (m : Measure Y) [SigmaFinite m] (D : X × Y → ℂ) (hD : Measurable D)
    (hInt : Integrable D (μ.variation.prod m))
    (keep : X × Y → Z) (hKeep : Measurable keep) {s : Set Z} (hs : MeasurableSet s) :
    pinnedHistoryPushforward μ m D keep s =
      ∫ᵛ x, (∫ y, s.indicator (fun _ => (1 : ℂ)) (keep (x, y)) * D (x, y) ∂m)
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hT (z : Z) : ‖s.indicator (fun _ => (1 : ℂ)) z‖ ≤ 1 := by
    by_cases hz : z ∈ s <;> simp [hz]
  obtain ⟨hν, _, h⟩ := pinnedHistoryPushforward_spec μ m D hD hInt keep hKeep
  let : IsFiniteMeasure (pinnedHistoryPushforward μ m D keep).variation := hν
  have h := h _ (measurable_const.indicator hs) 1 hT
  rw [VectorMeasure.integral_indicator_const _ hs, ContinuousLinearMap.mul_apply', one_mul] at h
  exact h

/-- The integrability of a density that factors through a measurable map of the incoming
coordinate passes to the pushed incoming variation. -/
theorem integrable_map_proj
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (π : X → X') (hπ : Measurable π)
    (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (D' : X' × Y → ℂ) (hD' : Measurable D')
    (hInt : Integrable D (μ.variation.prod m))
    (hDens : ∀ x y, D (x, y) = D' (π x, y)) :
    Integrable D' ((μ.map π).variation.prod m) := by
  have h1 : (μ.variation.map π).prod (m.map id) = (μ.variation.prod m).map (Prod.map π id) :=
    Measure.map_prod_map _ _ hπ measurable_id
  rw [Measure.map_id] at h1
  have h2 : Integrable D' ((μ.variation.map π).prod m) := by
    rw [h1, integrable_map_measure hD'.aestronglyMeasurable
      ((hπ.prodMap measurable_id).aemeasurable)]
    have : D' ∘ Prod.map π id = D := by
      funext p
      exact (hDens p.1 p.2).symm
    rw [this]
    exact hInt
  exact h2.mono_measure (Measure.prod_mono VectorMeasure.variation_map_le le_rfl)

/-- **Marginalisation of the incoming coordinate in a pinned history pushforward.**  If the
density and the retained positions factor through a measurable map `π` of the incoming coordinate,
the pushforward by a measurable map `f` of the retained space is the pinned pushforward of the
pushed incoming measure.  The integrability is that of the density against the incoming variation
before the marginalisation. -/
theorem pinnedHistoryPushforward_map_proj
    (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation] (π : X → X') (hπ : Measurable π)
    (m : Measure Y) [SigmaFinite m]
    (D : X × Y → ℂ) (D' : X' × Y → ℂ) (keep : X × Y → Z) (keep' : X' × Y → Z')
    (f : Z → Z') (hf : Measurable f)
    (hD : Measurable D) (hD' : Measurable D') (hKeep : Measurable keep)
    (hKeep' : Measurable keep') (hInt : Integrable D (μ.variation.prod m))
    (hDens : ∀ x y, D (x, y) = D' (π x, y))
    (hRet : ∀ x y, f (keep (x, y)) = keep' (π x, y)) :
    (pinnedHistoryPushforward μ m D keep).map f =
      pinnedHistoryPushforward (μ.map π) m D' keep' := by
  have hfin : IsFiniteMeasure (μ.map π).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hInt' := integrable_map_proj μ π hπ m D D' hD' hInt hDens
  ext s hs
  rw [VectorMeasure.map_apply _ hf hs,
    pinned_apply_indicator μ m D hD hInt keep hKeep (hf hs),
    pinned_apply_indicator (μ.map π) m D' hD' hInt' keep' hKeep' hs]
  set test := s.indicator (fun _ : Z' => (1 : ℂ)) with htest
  have hTestM : Measurable (fun p => test (keep' p) * D' p) :=
    ((measurable_const.indicator hs).comp hKeep').mul hD'
  have hNorm (p : X' × Y) : ‖test (keep' p)‖ ≤ 1 := by
    by_cases h : keep' p ∈ s <;> simp [test, h]
  have hTestInt : Integrable (fun p : X × Y => test (keep' (π p.1, p.2)) * D' (π p.1, p.2))
      (μ.variation.prod m) := by
    have : (fun p : X × Y => test (keep' (π p.1, p.2)) * D' (π p.1, p.2)) =
        fun p => (s.indicator (fun _ : Z' => (1 : ℂ))) (keep' (π p.1, p.2)) * D p := by
      funext p; rw [hDens]
    rw [this]
    exact hInt.bdd_mul (((measurable_const.indicator hs).comp
      (hKeep'.comp (hπ.comp measurable_fst |>.prodMk measurable_snd))).aestronglyMeasurable)
      (ae_of_all _ (fun p => hNorm _))
  have hG : Measurable (fun x' : X' => ∫ y, test (keep' (x', y)) * D' (x', y) ∂m) :=
    hTestM.stronglyMeasurable.integral_prod_right'.measurable
  rw [VectorMeasure.integral_map hπ hG.aestronglyMeasurable (by exact hTestInt.integral_prod_left)]
  refine VectorMeasure.integral_congr_ae ?_
  filter_upwards with x
  refine integral_congr_ae ?_
  filter_upwards with y
  have : s.indicator (fun _ : Z' => (1 : ℂ)) (f (keep (x, y))) =
      (f ⁻¹' s).indicator (fun _ : Z => (1 : ℂ)) (keep (x, y)) := by
    by_cases h : f (keep (x, y)) ∈ s <;> simp [h]
  rw [← this, hRet, hDens]

end proj

section row

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
  {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- **The fermion restriction of a placed history row.**  For the plane geometry and a retained
anchor that is a field slot, the placed density and the retained field positions only read the field
coordinates of the incoming blocks.  Hence the history row of the blocks with their source slots,
restricted to the field coordinates, is the history row of the fermion restrictions of the blocks;
each block may carry a scalar, which comes out as the product of the scalars.  The hypothesis is the
integrability of the placed density against the incoming variation with the source slots. -/
theorem nativePositionPlacedHistoryRow_plane_marginal
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (a : Fin t)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (c : Fin (r + 1) → ℂ) (factor : ℂ)
    (hint : Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
        (nativePositionHistoryPlacement A pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct U).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))))) :
    nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H root χ ψ dirs
        (src := fun _ => 0) (m := 0) Fin.elim0 (Sum.inl a)
        (fun i => c i • (U i).map (fermionRestrict (f i) (src i))) factor =
      (∏ i, c i) • (nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) A pick H
        root χ ψ dirs keepSource (Sum.inl a) U factor).map (fermionRestrict t m) := by
  classical
  have hfin : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
    referenceUV_coefficientProduct_finite U
  obtain ⟨hDens, hRet⟩ := planeHistory_measurable D g j hz A pick χ ψ dirs H root keepSource
  obtain ⟨hDens0, hRet0⟩ := planeHistory_measurable D g j hz A pick χ ψ dirs H root
    (src := fun _ : Fin (r + 1) => 0) (Fin.elim0 : Fin 0 → Σ i, Fin ((fun _ : Fin (r + 1) => 0) i))
  let π : PlacedBlocks f src → PlacedBlocks f (fun _ => 0) :=
    fun y i => fermionRestrict (f i) (src i) (y i)
  have hπ : Measurable π :=
    Measurable.of_eval fun i => (measurable_fermionRestrict (f i) (src i)).comp
      (measurable_pi_apply i)
  have hPl (y : PlacedBlocks f src) (x : Fin H.1.val.toList.length → ℝ × ℝ) (i : Fin (r + 1))
      (k : Fin (f i)) :
      nativePositionHistoryPlacement A pick H root (π y) x i (Sum.inl k) =
        nativePositionHistoryPlacement A pick H root y x i (Sum.inl k) := rfl
  let D₁ := fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
    1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
      (nativePositionHistoryPlacement A pick H root p.1 p.2))
  let D₀ := fun p : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
    1 * (factor * planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
      (nativePositionHistoryPlacement A pick H root p.1 p.2))
  have hD1 : Measurable D₁ := measurable_const.mul (measurable_const.mul hDens)
  have hD0 : Measurable D₀ := measurable_const.mul (measurable_const.mul hDens0)
  have hDensEq : ∀ y x, D₁ (y, x) = D₀ (π y, x) := by
    intro y x
    have hb : placedBlack pick (nativePositionHistoryPlacement A pick H root (π y) x) =
        placedBlack pick (nativePositionHistoryPlacement A pick H root y x) :=
      funext fun i => hPl _ _ _ _
    have hw : placedWhite pick (nativePositionHistoryPlacement A pick H root (π y) x) =
        placedWhite pick (nativePositionHistoryPlacement A pick H root y x) :=
      funext fun i => hPl _ _ _ _
    simp only [D₁, D₀, planeHistoryDensityAt, hb, hw]
  have hKeepEq : ∀ y x, fermionRestrict t m (referenceUV_reanchor (Sum.inl a)
      (placedRetained pick keepSource (nativePositionHistoryPlacement A pick H root y x))) =
      referenceUV_reanchor (Sum.inl a) (placedRetained pick (Fin.elim0 :
        Fin 0 → Σ i, Fin ((fun _ : Fin (r + 1) => 0) i))
        (nativePositionHistoryPlacement A pick H root (π y) x)) := by
    intro y x
    funext l
    rcases l with k | k
    · simp only [fermionRestrict, referenceUV_reanchor, placedRetained, Sum.elim_inl]
      rw [hPl, hPl]
    · exact k.elim0
  have hKeep1 : Measurable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      referenceUV_reanchor (Sum.inl a) (placedRetained pick keepSource
        (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
    (referenceUV_reanchor_measurable _).comp hRet
  have hKeep0 : Measurable (fun p : PlacedBlocks f (fun _ => 0) ×
      (Fin H.1.val.toList.length → ℝ × ℝ) =>
      referenceUV_reanchor (Sum.inl a) (placedRetained pick (Fin.elim0 :
        Fin 0 → Σ i, Fin ((fun _ : Fin (r + 1) => 0) i))
        (nativePositionHistoryPlacement A pick H root p.1 p.2))) :=
    (referenceUV_reanchor_measurable _).comp hRet0
  rw [nativePositionPlacedHistoryRow_plane, nativePositionPlacedHistoryRow_plane,
    referenceUV_coefficientProduct_scaled_maps U (fun i => fermionRestrict (f i) (src i))
      (fun i => measurable_fermionRestrict _ _) c]
  have hInt0 := integrable_map_proj (referenceUV_coefficientProduct U) (fun y i =>
      fermionRestrict (f i) (src i) (y i)) hπ
    (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ))) D₁ D₀ hD0 hint
    hDensEq
  have hfin0 : IsFiniteMeasure ((referenceUV_coefficientProduct U).map
      (fun y i => fermionRestrict (f i) (src i) (y i))).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  rw [pinnedHistoryPushforward_complex_smul _ _ D₀ hD0 hInt0 _ hKeep0]
  congr 1
  exact (pinnedHistoryPushforward_map_proj (referenceUV_coefficientProduct U)
    (fun y i => fermionRestrict (f i) (src i) (y i)) hπ _ D₁ D₀ _ _ (fermionRestrict t m)
    (measurable_fermionRestrict _ _) hD1 hD0 hKeep1 hKeep0 hint hDensEq hKeepEq).symm

end row

section coefficient

variable (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
  {r m : ℕ} {f src : Fin (r + 1) → ℕ} {col : ∀ v, Fin (f v) → Bool × Bool}

private theorem planeOutputTerm_real_smul' (D : AdaptedInfraredCutoffData) {n : ℕ}
    (col : Fin n → Bool × Bool) (dirs : Fin n → List (Fin 2))
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (t : ℝ)
    (U : VectorMeasure ((Fin n ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    planeOutputTerm D col (t • U) dirs α u = (t : ℂ) * planeOutputTerm D col U dirs α u := by
  unfold planeOutputTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  unfold planeColourLeaf
  split_ifs
  · unfold planeLatticeLeaf planeLeafSymbolTerm planeLeafReadout
    rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
    ring
  · simp

/-- **Marginalisation of the source coordinates in a retained-subset coefficient.**  The plane
coefficient of a retained subset with source slots, restricted to its field coordinates, equals the
reciprocal factorial of the number of non-root vertices times the history row sum of the blocks
restricted to their field coordinates and multiplied by the scalars `c`, provided the product of the
scalars is the product of the order factor and of the degree-dependent input scales.  The hypothesis
is the finite mass of the placed history densities of the blocks with source slots. -/
theorem NativePositionRetainedSubset.coefficient_map_fermionRestrict
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (K : NativePositionRetainedSubset f col) (root : Fin (r + 1))
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (inputScale c : Fin (r + 1) → ℂ) (orderFactor : ℂ)
    (hc : ∏ v, c v = orderFactor * ∏ v, inputScale v ^ (f v / 2))
    (hmass : PlaneHistoryMass D g j K root dirs U 1) :
    (K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale
        orderFactor).map (fermionRestrict K.degree m) =
      ((Nat.factorial r : ℂ)⁻¹) • planeHistoryRowSum D g j K.occurrences K.pick root
        (fun i => (col (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
        (fun i => (col (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
        (src := fun _ => 0) (m := 0) Fin.elim0 (Sum.inl ⟨0, K.degree_pos⟩)
        (fun v => c v • (U v).map (fermionRestrict (f v) (src v))) 1 := by
  classical
  unfold NativePositionRetainedSubset.coefficient planeHistoryRowSum
  have hmap := map_sum (VectorMeasure.mapₗ (R := ℂ) (M := ℂ) (fermionRestrict K.degree m))
    (fun H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex =>
      nativePositionPlacedHistoryRow (nativePositionShellGeometryP D g j) K.occurrences K.pick H root
        (fun l : Fin K.pairs => (col (K.pick (.inl l)).1 (K.pick (.inl l)).2).1)
        (fun l : Fin K.pairs => (col (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1) dirs
        keepSource (Sum.inl ⟨0, K.degree_pos⟩) U
        (orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2))) Finset.univ
  simp only [VectorMeasure.mapₗ_apply] at hmap
  refine hmap.trans ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  have hfac := nativePositionPlacedHistoryRow_factor (nativePositionShellGeometryP D g j)
    K.occurrences K.pick H root
    (fun l : Fin K.pairs => (col (K.pick (.inl l)).1 (K.pick (.inl l)).2).1)
    (fun l : Fin K.pairs => (col (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1) dirs
    keepSource (Sum.inl ⟨0, K.degree_pos⟩) U
    (orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2))
  have hint : Integrable (fun p : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
      1 * (1 * planeHistoryDensityAt D g j K.occurrences K.pick
        (fun i => (col (K.pick (.inl i)).1 (K.pick (.inl i)).2).1)
        (fun i => (col (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1) dirs
        H.1.val H.2.val (nativePositionHistoryPlacement K.occurrences K.pick H root p.1 p.2)))
      ((referenceUV_coefficientProduct U).variation.prod
        (Measure.pi fun _ : Fin H.1.val.toList.length => (volume : Measure (ℝ × ℝ)))) := hmass H
  have hmarg := nativePositionPlacedHistoryRow_plane_marginal D g j hz K.occurrences K.pick H root
    (fun l : Fin K.pairs => (col (K.pick (.inl l)).1 (K.pick (.inl l)).2).1)
    (fun l : Fin K.pairs => (col (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1) dirs
    keepSource ⟨0, K.degree_pos⟩ U c 1 hint
  rw [hmarg, hfac, VectorMeasure.map_smul, ← mul_smul]
  congr 1
  rw [hc]
  ring

/-- **The marked analogue of `planeTerm_factorial_eq_ordinaryCoefficient_symbol`.**  The reciprocal
factorial of the number of non-root vertices times the plane term of the blocks restricted to their
field coordinates (with scalars `c`) is the seed factor of the retained degree times the output term
of the field restriction of the retained-subset coefficient of the blocks with their source slots. -/
theorem planeTerm_factorial_eq_markedCoefficient_symbol
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2)
    (K : NativePositionRetainedSubset f col) (root : Fin (r + 1))
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin (src v)) → ℝ × ℝ) ℂ)
    [∀ v, IsFiniteMeasure (U v).variation]
    (inputScale c : Fin (r + 1) → ℂ) (orderFactor : ℂ)
    (hc : ∏ v, c v = orderFactor * ∏ v, inputScale v ^ (f v / 2))
    (hmass : PlaneHistoryMass D g j K root dirs U 1)
    {n : ℕ} (α : Fin (n + 2) → Fin 4) (u : Fin (n + 2) → ℝ × ℝ) :
    ((Nat.factorial r : ℂ)⁻¹) * planeTerm D g j (fun k => (packet7C3SeedPhysicalFactor D k : ℂ))
        col (fun v => c v • (U v).map (fermionRestrict (f v) (src v))) dirs α u root 1 K =
      if h : K.degree = n + 2 then
        (packet7C3SeedPhysicalFactor D (n + 2) : ℂ) * planeOutputTerm D K.colors
          ((K.coefficient (nativePositionShellGeometryP D g j) root dirs keepSource U inputScale
            orderFactor).map (fermionRestrict K.degree m))
          (K.directions dirs) (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
      else 0 := by
  by_cases h : K.degree = n + 2
  · rw [dite_eq_left h, planeTerm_seed D g j _ dirs α u root 1 one_ne_zero K h, div_one,
      NativePositionRetainedSubset.coefficient_map_fermionRestrict D g j hz K root dirs keepSource
        U inputScale c orderFactor hc hmass]
    have hs : (packet7C3SeedPhysicalFactor D K.degree : ℂ) =
        (packet7C3SeedPhysicalFactor D (n + 2) : ℂ) := by rw [h]
    have hreal : (((Nat.factorial r : ℝ)⁻¹ : ℝ) : ℂ) = (Nat.factorial r : ℂ)⁻¹ := by
      push_cast; rfl
    rw [hs, ← hreal]
    change _ * (_ * _) = _ * planeOutputTerm D K.colors (((Nat.factorial r : ℝ)⁻¹) • _)
      (K.directions dirs) (fun k => α (Fin.cast h k)) (fun k => u (Fin.cast h k))
    rw [planeOutputTerm_real_smul', mul_left_comm]
    congr 4
  · simp [planeTerm, h]

end coefficient

end TiltedIsing.Impl.Reference.Packet7R1
