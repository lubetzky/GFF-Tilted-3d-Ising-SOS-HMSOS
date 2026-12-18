-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryCertifiedReadout
public import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmComparison
import Mathlib.Topology.Piecewise
import Mathlib.MeasureTheory.Measure.Continuity

/-! # Convergence of the actual marked SOS Palm law -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

private abbrev MarkIndex := (HexVertex × HexVertex) ⊕ (Square ⊕ Cube)

private abbrev MarkValue : MarkIndex → Type
  | .inl _ => Bool
  | .inr (.inl _) => ℤ
  | .inr (.inr _) => Bool × Bool

private instance markTopology (i : MarkIndex) : TopologicalSpace (MarkValue i) := by
  rcases i with i | (i | i) <;> infer_instance
private instance markMeasurableSpace (i : MarkIndex) : MeasurableSpace (MarkValue i) := by
  rcases i with i | (i | i) <;> infer_instance
private instance markDiscrete (i : MarkIndex) : DiscreteTopology (MarkValue i) := by
  rcases i with i | (i | i) <;> infer_instance
private instance markDiscreteMeasurable (i : MarkIndex) : DiscreteMeasurableSpace (MarkValue i) := by
  rcases i with i | (i | i) <;> infer_instance
private instance markCountable (i : MarkIndex) : Countable (MarkValue i) := by
  rcases i with i | (i | i) <;> infer_instance

private def markRecord (x : SosMarkedColumnData) : ∀ i, MarkValue i
  | .inl i => x.1 i
  | .inr (.inl z) => x.2.1 z
  | .inr (.inr c) => x.2.2 c

private def fromMarkRecord (x : ∀ i, MarkValue i) : SosMarkedColumnData :=
  (fun e => x (.inl e), (fun z => x (.inr (.inl z)), fun c => x (.inr (.inr c))))

private theorem markRecord_continuous : Continuous markRecord := by
  apply continuous_pi
  rintro (e | (z | c))
  · exact (continuous_apply e).comp continuous_fst
  · exact (continuous_apply z).comp continuous_snd.fst
  · exact (continuous_apply c).comp continuous_snd.snd

private theorem fromMarkRecord_continuous : Continuous fromMarkRecord :=
  (continuous_pi fun _ => continuous_apply _).prodMk
    ((continuous_pi fun _ => continuous_apply _).prodMk (continuous_pi fun _ => continuous_apply _))

private def atMostCell (c : Cube) (m : ℕ) : Set SosHistoryJointRecord :=
  ⋃ j ∈ Finset.range m, sosPalmCubeCell c j

private theorem atMostCell_isClopen (c : Cube) (m : ℕ) : IsClopen (atMostCell c m) :=
  isClopen_biUnion_finset fun j _ => sosPalmCubeCell_isClopen c j

private def cutCubeDecode (c : Cube) : ℕ → SosHistoryJointRecord → ℤ × (Bool × Bool)
  | 0 => fun _ => (0,false,false)
  | m+1 => (sosPalmCubeCell c m).piecewise (fun _ => sosPalmCubeInputValue c m) (cutCubeDecode c m)

private theorem cutCubeDecode_continuous (c : Cube) (m : ℕ) : Continuous (cutCubeDecode c m) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    change Continuous ((sosPalmCubeCell c m).piecewise _ _)
    apply continuous_const.piecewise _ ih
    rw [isClopen_iff_frontier_eq_empty.mp (sosPalmCubeCell_isClopen c m)]
    exact fun _ h => h.elim

private theorem cutCubeDecode_of_cell (c : Cube) (m j : ℕ) (hj : j < m)
    {x : SosHistoryJointRecord} (hx : x ∈ sosPalmCubeCell c j) :
    cutCubeDecode c m x = sosPalmCubeInputValue c j := by
  induction m with
  | zero => omega
  | succ m ih =>
    change (sosPalmCubeCell c m).piecewise _ _ x = _
    by_cases hm : j = m
    · subst j
      exact Set.piecewise_eq_of_mem _ _ _ hx
    · have hn : x ∉ sosPalmCubeCell c m := fun hx' =>
        (Set.disjoint_left.mp (disjoint_disjointed (sosPalmCubeInputCylinder c) hm)) hx hx'
      rw [Set.piecewise_eq_of_notMem _ _ _ hn]
      exact ih (by omega)

private def neededCube : MarkIndex → Cube
  | .inl _ => (0,0,0)
  | .inr (.inl z) => (z.1,z.2,0)
  | .inr (.inr c) => c

private def cutMarkRecord (m : ℕ) (x : SosHistoryJointRecord) : ∀ i, MarkValue i
  | .inl e => x (Sum.inl e)
  | .inr (.inl z) => (cutCubeDecode (z.1,z.2,0) m x).1
  | .inr (.inr c) => (cutCubeDecode c m x).2

private theorem cutMarkRecord_continuous (m : ℕ) : Continuous (cutMarkRecord m) := by
  apply continuous_pi
  rintro (e | (z | c))
  · exact continuous_apply (Sum.inl e)
  · exact (cutCubeDecode_continuous (z.1,z.2,0) m).fst
  · exact (cutCubeDecode_continuous c m).snd

private theorem cubeCell_eventually_agrees
    {β θ₁ θ₂ : ℝ} (o : DiagonalPoint) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (hscale : ∀ᶠ j in atTop, Nonempty (SosEnlargedCoefficientScales (n j) (a j) (b j) β))
    (c : Cube) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ S : PhysicalSosRoot (n j) (a j) (b j),
      let obs (q : PhysicalSosDiagonalOrbit (n j) (a j) (b j)) :=
        sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n j) (a j) (b j)).symm q)
      let x := sosHistoryJointRecordEquiv (sosPhysicalRootDiagonalObservation obs S)
      let y := sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S
      x ∈ sosPalmCubeCell c k →
        (y.2.1 (squareOfCube c),y.2.2 c) = sosPalmCubeInputValue c k := by
  cases hin : sosPalmCubeInput c k with
  | none =>
    apply Eventually.of_forall
    intro j S obs x y hx
    have he := disjointed_subset (sosPalmCubeInputCylinder c) k hx
    simpa [sosPalmCubeInputCylinder,hin] using he
  | some p =>
    let C := Classical.choice p.property
    filter_upwards [C.volume_atom_eventually (o := o) hθ₁ hθ₂ n a b hw hscale] with j hj
    intro S obs x y hx
    have he := disjointed_subset (sosPalmCubeInputCylinder c) k hx
    have h : x ∈ sosPalmCubeCylinder p.val := by
      simpa only [sosPalmCubeInputCylinder,hin] using he
    simpa only [sosPalmCubeInputValue,hin] using hj S h

/-- The conditioned joint history law projects to the actual limiting
marked physical coupling. Finite clopen certificates cover arbitrarily
high limiting probability, and agree on their actual finite Gibbs atoms. -/
theorem sosHistoryPalmMarkedLaw_tendsto_of_source
    {β θ₁ θ₂ : ℝ} {hβ : 0 < β} (hR : 2 ≤ historyRadius β)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    {L : StationaryErgodicLozengeLaw} (hL : SosDiagonalReferenceLimit β θ₁ θ₂ L)
    {o : DiagonalPoint} {Q : ProbabilityMeasure SosHistoryJointRecord}
    (hQ : SosHistoryJointPalmLimitAt β θ₁ θ₂ hβ L o Q)
    (n a b : ℕ → ℕ+) (hw : HmsosWindingsConverge n a b θ₁ θ₂)
    (hscale : ∀ᶠ j in atTop, Nonempty (SosEnlargedCoefficientScales (n j) (a j) (b j) β)) :
    Tendsto (fun j => conditionProbabilityMeasure
      (sosPhysicalDiagonalLaw (n := n j) (Θ₁ := a j) (Θ₂ := b j) β hβ sosMarkedColumnObservation)
      (physicalPalmCylinder SosMarkedColumnReadout)) atTop
      (𝓝 ((conditionProbabilityMeasure Q sosHistoryRecordPalmEvent).map sosHistoryPalmMarkedProject)) := by
  let P (j : ℕ) := conditionProbabilityMeasure
    (sosPhysicalDiagonalLaw (n := n j) (Θ₁ := a j) (Θ₂ := b j) β hβ sosMarkedColumnObservation)
    (physicalPalmCylinder SosMarkedColumnReadout)
  let U := conditionProbabilityMeasure Q sosHistoryRecordPalmEvent
  let M := U.map sosHistoryPalmMarkedProject
  have hs : ∀ᵐ x ∂(U : Measure SosHistoryJointRecord), ∀ c : Cube, ∃ j, x ∈ sosPalmCubeCell c j := by
    filter_upwards [sosHistoryPalmMarkedProject_completeLists_ae hR hL hQ n a b hw]
      with x ⟨_, _, _, _, _, _, _, h⟩
    exact h
  have h : Tendsto (fun j => (P j).map markRecord) atTop (𝓝 (M.map markRecord)) := by
    apply sosHistoryCode_tendsto_of_cylinders
    intro I y
    let f : SosHistoryJointRecord → (∀ i : I, MarkValue i.val) :=
      I.restrict ∘ markRecord ∘ sosHistoryPalmMarkedProject
    let g : SosMarkedColumnData → (∀ i : I, MarkValue i.val) := I.restrict ∘ markRecord
    have hg : Measurable g := (Finset.measurable_restrict _).comp markRecord_continuous.measurable
    have hf : Measurable f := hg.comp sosHistoryPalmMarkedProject_measurable
    have he := sosHistoryPalm_readout_limit_of_clopenApproximations hβ o n a b Q
      (hQ.palmConverges n a b hw) f g hf hg ?_ {y}
    · simpa only [ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply markRecord_continuous.measurable
          ((Finset.measurable_restrict I) (measurableSet_singleton y)),
        map_measureReal_apply hg (measurableSet_singleton y),
        map_measureReal_apply hf (measurableSet_singleton y),
        map_measureReal_apply sosHistoryPalmMarkedProject_measurable
          (hg (measurableSet_singleton y)),
        map_measureReal_apply sosHistoryPalmMarkedProject_measurable
          (markRecord_continuous.measurable ((Finset.measurable_restrict I) (measurableSet_singleton y))),
        Set.preimage_comp, f, g, P, M, U] using he
    · intro δ hδ
      let F := I.image neededCube
      let goods (m : ℕ) := ⋂ c ∈ F, atMostCell c m
      have hmono : Monotone goods := by
        intro p q hp x hx
        simp only [goods, atMostCell, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range] at hx ⊢
        exact fun c hc => (hx c hc).imp fun k hk => ⟨hk.1.trans_le hp,hk.2⟩
      have hgood (m : ℕ) : IsClopen (goods m) :=
        isClopen_biInter_finset fun c _ => atMostCell_isClopen c m
      have ha : (U : Measure SosHistoryJointRecord) (⋃ m, goods m)ᶜ = 0 := by
        apply measure_eq_zero_iff_ae_notMem.mpr
        filter_upwards [hs] with x hx
        have he : ∀ᶠ m : ℕ in atTop, ∀ c ∈ F, x ∈ atMostCell c m := by
          apply F.eventually_all.mpr
          intro c hc
          obtain ⟨k,hk⟩ := hx c
          exact (eventually_gt_atTop k).mono fun j hj =>
            Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr hj,hk⟩
        obtain ⟨m,hm⟩ := he.exists
        exact fun hn => hn (Set.mem_iUnion.mpr ⟨m,Set.mem_iInter₂.mpr hm⟩)
      have hzero : Tendsto (fun m => (U : Measure SosHistoryJointRecord) (goods m)ᶜ) atTop (𝓝 0) := by
        have ht := tendsto_measure_iInter_atTop (μ := (U : Measure SosHistoryJointRecord))
          (fun m => (hgood m).compl.2.measurableSet.nullMeasurableSet)
          (fun p q hp => Set.compl_subset_compl.mpr (hmono hp)) ⟨0,measure_ne_top _ _⟩
        rwa [← Set.compl_iUnion, ha] at ht
      have hr0' : Tendsto (fun m => (U : Measure SosHistoryJointRecord).real (goods m)ᶜ) atTop (𝓝 0) := by
        rw [← ENNReal.toReal_zero]
        exact (ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top).mpr hzero
      obtain ⟨m,hm⟩ := (hr0'.eventually (Iio_mem_nhds hδ)).exists
      let f' := I.restrict ∘ cutMarkRecord m
      refine ⟨goods m,f',hgood m,?_,hm,?_,?_⟩
      · exact (continuous_pi fun i : I => continuous_apply i.val).comp (cutMarkRecord_continuous m)
      · intro x hx
        have hh (c : Cube) (hc : c ∈ F) : cutCubeDecode c m x = sosPalmCubeDecode c x := by
          obtain ⟨k,hk,hxk⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter₂.mp hx c hc)
          rw [cutCubeDecode_of_cell c m k (Finset.mem_range.mp hk) hxk, sosPalmCubeDecode_on_cell c k hxk]
        funext i
        obtain ⟨i,hi⟩ := i
        have hiF : neededCube i ∈ F := Finset.mem_image_of_mem _ hi
        rcases i with e | (z | c)
        · rfl
        · exact congrArg Prod.fst (hh _ hiF)
        · exact congrArg Prod.snd (hh _ hiF)
      · have he : ∀ᶠ j in atTop, ∀ c ∈ F, ∀ k ∈ Finset.range m,
            ∀ S : PhysicalSosRoot (n j) (a j) (b j),
              let obs (q : PhysicalSosDiagonalOrbit (n j) (a j) (b j)) :=
                sosPhysicalHistoryVolumeObservation β o ((sosPhysicalDiagonalHistoryEquiv (n j) (a j) (b j)).symm q)
              let x := sosHistoryJointRecordEquiv (sosPhysicalRootDiagonalObservation obs S)
              let z := sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S
              x ∈ sosPalmCubeCell c k → (z.2.1 (squareOfCube c),z.2.2 c) = sosPalmCubeInputValue c k :=
          F.eventually_all.mpr fun c _ => (Finset.range m).eventually_all.mpr fun k _ =>
            cubeCell_eventually_agrees o hθ₁ hθ₂ n a b hw hscale c k
        filter_upwards [he] with j hj
        intro S obs x hx
        let z := sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S
        have hh (c : Cube) (hc : c ∈ F) : cutCubeDecode c m x = (z.2.1 (squareOfCube c),z.2.2 c) := by
          obtain ⟨k,hk,hxk⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter₂.mp hx c hc)
          exact (cutCubeDecode_of_cell c m k (Finset.mem_range.mp hk) hxk).trans (hj c hc k hk S hxk).symm
        funext i
        obtain ⟨i,hi⟩ := i
        have hiF : neededCube i ∈ F := Finset.mem_image_of_mem _ hi
        rcases i with e | (v | c)
        · rfl
        · exact congrArg Prod.fst (hh _ hiF)
        · exact congrArg Prod.snd (hh _ hiF)
  have hback (p : ProbabilityMeasure SosMarkedColumnData) :
      (p.map markRecord).map fromMarkRecord = p := by
    apply Subtype.ext
    change ((p.map markRecord : Measure (∀ i, MarkValue i)).map fromMarkRecord) =
      (p : Measure SosMarkedColumnData)
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map fromMarkRecord_continuous.measurable markRecord_continuous.measurable,
      show fromMarkRecord ∘ markRecord = id by funext x; rfl, Measure.map_id]
  simpa only [hback] using ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h fromMarkRecord_continuous

end
end TiltedIsing.Impl.Transfer
end
