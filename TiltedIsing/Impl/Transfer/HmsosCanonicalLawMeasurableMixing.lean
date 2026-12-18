-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCylinderFactorization
public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import TiltedIsing.Impl.Transfer.PeriodicPositiveDensityLaw
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Tactic

/-! # Extension of canonical cylinder mixing to measurable events -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge MeasureTheory Filter Topology
open Dimers (translatePlaneMatching)
open scoped ENNReal

/-- Finite orientation cylinders on the plane matching subtype. -/
def hmsosCanonicalCylinderEvents : Set (Set PlaneHoneycombMatching) :=
  (fun C => (Subtype.val : PlaneHoneycombMatching → HexVertex → Fin 3) ⁻¹' C) ''
    measurableCylinders (fun _ : HexVertex => Fin 3)

private theorem cylinderEvents_isSetAlgebra : IsSetAlgebra hmsosCanonicalCylinderEvents := by
  have hs := @isSetAlgebra_measurableCylinders HexVertex (fun _ => Fin 3) (fun _ => inferInstance)
  refine ⟨⟨∅, hs.empty_mem, Set.preimage_empty⟩, ?_, ?_⟩
  · rintro _ ⟨E, hE, rfl⟩
    exact ⟨Eᶜ, hs.compl_mem hE, Set.preimage_compl⟩
  · rintro _ _ ⟨E, hE, rfl⟩ ⟨F, hF, rfl⟩
    exact ⟨E ∪ F, hs.union_mem hE hF, Set.preimage_union⟩

private theorem cylinderEvents_generate :
    MeasurableSpace.generateFrom hmsosCanonicalCylinderEvents =
      (inferInstance : MeasurableSpace PlaneHoneycombMatching) := by
  rw [hmsosCanonicalCylinderEvents, ← MeasurableSpace.comap_generateFrom,
    generateFrom_measurableCylinders]
  rfl

private theorem cylinderEvents_measurable {E : Set PlaneHoneycombMatching}
    (hE : E ∈ hmsosCanonicalCylinderEvents) : MeasurableSet E := by
  obtain ⟨A, hA, rfl⟩ := hE
  obtain ⟨S, U, hU, rfl⟩ := (mem_measurableCylinders A).mp hA
  exact ((Finset.measurable_restrict S).comp measurable_subtype_coe) hU

private theorem exists_cylinder_approx (μ : Measure PlaneHoneycombMatching)
    [IsProbabilityMeasure μ] {E : Set PlaneHoneycombMatching} (hE : MeasurableSet E)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ F ∈ hmsosCanonicalCylinderEvents, μ.real (symmDiff E F) < δ := by
  have hdense : μ.MeasureDense hmsosCanonicalCylinderEvents :=
    Measure.MeasureDense.of_generateFrom_isSetAlgebra_finite μ
      cylinderEvents_isSetAlgebra cylinderEvents_generate.symm
  obtain ⟨F, hF, h⟩ := hdense.approx E hE (by finiteness) δ hδ
  exact ⟨F, hF, by simpa only [measureReal_def, ENNReal.toReal_ofReal hδ.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).2 h⟩

private theorem real_diff_le_symmDiff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {E F : Set Ω} (hE : MeasurableSet E) (hF : MeasurableSet F) :
    |μ.real E - μ.real F| ≤ μ.real (symmDiff E F) := by
  have h₁ := measureReal_inter_add_sdiff (μ := μ) (s := E) hF
  have h₂ := measureReal_inter_add_sdiff (μ := μ) (s := F) hE
  rw [measureReal_symmDiff_eq (μ := μ) hE hF, ← h₁, ← h₂, Set.inter_comm F E, abs_le]
  have ha : 0 ≤ μ.real (E \ F) := measureReal_nonneg
  have hb : 0 ≤ μ.real (F \ E) := measureReal_nonneg
  constructor <;> linarith

/-- Translation-invariant mixing on the generating orientation cylinder
algebra extends to every measurable event (§5.5.1 [`sec:bulk-sources`]).
The cylinder approximation error is uniform in the translation. -/
theorem hmsosCanonical_eventMixing_of_cylinders
    (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (hstat : ∀ g : HexCoord, μ.map (translatePlaneMatching g) = μ)
    (hmix : ∀ E F : Set PlaneHoneycombMatching,
      E ∈ hmsosCanonicalCylinderEvents → F ∈ hmsosCanonicalCylinderEvents →
      Tendsto (fun g : HexCoord => μ.real (E ∩ translatePlaneMatching g ⁻¹' F))
        cofinite (𝓝 (μ.real E * μ.real F)))
    (E F : Set PlaneHoneycombMatching) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tendsto (fun g : HexCoord => μ.real (E ∩ translatePlaneMatching g ⁻¹' F))
      cofinite (𝓝 (μ.real E * μ.real F)) := by
  classical
  have preserving (g : HexCoord) : MeasurePreserving (translatePlaneMatching g) μ μ :=
    ⟨measurable_translatePlaneMatching g, hstat g⟩
  apply Metric.tendsto_nhds.2
  intro ε hε
  let δ := ε / 8
  have hδ : 0 < δ := by positivity
  obtain ⟨E', hEcyl, hEapprox⟩ := exists_cylinder_approx μ hE hδ
  obtain ⟨F', hFcyl, hFapprox⟩ := exists_cylinder_approx μ hF hδ
  have hE' := cylinderEvents_measurable hEcyl
  have hF' := cylinderEvents_measurable hFcyl
  have ht := (Metric.tendsto_nhds.1 (hmix E' F' hEcyl hFcyl)) δ hδ
  filter_upwards [ht] with g hg
  rw [Real.dist_eq] at hg
  let τ : PlaneHoneycombMatching → PlaneHoneycombMatching := translatePlaneMatching g
  have hFs : μ.real (symmDiff (τ ⁻¹' F) (τ ⁻¹' F')) < δ := by
    rw [← Set.preimage_symmDiff, ← map_measureReal_apply (preserving g).measurable (hF.symmDiff hF'),
      (preserving g).map_eq]
    exact hFapprox
  have hsub : symmDiff (E ∩ τ ⁻¹' F) (E' ∩ τ ⁻¹' F') ⊆
      symmDiff E E' ∪ symmDiff (τ ⁻¹' F) (τ ⁻¹' F') := by
    intro x hx
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union] at *
    tauto
  have hi : |μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')| ≤ 2 * δ :=
    (real_diff_le_symmDiff μ (hE.inter ((preserving g).measurable hF))
      (hE'.inter ((preserving g).measurable hF'))).trans
      ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith)))
  have hbound (U : Set PlaneHoneycombMatching) : |μ.real U| ≤ 1 := by
    rw [abs_of_nonneg measureReal_nonneg, ← probReal_univ (μ := μ)]
    exact measureReal_mono (Set.subset_univ _)
  have hj : |μ.real E' * μ.real F' - μ.real E * μ.real F| ≤ 2 * δ := calc
    _ = |μ.real E' * (μ.real F' - μ.real F) + (μ.real E' - μ.real E) * μ.real F| := by
      congr 1
      ring
    _ ≤ |μ.real E'| * |μ.real F' - μ.real F| + |μ.real E' - μ.real E| * |μ.real F| := by
      simpa only [abs_mul] using abs_add_le (μ.real E' * (μ.real F' - μ.real F))
        ((μ.real E' - μ.real E) * μ.real F)
    _ ≤ 1 * δ + δ * 1 := by
      apply add_le_add
      · exact mul_le_mul (hbound E') (by rw [abs_sub_comm]; exact
          (real_diff_le_symmDiff μ hF hF').trans hFapprox.le) (abs_nonneg _) zero_le_one
      · exact mul_le_mul (by rw [abs_sub_comm]; exact
          (real_diff_le_symmDiff μ hE hE').trans hEapprox.le) (hbound F) (abs_nonneg _) hδ.le
    _ = 2 * δ := by ring
  rw [Real.dist_eq]
  calc
    _ = |(μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')) +
        (μ.real (E' ∩ τ ⁻¹' F') - μ.real E' * μ.real F') +
        (μ.real E' * μ.real F' - μ.real E * μ.real F)| := by
      congr 1
      ring
    _ ≤ (|μ.real (E ∩ τ ⁻¹' F) - μ.real (E' ∩ τ ⁻¹' F')| +
        |μ.real (E' ∩ τ ⁻¹' F') - μ.real E' * μ.real F'|) +
        |μ.real E' * μ.real F' - μ.real E * μ.real F| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by dsimp [δ] at *; linarith

private theorem orientation_atom_edgeEvent (S : Finset HexVertex) (η : S → Fin 3) :
    ∃ (n : ℕ) (e : Fin n → CoefficientRgEdge),
      (fun M : PlaneHoneycombMatching => S.restrict M.val) ⁻¹' {η} =
        hmsosEdgeBlockEvent e Finset.univ := by
  classical
  let g := (Fintype.equivFin S).symm
  let e (i : Fin (Fintype.card S)) : CoefficientRgEdge :=
    let v := (g i).val
    let d := η (g i)
    (if v.2 then v.1 else (lozengeNeighbor v d).1, d)
  refine ⟨_, e, ?_⟩
  ext M
  have he (v : S) :
      M.val v.val = η v ↔
        M.val (blackVertex (if v.val.2 then v.val.1 else (lozengeNeighbor v.val (η v)).1)) =
          η v := by
    by_cases hb : v.val.2 = true
    · rw [ite_eq_left hb, show blackVertex v.val.1 = v.val from Prod.ext rfl hb.symm]
    · rw [ite_eq_right hb]
      have hc : (lozengeNeighbor v.val (η v)).2 = true := by
        simp [lozengeNeighbor, hb, blackVertex]
      rw [show blackVertex (lozengeNeighbor v.val (η v)).1 = lozengeNeighbor v.val (η v)
        from Prod.ext rfl hc.symm]
      exact (M.choice_neighbor_iff v.val (η v)).symm
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.restrict, funext_iff,
    hmsosEdgeBlockEvent, Set.mem_ofPred_eq, Finset.mem_univ, true_implies]
  exact ⟨fun h i => (he (g i)).mp (h (g i)),
    fun h v => (he v).mpr (by simpa only [e, g.apply_symm_apply] using h (g.symm v))⟩

private theorem edgeEvent_inter_translate {l r : ℕ} (e : Fin l → CoefficientRgEdge)
    (f : Fin r → CoefficientRgEdge) (z : HexCoord) :
    hmsosEdgeBlockEvent e Finset.univ ∩ translatePlaneMatching (-z) ⁻¹'
        hmsosEdgeBlockEvent f Finset.univ =
      hmsosEdgeBlockEvent (hmsosTranslatedPairTuple e f z) Finset.univ := by
  ext M
  simp only [Set.mem_inter_iff, Set.mem_preimage, hmsosEdgeBlockEvent, Set.mem_ofPred_eq,
    Finset.mem_univ, true_implies, Fin.forall_fin_add, hmsosTranslatedPairTuple,
    Fin.append_left, Fin.append_right]
  have h (i : Fin r) : (translatePlaneMatching (-z) M).val (blackVertex (f i).1) =
      M.val (blackVertex ((f i).1 + z)) := by
    change M.val (translateHex (-(-z)) (blackVertex (f i).1)) = _
    rw [neg_neg]
    rfl
  simp only [h]

private theorem orientationAtom_mixing
    (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (B : HmsosCanonicalAnalyticBulkResponse)
    (hmgf : ∀ E, hmsosPlaneSourceMgf μ E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A))
    (S T : Finset HexVertex) (η : S → Fin 3) (ζ : T → Fin 3) :
    let E := (fun M : PlaneHoneycombMatching => S.restrict M.val) ⁻¹' {η}
    let F := (fun M : PlaneHoneycombMatching => T.restrict M.val) ⁻¹' {ζ}
    Tendsto (fun z : HexCoord => μ.real (E ∩ translatePlaneMatching z ⁻¹' F))
      cofinite (𝓝 (μ.real E * μ.real F)) := by
  obtain ⟨n, e, hE⟩ := orientation_atom_edgeEvent S η
  obtain ⟨m, f, hF⟩ := orientation_atom_edgeEvent T ζ
  dsimp only
  rw [hE, hF]
  have h := (hmsosCanonicalEdgeEvents_mixing μ B hmgf e f).comp
    (neg_injective (G := HexCoord)).tendsto_cofinite
  simpa only [Function.comp_def, ← edgeEvent_inter_translate, neg_neg] using h

/-- A translation-invariant probability with the analytic bulk generating
function is mixing on every measurable matching event (§5.5.1 [`sec:bulk-sources`]). -/
theorem hmsosCanonical_eventMixing_of_bulkSource
    (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (hstat : ∀ g : HexCoord, μ.map (translatePlaneMatching g) = μ)
    (B : HmsosCanonicalAnalyticBulkResponse)
    (hmgf : ∀ E, hmsosPlaneSourceMgf μ E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A))
    (E F : Set PlaneHoneycombMatching) (hE : MeasurableSet E) (hF : MeasurableSet F) :
    Tendsto (fun g : HexCoord => μ.real (E ∩ translatePlaneMatching g ⁻¹' F))
      cofinite (𝓝 (μ.real E * μ.real F)) := by
  classical
  apply hmsosCanonical_eventMixing_of_cylinders μ hstat ?_ E F hE hF
  rintro E F ⟨A, hA, rfl⟩ ⟨C, hC, rfl⟩
  obtain ⟨S, X, _, rfl⟩ := (mem_measurableCylinders A).mp hA
  obtain ⟨T, Y, _, rfl⟩ := (mem_measurableCylinders C).mp hC
  let Xf := Finset.univ.filter (fun x : S → Fin 3 => x ∈ X)
  let Yf := Finset.univ.filter (fun y : T → Fin 3 => y ∈ Y)
  let a (M : PlaneHoneycombMatching) := S.restrict M.val
  let b (M : PlaneHoneycombMatching) := T.restrict M.val
  have ha : Measurable a := (Finset.measurable_restrict S).comp measurable_subtype_coe
  have hb : Measurable b := (Finset.measurable_restrict T).comp measurable_subtype_coe
  have hx : (Xf : Set (S → Fin 3)) = X := by ext x; simp [Xf]
  have hy : (Yf : Set (T → Fin 3)) = Y := by ext y; simp [Yf]
  change Tendsto (fun z : HexCoord => μ.real (a ⁻¹' X ∩ translatePlaneMatching z ⁻¹' (b ⁻¹' Y)))
    cofinite (𝓝 (μ.real (a ⁻¹' X) * μ.real (b ⁻¹' Y)))
  rw [← hx, ← hy, ← sum_measureReal_preimage_singleton Xf
    (fun x _ => ha (measurableSet_singleton x)), ← sum_measureReal_preimage_singleton Yf
    (fun y _ => hb (measurableSet_singleton y)), Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have he (z : HexCoord) : μ.real (a ⁻¹' (Xf : Set _) ∩
      translatePlaneMatching z ⁻¹' (b ⁻¹' (Yf : Set _))) =
      ∑ x ∈ Xf, ∑ y ∈ Yf, μ.real (a ⁻¹' {x} ∩ translatePlaneMatching z ⁻¹' (b ⁻¹' {y})) := by
    let g (M : PlaneHoneycombMatching) := (a M, b (translatePlaneMatching z M))
    have hg : Measurable g := ha.prodMk (hb.comp (measurable_translatePlaneMatching z))
    have h := sum_measureReal_preimage_singleton (μ := μ) (Xf ×ˢ Yf) (f := g)
      (fun p _ => hg (measurableSet_singleton p))
    rw [Finset.sum_product] at h
    have ht : g ⁻¹' (↑(Xf ×ˢ Yf) : Set _) =
        a ⁻¹' (Xf : Set _) ∩ translatePlaneMatching z ⁻¹' (b ⁻¹' (Yf : Set _)) := by
      ext M
      simp [g]
    rw [ht] at h
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    congr 1
    ext M
    simp [g]
  simp_rw [he]
  exact tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ =>
    orientationAtom_mixing μ B hmgf S T x y

/-- Mixing gives the zero-one law for every invariant measurable event. -/
theorem hmsosCanonical_ergodic_of_eventMixing
    (μ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure μ]
    (hmix : ∀ E F : Set PlaneHoneycombMatching, MeasurableSet E → MeasurableSet F →
      Tendsto (fun g : HexCoord => μ.real (E ∩ translatePlaneMatching g ⁻¹' F))
        cofinite (𝓝 (μ.real E * μ.real F)))
    (E : Set PlaneHoneycombMatching) (hE : MeasurableSet E)
    (hInv : ∀ g : HexCoord, translatePlaneMatching (-g) ⁻¹' E = E) :
    μ E = 0 ∨ μ Eᶜ = 0 := by
  have h := (hmix E E hE hE).congr (fun g => by
    rw [show translatePlaneMatching g ⁻¹' E = E by simpa using hInv (-g), Set.inter_self])
  have heq := tendsto_nhds_unique tendsto_const_nhds h
  have hfact : μ.real E * (μ.real E - 1) = 0 := by linarith only [heq]
  rcases mul_eq_zero.mp hfact with hz | hone
  · exact Or.inl ((measureReal_eq_zero_iff (measure_ne_top μ E)).mp hz)
  · right
    have hc : μ.real Eᶜ = 0 := by
      rw [probReal_compl_eq_one_sub hE]
      linarith
    exact (measureReal_eq_zero_iff (measure_ne_top μ Eᶜ)).mp hc

end TiltedIsing.Impl.Transfer

end
