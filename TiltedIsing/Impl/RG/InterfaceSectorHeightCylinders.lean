-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InterfaceSectorOrientationMixing
public import TiltedIsing.Frozen.Defs.ConvergesLocally
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPalmPatch
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport

/-! # From rooted height cylinders to the interface orientation cylinders -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory Filter Topology Lozenge Transfer
open scoped ENNReal

/-- The east and diagonal height increments determine the orientation
at their common black site. -/
theorem interfaceSectorOrientation_eq_of_three_heights (M N : PlaneHoneycombMatching)
    (p : ℤ × ℤ) (h₀ : matchingHeight M p = matchingHeight N p)
    (he : matchingHeight M (p + (1, 0)) = matchingHeight N (p + (1, 0)))
    (hd : matchingHeight M (p + (1, 1)) = matchingHeight N (p + (1, 1))) :
    interfaceSectorOrientationField M p = interfaceSectorOrientationField N p := by
  rw [matchingHeight_east, matchingHeight_east, h₀] at he
  rw [matchingHeight_diagonal, matchingHeight_diagonal, h₀] at hd
  have he' := add_left_cancel he
  have hd' := add_left_cancel hd
  simp only [interfaceSectorOrientationField, matchingEastStep] at he' hd' ⊢
  generalize M.val (blackVertex p) = i at he' hd' ⊢
  generalize N.val (blackVertex p) = j at he' hd' ⊢
  fin_cases i <;> fin_cases j <;> simp_all

/-- Convergence on rooted-height cylinders gives the base convergence
needed by the interface joint-limit criterion. An orientation cylinder
is a finite union of disjoint height cylinders on the support of honest
matching laws (Theorem 5.1 [`thm:coefficient-rg`]; §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
theorem interfaceSectorOrientation_baseConvergence_of_heightCylinders
    (P : ℕ+ → Measure PlaneHoneycombMatching) (ν : Measure PlaneHoneycombMatching)
    (h : ConvergesLocally (fun n => (P n).map matchingHeight) (ν.map matchingHeight))
    (C : Finset (ℤ × ℤ)) (η : (ℤ × ℤ) → Fin 3) :
    Tendsto (fun n => ((P n).map interfaceSectorOrientationField) {φ | ∀ i ∈ C, φ i = η i}) atTop
      (𝓝 ((ν.map interfaceSectorOrientationField) {φ | ∀ i ∈ C, φ i = η i})) := by
  classical
  let W := (C ∪ C.image (· + (1, 0))) ∪ C.image (· + (1, 1))
  let f : PlaneHoneycombMatching → W → ℤ := fun M => W.restrict (matchingHeight M)
  let S : Set ((ℤ × ℤ) → Fin 3) := {φ | ∀ i ∈ C, φ i = η i}
  let E := interfaceSectorOrientationField ⁻¹' S
  have hS : MeasurableSet S := by
    have he : S = (C.restrict : ((ℤ × ℤ) → Fin 3) → C → Fin 3) ⁻¹' {C.restrict η} := by
      ext φ
      simp [S, funext_iff]
    rw [he]
    exact (Finset.measurable_restrict C) (measurableSet_singleton _)
  have hη (M N : PlaneHoneycombMatching) (hf : f M = f N) (hM : M ∈ E) : N ∈ E := by
    intro p hp
    have hW (x : ℤ × ℤ) (hx : x ∈ W) : matchingHeight M x = matchingHeight N x :=
      congrFun hf ⟨x, hx⟩
    have he := interfaceSectorOrientation_eq_of_three_heights M N p
      (hW p (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
      (hW _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))))
      (hW _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)))
    exact he.symm.trans (hM p hp)
  let V : Set (W → ℤ) := f '' E
  let A (v : V) : Set PlaneHoneycombMatching := f ⁻¹' {v.1}
  have hraw := hmsosRawMatchingObservation_isClosedEmbedding
  let : CompactSpace PlaneHoneycombMatching := ⟨hraw.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hraw.isClosed_range.isCompact)⟩
  have hheight : Continuous (fun M : PlaneHoneycombMatching => matchingHeight M) :=
    continuous_pi fun x => hmsosMatchingHeight_continuous x
  have hf : Continuous f :=
    continuous_pi fun x : W => hmsosMatchingHeight_continuous x.1
  let : Fintype V :=
    ((isCompact_iff_finite.mp (isCompact_range hf)).subset (Set.image_subset_range _ _)).fintype
  have hE : E = ⋃ v : V, A v := by
    ext M
    simp only [Set.mem_iUnion]
    constructor
    · intro hM
      exact ⟨⟨f M, ⟨M, hM, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨v, N, hN, rfl⟩, hM⟩
      exact hη N M hM.symm hN
  have hdis : Pairwise (fun v w => Disjoint (A v) (A w)) := by
    intro v w hvw
    refine Set.disjoint_left.2 fun M hMv hMw => hvw (Subtype.ext ?_)
    exact hMv.symm.trans hMw
  have hmeas (v : V) : MeasurableSet (A v) := hf.measurable (measurableSet_singleton _)
  have hl (v : V) : Tendsto (fun n => P n (A v)) atTop (𝓝 (ν (A v))) := by
    let ξ (x : ℤ × ℤ) : ℤ := if hx : x ∈ W then v.1 ⟨x, hx⟩ else 0
    let H : Set ((ℤ × ℤ) → ℤ) := {g | ∀ x ∈ W, g x = ξ x}
    have hH : H = (W.restrict : ((ℤ × ℤ) → ℤ) → W → ℤ) ⁻¹' {v.val} := by
      ext g
      change (∀ x ∈ W, g x = ξ x) ↔ W.restrict g = v.val
      constructor
      · intro hg
        funext x
        simpa only [ξ, Finset.restrict, dite_eq_left x.property] using hg x.val x.property
      · intro hg x hx
        simpa only [ξ, Finset.restrict, dite_eq_left hx] using congrFun hg ⟨x, hx⟩
    have hHm : MeasurableSet H := by
      rw [hH]
      exact (Finset.measurable_restrict W) (measurableSet_singleton _)
    have ht := h W ξ
    change Tendsto (fun n => ((P n).map matchingHeight) H) atTop (𝓝 ((ν.map matchingHeight) H)) at ht
    have he : matchingHeight ⁻¹' H = A v := by rw [hH]; rfl
    simpa only [Measure.map_apply hheight.measurable hHm, he] using ht
  change Tendsto (fun n => ((P n).map interfaceSectorOrientationField) S) atTop
    (𝓝 ((ν.map interfaceSectorOrientationField) S))
  simp only [Measure.map_apply measurable_interfaceSectorOrientationField hS]
  change Tendsto (fun n => P n E) atTop (𝓝 (ν E))
  simp only [hE, measure_iUnion hdis hmeas, tsum_fintype]
  exact tendsto_finsetSum Finset.univ (fun v _ => hl v)

/-! ## Statement

The finite-volume and limiting matching measures are observed on their
actual rooted heights. The same three height coordinates recover the
orientation at each black site. The orientation cylinder is a union
over the feasible restrictions to that finite height window. Those
restrictions are finite because the plane matching carrier is compact
and the height readout on the window is discrete. Summing the finitely
many cylinder limits gives the orientation cylinder limit.
-/

end TiltedIsing.Impl.RG
