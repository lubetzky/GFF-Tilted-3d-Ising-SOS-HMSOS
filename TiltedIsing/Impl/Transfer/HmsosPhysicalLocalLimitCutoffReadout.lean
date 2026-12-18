-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelSequence
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSubwindowSelection
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Transport of the cut-off gas to the faithful observation -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- An anchored cutoff sheet identifies the actual faithful singleton
marginal with the pullback injected into the common list carrier.
This applies to the actual normalized restricted fiber (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosCutoffFaithfulLaw_eq_of_observationSheet {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hS : ∀ σ : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r,
      HmsosObservationSheet ψ σ.val A S) :
    ((hmsosRadiusTruncatedStatePMF_of_summable β ψ
      (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r
      ⟨β, le_rfl, hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ hβ⟩).map
      (fun σ => hmsosFaithfulObservation ψ σ.val A)).toMeasure =
        (hmsosPulledBackPeriodicRadiusKernel β ψ A o r S hβ).map Sum.inl := by
  have he (σ : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :=
    hmsosFaithfulObservation_eq_of_observationSheet ψ σ.val A S (hS σ)
  unfold hmsosPulledBackPeriodicRadiusKernel
  rw [PMF.toMeasure_map _ _ (by intro E hE; trivial), PMF.map_comp]
  simp_rw [he]
  rfl

/-- On each atom, all faithful subwindow marks of an anchored cutoff
sheet come from one restriction of the whole union-window list.
The footprint test in the conclusion takes place on the planar lift. -/
theorem hmsosCutoffFaithfulReadout_eq_of_observationSheets {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂) (o : HexVertex) (r : ℕ)
    (σ : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    (W : Finset (Finset HexVertex)) (B : Finset HexVertex) (S : Finset Square)
    (hWB : ∀ A ∈ W, A ⊆ B)
    (hB : HmsosObservationSheet ψ σ.val B S)
    (hA : ∀ A ∈ W, ∃ T : Finset Square, HmsosObservationSheet ψ σ.val A T) :
    (fun A : W => hmsosFaithfulObservation ψ σ.val A.val) =
      fun A : W =>
        Sum.inl (Quotient.mk hmsosPlanarCommonListSetoid
          ((hmsosEmbeddedPeriodicList ψ σ.val
            (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S).filter
              (fun d => ∃ v ∈ A.val, ∃ q ∈ footprintStackPattern ψ.sortSpin d.1,
                v = q.1 ∨ v = q.2))) := by
  funext A
  obtain ⟨T, hT⟩ := hA A.val A.property
  rw [hmsosEmbeddedPeriodicList_subwindow ψ σ.val B A.val (hWB A.val A.property)
    S T hB hT]
  exact hmsosFaithfulObservation_eq_of_observationSheet ψ σ.val A.val T hT

/-- A finite connected component lift covers the same full support as
another lift only by one period translation. Injectivity in the collar
of the embedded lift rules out different lifts along any support path. -/
theorem hmsosConnectedSupportLift_eq_periodTranslate {n Θ₁ Θ₂ : ℕ+}
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (E F : Finset Square)
    (hF : F.Nonempty) (hconn : SqStarConnected (F : Set Square))
    (hproj : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      (nbhd2 (E : Set Square)))
    (hE : E.image (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂) = D)
    (hF' : F.image (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂) = D) :
    ∃ t ∈ transverseLattice n Θ₁ Θ₂, F.image (fun x => x + t) = E := by
  let π : Square → TransverseTorus n Θ₁ Θ₂ := QuotientAddGroup.mk
  obtain ⟨f, hf⟩ := hF
  have hfE : π f ∈ E.image π := by rw [hE, ← hF']; exact Finset.mem_image_of_mem π hf
  obtain ⟨e, he, hef⟩ := Finset.mem_image.mp hfE
  let t := e - f
  have ht : t ∈ transverseLattice n Θ₁ Θ₂ := QuotientAddGroup.eq_iff_sub_mem.mp hef
  have hπ (x : Square) : π (x + t) = π x := by
    change QuotientAddGroup.mk (x + t) = QuotientAddGroup.mk x
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).mpr ht, add_zero]
  have hsub : ∀ x ∈ F, x + t ∈ E := by
    intro x hx
    have hpath := hconn (a := f) (b := x) hf hx
    induction hpath with
    | refl => simpa only [t, add_sub_cancel] using he
    | @tail a b _ hab ha =>
      have hb : π b ∈ E.image π := by
        rw [hE, ← hF']
        exact Finset.mem_image_of_mem π hab.2.1
      obtain ⟨q, hq, hqb⟩ := Finset.mem_image.mp hb
      have hba : SqStarAdj b a := sqStarGraph.adj_symm hab.2.2
      have hadj : SqStarAdj (b + t) (a + t) := by
        refine ⟨fun h => hba.1 (add_right_cancel h), ?_⟩
        simpa [Prod.add_def] using hba.2
      have hdist : sqStarDist (b + t) (a + t) ≤ 2 := by
        rw [sqStarDist_eq_supDist]
        exact hadj.2.le.trans (by norm_num)
      have hbN := mem_nbhd2_of_sqStarDist_le (D := (E : Set Square)) (ha hab.1) hdist
      have hqN := mem_nbhd2_of_sqStarDist_le (D := (E : Set Square)) hq
        (show sqStarDist q q ≤ 2 by simp [sqStarDist_eq_supDist])
      have heq := hproj hqN hbN (hqb.trans (hπ b).symm)
      exact heq ▸ hq
  refine ⟨t, ht, Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hsub y hy
  · intro x hx
    have hxF : π x ∈ F.image π := by
      rw [hF', ← hE]
      exact Finset.mem_image_of_mem π hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hxF
    have hyE := hsub y hy
    have hyN := mem_nbhd2_of_sqStarDist_le (D := (E : Set Square)) hyE
      (show sqStarDist (y+t) (y+t) ≤ 2 by simp [sqStarDist_eq_supDist])
    have hxN := mem_nbhd2_of_sqStarDist_le (D := (E : Set Square)) hx
      (show sqStarDist x x ≤ 2 by simp [sqStarDist_eq_supDist])
    exact Finset.mem_image.mpr ⟨y, hy, hproj hyN hxN ((hπ y).trans hyx)⟩

end
end TiltedIsing.Impl.Transfer
end
