-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarKernelStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitMomentsStatement
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitFaithfulObservation
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitSubwindowSelection

/-! # The planar kernel along an admissible winding sequence

A compact ball in the positive slope quadrant is chosen before the kernel radius.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Hmsos TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris
open TiltedIsing.Impl.Sos
open scoped Classical Topology
noncomputable section

/-- A positive limiting slope supplies the compact set required,
uniformly for all winding sequences approaching that slope. -/
theorem hmsosWindings_eventually_mem_compactPositiveSlopes
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ K : Set (ℝ × ℝ), CompactPositiveSlopes K ∧ K ∈ 𝓝 (θ₁, θ₂) ∧
      ∀ n Θ₁ Θ₂ : ℕ → ℕ+, HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
        ∀ᶠ k in atTop,
          (((Θ₁ k : ℕ) : ℝ) / (n k : ℕ), ((Θ₂ k : ℕ) : ℝ) / (n k : ℕ)) ∈ K := by
  let δ := min θ₁ θ₂ / 2
  have hδ : 0 < δ := half_pos (lt_min hθ₁ hθ₂)
  let K := Metric.closedBall (θ₁, θ₂) δ
  have hK : CompactPositiveSlopes K := by
    refine ⟨isCompact_closedBall _ _, ?_⟩
    intro p hp
    have hdist : dist p (θ₁, θ₂) ≤ δ := Metric.mem_closedBall.mp hp
    rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hdist
    have hle₁ := (abs_le.mp hdist.1).1
    have hle₂ := (abs_le.mp hdist.2).1
    have hmin₁ := min_le_left θ₁ θ₂
    have hmin₂ := min_le_right θ₁ θ₂
    dsimp [δ] at hle₁ hle₂
    exact ⟨by linarith, by linarith⟩
  have hnhds : K ∈ 𝓝 (θ₁, θ₂) := Metric.closedBall_mem_nhds _ hδ
  exact ⟨K, hK, hnhds, fun _ _ _ hw =>
    (hw.2.1.prodMk_nhds hw.2.2).eventually hnhds⟩

/-- Along an admissible winding sequence the chart and normalized
kernel identity hold eventually for each fixed radius. The same
temperature threshold works for every radius and every such sequence. -/
theorem hmsosPlanarKernelIdentification_of_windings
    (hkernel : HmsosPlanarKernelIdentificationStatement)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    ∃ β₀ : ℝ, ∃ hβ₀ : hmsosConditionalLocalityBetaThreshold ≤ β₀,
      0 < β₀ ∧ ∀ (r : ℕ) (n Θ₁ Θ₂ : ℕ → ℕ+),
        HmsosWindingsConverge n Θ₁ Θ₂ θ₁ θ₂ →
        ∀ᶠ k in atTop, ∀ (β : ℝ) (hβ : β₀ ≤ β)
          (ψ : PeriodicFootprintReference (n k) (Θ₁ k) (Θ₂ k))
          (o : HexVertex) (A : Finset HexVertex),
          (∀ v ∈ A, v ∈ honeycomb.ball o ((r / 2 : ℕ) : ℕ∞)) →
          ∃ S : Finset Square,
            IsProbabilityMeasure
              (hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r) ∧
            hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
              hmsosPulledBackPeriodicRadiusKernel β ψ A o r S (hβ₀.trans hβ) := by
  obtain ⟨K, hK, _, hslope⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨β₀, hβ₀, hpos, h⟩ := hkernel
  refine ⟨β₀, hβ₀, hpos, fun r n Θ₁ Θ₂ hw => ?_⟩
  obtain ⟨n₀, h₀⟩ := h K hK r
  filter_upwards [hw.1.eventually_ge_atTop n₀, hslope n Θ₁ Θ₂ hw] with k hk hs
  intro β hβ ψ o A hA
  obtain ⟨S, _, _, hprob, heq⟩ := h₀ (n k) (Θ₁ k) (Θ₂ k) hk hs β hβ ψ o A hA
  exact ⟨S, hprob, heq⟩

/-- A chart certifying the source's unique complete component lifts
gives exactly the faithful observation, independently of the chosen sheet. -/
theorem hmsosFaithfulObservation_eq_of_observationSheet {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber
      (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (S : Finset Square)
    (hS : HmsosObservationSheet ψ σ A S) :
    hmsosFaithfulObservation ψ σ A =
      .inl (Quotient.mk _ (hmsosEmbeddedPeriodicList ψ σ
        (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S)) := by
  have hex : ∃ T, HmsosObservationSheet ψ σ A T := ⟨S, hS⟩
  unfold hmsosFaithfulObservation
  rw [dite_eq_left hex]
  congr 2
  let π := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  have h := hmsosEmbeddedPeriodicList_subwindow ψ σ A A (fun _ hv => hv)
    hex.choose S hex.choose_spec hS
  have hall (m) (hm : m ∈ hmsosEmbeddedPeriodicList ψ σ (A.image π) hex.choose) :
      ∃ v ∈ A, ∃ q ∈ footprintStackPattern ψ.sortSpin m.1, v = q.1 ∨ v = q.2 := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hm
    have hd : (⟨D, hmsosIsolatedSpinChange ψ σ D⟩ : HmsosLocalDefectDatum n Θ₁ Θ₂) ∈
        hmsosDefectListRepresentative ψ (A.image π) σ :=
      Finset.mem_image.mpr ⟨D, hD, rfl⟩
    exact (hex.choose_spec _ hd).1.2.2.2.2
  rwa [Finset.filter_eq_self.mpr hall] at h

/-- A faithful window value is determined by the complete state. In the
wrapping branch the quotient identifies precisely the codes for the
same decoded complete list, with the same periods. -/
theorem hmsosCommonObservationFaithful_eq {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (L : HmsosCommonMarkedList)
    (hL : HmsosCommonObservationFaithful ψ σ A L) :
    L = hmsosFaithfulObservation ψ σ A := by
  cases L with
  | inl L =>
    obtain ⟨S, hS, rfl⟩ := hL
    exact (hmsosFaithfulObservation_eq_of_observationSheet ψ σ A S hS).symm
  | inr L =>
    obtain ⟨hS, hdecode⟩ := hL
    rw [hmsosFaithfulObservation, dif_neg hS]
    apply congrArg Sum.inr
    induction L using Quotient.inductionOn with
    | h c =>
      exact (hmsosPeriodicCommonList_eq_iff _ _).2
        (hdecode.trans (hmsosPeriodicObservationCode_decode ψ σ A).symm)

/-- All total faithful observation systems agree on every orbit and every
window. This includes every finite-volume atom in the wrapping branch. -/
theorem hmsosCommonObservationSystemFaithful_eq
    (observe : ∀ n Θ₁ Θ₂ : ℕ+, PhysicalHmsosDiagonalOrbit n Θ₁ Θ₂ → HmsosCommonDecoration)
    (h : HmsosCommonObservationSystemFaithful observe) :
    observe = hmsosFaithfulObservationSystem := by
  funext n Θ₁ Θ₂ q A
  exact hmsosCommonObservationFaithful_eq _ _ _ _ (h n Θ₁ Θ₂ q A)

/-- The canonical finite-volume observation is independent of the common
integer height representative of the state and its reference. -/
theorem hmsosFaithfulObservation_commonShift {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex) (k : ℤ) :
    hmsosFaithfulObservation (hmsosShiftReference ψ k) (hmsosDiagonalShiftFiberState ψ k σ) A =
      hmsosFaithfulObservation ψ σ A :=
  (hmsosCommonObservationFaithful_eq _ _ _ _
    (hmsosCommonObservationFaithful_shift ψ k σ A _
      (hmsosFaithfulObservation_faithful ψ σ A))).symm

/-- Finite planar marks are determined by their support and the full
indicator of their changed cubes. -/
theorem hmsosExpandPlanarMark_injective : Function.Injective hmsosExpandPlanarMark := by
  intro m p h
  have hs : m.1 = p.1 := congrArg (fun d : Finset Square × (Cube → Bool) => d.1) h
  apply Prod.ext hs
  ext x
  have hc : decide (x ∈ m.2) = decide (x ∈ p.2) :=
    congrArg (fun d : Finset Square × (Cube → Bool) => d.2 x) h
  exact decide_eq_decide.mp hc

/-- The flagged planar or wrapping observation is determined by the
complete footprint-selected torus marks at this reference. Coordinates
outside the selected defects cannot affect the observation. -/
theorem hmsosFaithfulObservation_eq_of_defectListRepresentative_eq {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A : Finset HexVertex)
    (h : hmsosDefectListRepresentative ψ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ =
      hmsosDefectListRepresentative ψ (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) τ) :
    hmsosFaithfulObservation ψ σ A = hmsosFaithfulObservation ψ τ A := by
  have hsheet (S : Finset Square) :
      HmsosObservationSheet ψ σ A S ↔ HmsosObservationSheet ψ τ A S := by
    unfold HmsosObservationSheet
    rw [h]
  by_cases he : ∃ S, HmsosObservationSheet ψ σ A S
  · obtain ⟨S, hS⟩ := he
    rw [hmsosFaithfulObservation_eq_of_observationSheet ψ σ A S hS,
      hmsosFaithfulObservation_eq_of_observationSheet ψ τ A S ((hsheet S).mp hS)]
    apply congrArg Sum.inl
    apply congrArg (Quotient.mk _)
    apply Finset.image_injective hmsosExpandPlanarMark_injective
    rw [hmsosEmbeddedPeriodicList_eq_pullback, hmsosEmbeddedPeriodicList_eq_pullback, h]
  · have ht : ¬ ∃ S, HmsosObservationSheet ψ τ A S :=
      fun ⟨S, hS⟩ => he ⟨S, (hsheet S).mpr hS⟩
    rw [hmsosFaithfulObservation, dif_neg he, hmsosFaithfulObservation, dif_neg ht]
    apply congrArg Sum.inr
    apply (hmsosPeriodicCommonList_eq_iff _ _).2
    rw [hmsosPeriodicObservationCode_decode, hmsosPeriodicObservationCode_decode]
    exact congrArg (fun F => (⟨n, Θ₁, Θ₂, Quotient.mk hmsosDefectListSetoid F⟩ :
      Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂)) h

/-- A complete union-window representative list determines every
subwindow's faithful observation, including the choice of wrapping
branch in that subwindow (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosFaithfulObservation_eq_of_supersetDefectList_eq {n Θ₁ Θ₂ : ℕ+}
    (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ τ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight)
    (A B : Finset HexVertex) (hAB : A ⊆ B)
    (h : hmsosDefectListRepresentative ψ (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) σ =
      hmsosDefectListRepresentative ψ (B.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) τ) :
    hmsosFaithfulObservation ψ σ A = hmsosFaithfulObservation ψ τ A := by
  let π := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  let touches (W : HmsosReferenceWindow n Θ₁ Θ₂) (D : Finset (TransverseTorus n Θ₁ Θ₂)) :=
    ∃ t ∈ periodicFootprintPattern ψ D,
      t.1 ∈ W ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ W
  have hsub : A.image π ⊆ B.image π := Finset.image_subset_image hAB
  have hrestrict (s : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight) :
      hmsosDefectListRepresentative ψ (A.image π) s =
        (hmsosDefectListRepresentative ψ (B.image π) s).filter
          (fun d => touches (A.image π) d.support) := by
    let C := quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂) ψ.quotientHeight s)
    let mark (D : Finset (TransverseTorus n Θ₁ Θ₂)) : HmsosLocalDefectDatum n Θ₁ Θ₂ :=
      ⟨D, hmsosIsolatedSpinChange ψ s D⟩
    change (C.filter (touches (A.image π))).image mark =
      ((C.filter (touches (B.image π))).image mark).filter
        (fun d => touches (A.image π) d.support)
    rw [Finset.filter_image]
    apply congrArg (Finset.image mark)
    apply Finset.ext
    intro D
    constructor
    · intro hD
      obtain ⟨hC, hA⟩ := Finset.mem_filter.mp hD
      have hB : touches (B.image π) D := by
        obtain ⟨t, ht, hmeet⟩ := hA
        exact ⟨t, ht, hmeet.imp (fun h => hsub h) (fun h => hsub h)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC, hB⟩, hA⟩
    · intro hD
      obtain ⟨hB, hA⟩ := Finset.mem_filter.mp hD
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hB).1, hA⟩
  apply hmsosFaithfulObservation_eq_of_defectListRepresentative_eq
  rw [hrestrict σ, hrestrict τ, h]

end
end TiltedIsing.Impl.Transfer
end
