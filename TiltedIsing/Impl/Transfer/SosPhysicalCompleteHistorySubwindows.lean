-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalCompleteHistoryProjection
import TiltedIsing.Impl.Transfer.PhysicalPalmLimit

/-! # Complete SOS history observations in nested windows

§6.4 [`sec:sos-physical-limit`]. Subwindows select whole components
of the same history. On the quotient the selection uses the quotient
pattern, including when a component wraps.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open Filter MeasureTheory Topology
open scoped Classical
noncomputable section

/-- Restrict a quotient observation by triangle incidence, preserving every
periodic component mark and both full spin-change masks. -/
theorem sosLocalHistoryList_subwindow {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (h : twoStepHistory n Θ₁ Θ₂ φ hφ)
    {A W : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))} (hAW : A ⊆ W) :
    (sosLocalHistoryList B W h).filter (fun m =>
      ¬ Disjoint A (periodicPatternSupport n Θ₁ Θ₂ m.pattern)) =
      sosLocalHistoryList B A h := by
  have hmeet (P : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
      (hP : ¬ Disjoint A P) : ¬ Disjoint W P := by
    obtain ⟨x, hxA, hxP⟩ := Finset.not_disjoint_iff.mp hP
    exact Finset.not_disjoint_iff.mpr ⟨x, hAW hxA, hxP⟩
  ext m
  simp only [sosLocalHistoryList, Finset.mem_filter, Finset.mem_image,
    Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨⟨C, _, rfl⟩, hm⟩
    exact ⟨C, hm, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨⟨C, hmeet _ hC, rfl⟩, hC⟩

/-- Quotient subwindows give the same two flags at any retained column,
without an embedding condition. -/
theorem sosPeriodicMarkedColumnFlags_subwindow {n Θ₁ Θ₂ : ℕ+}
    (L : Finset (SosLocalHistoryComponent n Θ₁ Θ₂))
    (A : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)))
    (q : PeriodicTile n Θ₁ Θ₂) (hq : q.1 ∈ A) (c : Cube) :
    sosPeriodicMarkedColumnFlags
        (L.filter (fun m => ¬ Disjoint A (periodicPatternSupport n Θ₁ Θ₂ m.pattern))) q c =
      sosPeriodicMarkedColumnFlags L q c := by
  have hmeet (m : SosLocalHistoryComponent n Θ₁ Θ₂) (hm : q ∈ m.pattern) :
      ¬ Disjoint A (periodicPatternSupport n Θ₁ Θ₂ m.pattern) :=
    Finset.not_disjoint_iff.mpr
      ⟨q.1, hq, Finset.mem_biUnion.mpr ⟨q, hm, Finset.mem_insert_self _ _⟩⟩
  have hmem (m : SosLocalHistoryComponent n Θ₁ Θ₂) (hm : q ∈ m.pattern) :
      m ∈ L.filter (fun m => ¬ Disjoint A (periodicPatternSupport n Θ₁ Θ₂ m.pattern)) ↔
        m ∈ L := by simp [hmeet m hm]
  apply Prod.ext <;> apply Bool.decide_congr
  · exact ⟨fun ⟨m, hm, hp, hd⟩ => ⟨m, (hmem m hp).mp hm, hp, hd⟩,
      fun ⟨m, hm, hp, hd⟩ => ⟨m, (hmem m hp).mpr hm, hp, hd⟩⟩
  · exact ⟨fun ⟨m, hm, hp, hd⟩ => ⟨m, (hmem m hp).mp hm, hp, hd⟩,
      fun ⟨m, hm, hp, hd⟩ => ⟨m, (hmem m hp).mpr hm, hp, hd⟩⟩

/-- On a common planar reference, subwindows select complete histories by
their enlarged triangle patterns and preserve all constituent data. -/
theorem sosPlanarWindowComponentList_subwindow (β : ℝ)
    (Ω : Finset (HexVertex × HexVertex))
    (hΩ : ∃ φ : PlanarFootprintReference, (Ω : Set _) ⊆ φ.tiling)
    (d : SosPlanarWindowHistory (sosPlanarWindowReference Ω hΩ) β Ω)
    {A W : Finset HexVertex} (hAW : A ⊆ W) :
    (sosPlanarWindowComponentList β Ω hΩ W d).filter
      (fun m => ¬ Disjoint A (triangleSupport m.1)) =
      sosPlanarWindowComponentList β Ω hΩ A d := by
  have hmeet (P : Finset (HexVertex × HexVertex)) (hP : ¬ Disjoint A (triangleSupport P)) :
      ¬ Disjoint W (triangleSupport P) := by
    obtain ⟨x, hxA, hxP⟩ := Finset.not_disjoint_iff.mp hP
    exact Finset.not_disjoint_iff.mpr ⟨x, hAW hxA, hxP⟩
  ext m
  simp only [sosPlanarWindowComponentList, Finset.mem_filter, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨P, _, rfl⟩, hm⟩
    exact ⟨P, hm, rfl⟩
  · rintro ⟨P, hP, rfl⟩
    exact ⟨⟨P, hmeet _ hP, rfl⟩, hP⟩

/-- The common-lift readout at a retained reference face is independent
of the enclosing window. The witness sets in the two selections coincide
on that face, including the case of an absent history. -/
theorem sosCompleteHistoryAtColumn_subwindow {φ : PlanarFootprintReference} {β : ℝ}
    (z : Square) (L : Finset (SosCommonLiftComponent φ β)) (A : Finset HexVertex)
    (hdis : ∀ d ∈ L, ∀ e ∈ L, d ≠ e → Disjoint d.1 e.1)
    (hA : (SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z)).1 ∈ A) :
    sosCompleteHistoryAtColumn z
        (L.filter fun m => ¬ Disjoint A (triangleSupport m.1)) =
      sosCompleteHistoryAtColumn z L := by
  let q := SosFinitePlanarHistory.faceTile (columnReferenceFace φ.spin z)
  have hmeet (m : SosCommonLiftComponent φ β) (hm : q ∈ m.1) :
      ¬ Disjoint A (triangleSupport m.1) :=
    Finset.not_disjoint_iff.mpr
      ⟨q.1, hA, Finset.mem_biUnion.mpr ⟨q, hm, Finset.mem_insert_self _ _⟩⟩
  by_cases hex : ∃ m ∈ L, q ∈ m.1
  · obtain ⟨m, hm, hq⟩ := hex
    have hm' : m ∈ L.filter (fun m => ¬ Disjoint A (triangleSupport m.1)) :=
      Finset.mem_filter.mpr ⟨hm, hmeet m hq⟩
    have hdis' : ∀ d ∈ L.filter (fun m => ¬ Disjoint A (triangleSupport m.1)),
        ∀ e ∈ L.filter (fun m => ¬ Disjoint A (triangleSupport m.1)),
          d ≠ e → Disjoint d.1 e.1 :=
      fun d hd e he hne => hdis d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 hne
    rw [sosCompleteHistoryAtColumn_eq_some z _ hdis' hm' hq,
      sosCompleteHistoryAtColumn_eq_some z L hdis hm hq]
  · have hsub : ¬ ∃ m ∈ L.filter (fun m => ¬ Disjoint A (triangleSupport m.1)), q ∈ m.1 :=
      fun ⟨m, hm, hq⟩ => hex ⟨m, (Finset.mem_filter.mp hm).1, hq⟩
    unfold sosCompleteHistoryAtColumn
    rw [dite_eq_right hsub, dite_eq_right hex]

/-- A single lift aligns the Palm atom with every nested quotient window.
The larger observation keeps the whole periodic marks even at a wrapping column. -/
theorem sosMarkedColumnObservation_eq_nestedPeriodicHistory
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (S : PhysicalSosRoot n Θ₁ Θ₂) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) :
    let q : PhysicalSosDiagonalOrbit n Θ₁ Θ₂ :=
      Quotient.mk _ (physicalSosPalmCommonRoot S).1
    let a := (sosPhysicalDiagonalHistoryEquiv n Θ₁ Θ₂).symm q
    ∃ d : ℤ, ∀ (z : Square) (k : ℤ)
      (A W : Finset (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))),
      A ⊆ W →
      let y : Square := (z.1 - d, z.2 - d)
      let t := sosLocalityFacePeriodicTile n Θ₁ Θ₂
        (columnReferenceFace (sosPhysicalImageReference a.1).1 y)
      t.1 ∈ A →
        (sosPhysicalRootDiagonalObservation sosMarkedColumnObservation S).2.2 (z.1,z.2,k) =
          sosPeriodicMarkedColumnFlags (sosLocalHistoryList B W a.2) t (y.1,y.2,k-d) ∧
        (sosLocalHistoryList B W a.2).filter
          (fun m => ¬ Disjoint A (periodicPatternSupport n Θ₁ Θ₂ m.pattern)) =
            sosLocalHistoryList B A a.2 := by
  obtain ⟨d, hd⟩ := sosMarkedColumnObservation_eq_periodicHistory S B
  exact ⟨d, fun z k A W hAW ht =>
    ⟨hd z k W (hAW ht), sosLocalHistoryList_subwindow B _ hAW⟩⟩

/-- If a sequence of common-lift list laws is locally convergent, its nested
planar list identities survive in the limit. Each identity is a clopen
condition on just two complete list coordinates. -/
theorem sosCompleteLiftList_subwindows_ae_of_tendsto
    {φ : PlanarFootprintReference} {β : ℝ}
    [MeasurableSpace (Finset HexVertex → SosCompleteLiftList φ β)]
    [OpensMeasurableSpace (Finset HexVertex → SosCompleteLiftList φ β)]
    {μ : ℕ → ProbabilityMeasure (Finset HexVertex → SosCompleteLiftList φ β)}
    {Q : ProbabilityMeasure (Finset HexVertex → SosCompleteLiftList φ β)}
    (hconv : Tendsto μ atTop (𝓝 Q))
    (hfinite : ∀ A W : Finset HexVertex, A ⊆ W →
      ∀ᶠ k in atTop, ∀ᵐ L : Finset HexVertex → SosCompleteLiftList φ β ∂(μ k : Measure _),
        L A = (L W).filter (fun m => ¬ Disjoint A (triangleSupport m.1))) :
    ∀ᵐ L : Finset HexVertex → SosCompleteLiftList φ β ∂(Q : Measure _), ∀ A W : Finset HexVertex, A ⊆ W →
      L A = (L W).filter (fun m => ¬ Disjoint A (triangleSupport m.1)) := by
  simp only [ae_all_iff]
  intro A W hAW
  let D := SosCompleteLiftList φ β
  let project : (Finset HexVertex → D) → D × D := fun L => (L A, L W)
  let E : Set (Finset HexVertex → D) := project ⁻¹'
    {p | p.1 = p.2.filter (fun m => ¬ Disjoint A (triangleSupport m.1))}
  have hE : IsClopen E :=
    (isClopen_discrete _).preimage ((continuous_apply A).prodMk (continuous_apply W))
  have hzero : (fun k => μ k Eᶜ) =ᶠ[atTop] (fun _ => 0) := by
    filter_upwards [hfinite A W hAW] with k hk
    apply ENNReal.coe_injective
    rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_zero]
    exact (ae_iff (p := fun L => L ∈ E)).mp hk
  letI : Nonempty (Finset HexVertex → D) := ⟨fun _ => (∅ : Finset _)⟩
  have hlim := physicalPalm_tendsto_measure_clopen hconv Eᶜ hE.compl
  have hQzero : Q Eᶜ = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hzero.symm)
  apply (ae_iff (p := fun L => L ∈ E)).mpr
  change (Q : Measure _) Eᶜ = 0
  rw [← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, hQzero, ENNReal.coe_zero]

end
end TiltedIsing.Impl.Transfer
end
