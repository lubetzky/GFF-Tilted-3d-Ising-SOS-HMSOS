-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCutoffAnchors
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitAnchoringRigidity
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationGlue
import TiltedIsing.Impl.Hmsos.ConditionalLocalityPlanarKernelIdentification
import TiltedIsing.Impl.RG.PeriodicLocalityOutputGeometry
import TiltedIsing.Impl.Interface.AxisNeighborhoodPaths

/-! # Identifying the normalized cutoff readout -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical ENNReal
noncomputable section

/-- Equality of the normalized laws forces a planar observation
representative for every truncated periodic atom. The finite-temperature
Boltzmann weight is strictly positive even for atoms of arbitrarily high
energy (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosCutoffReadout_mem_planarRange_of_kernel_eq {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hkernel : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ A o r S hβ)
    (s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r) :
    ∃ F : HmsosPlanarRadiusGasState (periodicSortingPlanarReference ψ) o r,
      hmsosPlanarRadiusGasObservation (periodicSortingPlanarReference ψ) o r A F =
        Quotient.mk _ (hmsosEmbeddedPeriodicList ψ s.val
          (A.image (hmsosPlanarTriangleProjection n Θ₁ Θ₂)) S) := by
  let φ := periodicSortingPlanarReference ψ
  let q := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  let read (t : HmsosRadiusTruncatedStateSpace ψ (q o) r) : HmsosPlanarCommonList :=
    Quotient.mk _ (hmsosEmbeddedPeriodicList ψ t.val (A.image q) S)
  let observe := hmsosPlanarRadiusGasObservation φ o r A
  let p := hmsosRadiusTruncatedStatePMF_of_summable β ψ (q o) r
    ⟨hmsosConditionalLocalityBetaThreshold, hβ,
      hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ hβ⟩
  change ∃ F, observe F = read s
  have hs : s ∈ p.support := by
    dsimp only [p, hmsosRadiusTruncatedStatePMF_of_summable]
    apply (PMF.mem_support_normalize_iff _ _ _).mpr
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (quotientFiberBoltzmannWeight_pos β _ _ _))
  have hread : read s ∈ (p.map read).support :=
    (PMF.mem_support_map_iff _ _ _).mpr ⟨s, hs, rfl⟩
  have hmeas : MeasurableSet ({read s} : Set HmsosPlanarCommonList) := trivial
  have hmass : (p.map read).toMeasure {read s} ≠ 0 := by
    rw [PMF.toMeasure_apply_singleton _ _ hmeas]
    exact hread
  by_contra! hmiss
  apply hmass
  change hmsosPulledBackPeriodicRadiusKernel β ψ A o r S hβ {read s} = 0
  rw [← hkernel]
  simp only [hmsosPlanarRadiusKernel, Measure.smul_apply, Measure.sum_apply _ hmeas,
    Measure.dirac_apply' _ hmeas]
  change _ * ∑' F, hmsosPlanarRadiusGasWeight β φ o r F *
    ({read s} : Set HmsosPlanarCommonList).indicator 1 (observe F) = 0
  simp [Set.indicator, hmiss]

/-- The geometric clauses of the normalized equality certify its
sheet as the faithful observation sheet. Admissibility fixes the common
diagonal shift, so the atomwise planar representative proves incidence
in the literal window and confinement to the radius ball. -/
theorem hmsosObservationSheet_of_planarKernel_eq {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hA : ∀ v ∈ A, v ∈ honeycomb.ball o (r : ℕ∞))
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) (honeycomb.ball o (r : ℕ∞)))
    (hS : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      (nbhd2 (S : Set Square)))
    (hkernel : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ A o r S hβ)
    (s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
    (hlift : ∀ D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          ψ.quotientHeight s.val),
      let E := S.filter fun x => QuotientAddGroup.mk x ∈ D
      E.Nonempty ∧ SqStarConnected (E : Set Square) ∧
        E.image (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂) = D) :
    HmsosObservationSheet ψ s.val A S := by
  let φ := periodicSortingPlanarReference ψ
  let π := hmsosPlanarTriangleProjection n Θ₁ Θ₂
  let mk := hmsosEmbeddedPeriodicMark ψ s.val
  let L := hmsosEmbeddedPeriodicList ψ s.val (A.image π) S
  let p : Square → TransverseTorus n Θ₁ Θ₂ := QuotientAddGroup.mk
  have hgeom (D) (hD : D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
      (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
        ψ.quotientHeight s.val)) :
      let E := (mk D S).1
      E.Nonempty ∧ SqStarConnected (E : Set Square) ∧
        Set.InjOn p (nbhd2 (E : Set Square)) ∧ E.image p = D := by
    obtain ⟨hn, hc, hp⟩ := hlift D hD
    have hES : (mk D S).1 ⊆ S := by
      intro x hx
      simp only [mk, hmsosEmbeddedPeriodicMark, Finset.mem_filter] at hx
      exact hx.1
    exact ⟨hn, hc, hS.mono (TiltedIsing.Impl.Interface.nbhd2_mono_of_subset
      (fun _ hx => hES hx)), hp⟩
  have hL (d) (hd : d ∈ L) : HmsosPlanarMarkAdmissible φ d := by
    obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
    have hfamily := (Finset.mem_filter.mp hD).1
    obtain ⟨hn, hc, hi, hp⟩ := hgeom D hfamily
    exact hmsosEmbeddedPeriodicMark_admissible_of_supportLift
      ψ s.val s.property.1 D hfamily S hn hc hi hp
  obtain ⟨F, hF⟩ := hmsosCutoffReadout_mem_planarRange_of_kernel_eq β ψ A o r S hβ hkernel s
  let G := F.val.filter fun d => ∃ v ∈ A, ∃ t ∈ footprintStackPattern φ.spin d.1,
    v = t.1 ∨ v = t.2
  have hGL : G = L := hmsosCommonList_eq_of_admissible φ G L
    (fun d hd => F.property.1 d (Finset.mem_filter.mp hd).1) hL hF
  intro d hd
  obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hn, hc, hi, hp⟩ := hgeom D (Finset.mem_filter.mp hD).1
  have hmL : mk D S ∈ L := Finset.mem_image.mpr ⟨D, hD, rfl⟩
  have hmG : mk D S ∈ G := hGL ▸ hmL
  have hball (v : HexVertex)
      (hv : v ∈ triangleSupport (footprintStackPattern ψ.sortSpin (mk D S).1)) :
      v ∈ honeycomb.ball o (r : ℕ∞) := by
    obtain ⟨t, ht, rfl | rfl⟩ := (mem_triangleSupport_iff _ _).mp hv
    · exact (F.property.2.2 _ (Finset.mem_filter.mp hmG).1 t ht).1
    · exact (F.property.2.2 _ (Finset.mem_filter.mp hmG).1 t ht).2
  refine ⟨⟨hn, hc, hi, hp, (Finset.mem_filter.mp hmG).2⟩, fun E hE => ?_⟩
  exact hmsosEmbeddedSupport_unique_of_cutoffPatch ψ A D (mk D S).1 E
    (hV.mono (fun v hv => hv.elim (hA v) (hball v))) hi hp hE

/-- The normalized planar kernel gives the actual faithful single-window
law with the same parameters and the same source sheet. -/
theorem hmsosCutoffFaithfulLaw_eq_of_planarKernel_eq {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (ψ : PeriodicFootprintReference n Θ₁ Θ₂)
    (A : Finset HexVertex) (o : HexVertex) (r : ℕ) (S : Finset Square)
    (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (hA : ∀ v ∈ A, v ∈ honeycomb.ball o (r : ℕ∞))
    (hV : Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) (honeycomb.ball o (r : ℕ∞)))
    (hS : Set.InjOn (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂)
      (nbhd2 (S : Set Square)))
    (hkernel : hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r =
      hmsosPulledBackPeriodicRadiusKernel β ψ A o r S hβ)
    (hlift : ∀ (s : HmsosRadiusTruncatedStateSpace ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r)
      D, D ∈ quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
        (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
          ψ.quotientHeight s.val) →
      let E := S.filter fun x => QuotientAddGroup.mk x ∈ D
      E.Nonempty ∧ SqStarConnected (E : Set Square) ∧
        E.image (QuotientAddGroup.mk : Square → TransverseTorus n Θ₁ Θ₂) = D) :
    ((hmsosRadiusTruncatedStatePMF_of_summable β ψ (hmsosPlanarTriangleProjection n Θ₁ Θ₂ o) r
      ⟨β, le_rfl, hmsosConditionalLocalityWeightSummable_of_largeBeta β ψ hβ⟩).map
      (fun s => hmsosFaithfulObservation ψ s.val A)).toMeasure =
        (hmsosPlanarRadiusKernel β (periodicSortingPlanarReference ψ) A o r).map Sum.inl := by
  rw [hkernel]
  exact hmsosCutoffFaithfulLaw_eq_of_observationSheet β ψ A o r S hβ (fun s =>
    hmsosObservationSheet_of_planarKernel_eq β ψ A o r S hβ hA hV hS hkernel s (hlift s))

/-- The physical diagonal projection embeds a sorting-coordinate graph
ball for sufficiently large (n). The sorting rotation preserves walks
and its vertex map is injective. -/
theorem hmsosPlanarTriangleProjection_injOn_ball (n Θ₁ Θ₂ : ℕ+) (o : HexVertex)
    (r : ℕ) (hn : 2 * (r : ℤ) < (n : ℕ)) :
    Set.InjOn (hmsosPlanarTriangleProjection n Θ₁ Θ₂) (honeycomb.ball o (r : ℕ∞)) := by
  let f : honeycomb →g honeycomb := ⟨sortingRotateHex, sortingRotateHex_adj⟩
  have hball {x : HexVertex} (hx : x ∈ honeycomb.ball o (r : ℕ∞)) :
      f x ∈ honeycomb.ball (f o) ((r + 1 : ℕ) : ℕ∞) := by
    change honeycomb.edist x o < (r : ℕ∞) at hx
    obtain ⟨w, hw⟩ := honeycomb.exists_walk_of_edist_ne_top (ne_top_of_lt hx)
    change honeycomb.edist (f x) (f o) < ((r + 1 : ℕ) : ℕ∞)
    have h := (w.map f).edist_le
    rw [SimpleGraph.Walk.length_map, hw] at h
    exact h.trans_lt (hx.trans_le (by exact_mod_cast Nat.le_succ r))
  intro x hx y hy he
  apply sortingRotateHex_injective
  exact diagonalQuotient_injectiveOn_honeycombBall n Θ₁ Θ₂ (f o) r hn
    (hball hx) (hball hy) he

/-- Along every admissible winding sequence, the sheet in the
unchanged normalized equality is an observation sheet for every
truncated atom. Its source threshold is uniform in the windows. -/
theorem hmsosPlanarKernelIdentification_faithful_of_windings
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
              hmsosPulledBackPeriodicRadiusKernel β ψ A o r S (hβ₀.trans hβ) ∧
            ∀ s : HmsosRadiusTruncatedStateSpace ψ
                (hmsosPlanarTriangleProjection (n k) (Θ₁ k) (Θ₂ k) o) r,
              HmsosObservationSheet ψ s.val A S := by
  obtain ⟨K, hK, _, hslope⟩ := hmsosWindings_eventually_mem_compactPositiveSlopes hθ₁ hθ₂
  obtain ⟨β₀, hβ₀, hpos, h⟩ := hkernel
  refine ⟨β₀, hβ₀, hpos, fun r n Θ₁ Θ₂ hw => ?_⟩
  obtain ⟨n₀, h₀⟩ := h K hK r
  filter_upwards [hw.1.eventually_ge_atTop (max n₀ (2*r+1)), hslope n Θ₁ Θ₂ hw] with k hk hs
  intro β hβ ψ o A hA
  obtain ⟨S, hinj, hlift, hprob, heq⟩ :=
    h₀ (n k) (Θ₁ k) (Θ₂ k) ((le_max_left _ _).trans hk) hs β hβ ψ o A hA
  have hn : 2 * (r : ℤ) < (n k : ℕ) := by
    have hh := (le_max_right n₀ (2*r+1)).trans hk
    omega
  refine ⟨S, hprob, heq, fun s => ?_⟩
  apply hmsosObservationSheet_of_planarKernel_eq β ψ A o r S (hβ₀.trans hβ)
    (fun v hv => honeycomb.ball_mono (by exact_mod_cast Nat.div_le_self r 2) (hA v hv))
    (hmsosPlanarTriangleProjection_injOn_ball (n k) (Θ₁ k) (Θ₂ k) o r hn) hinj heq s
  exact hlift s

end
end TiltedIsing.Impl.Transfer
end
