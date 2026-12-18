-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SosRgTemperatureCoefficients
public import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicHistoryTranslation
import TiltedIsing.Impl.RG.HmsosRgCovariance
import TiltedIsing.Impl.RG.CanonicalCovariance
import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalSectorExtension
import TiltedIsing.Impl.Transfer.SosPhysicalPeriodicEnlargementShift
import Mathlib.Tactic

/-! # Spatial covariance of the native SOS torus coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Sos Tetris Interface Transfer
open scoped Classical ENNReal

/-- Move the actual periodic history and all the retained component
patterns under the same spatial translation. This preserves the three
history sums, even when a component crosses the period seam. -/
theorem sosRgPeriodicParts_translation
    {n a b : ℕ+} {β : ℝ} {φ : PeriodicTorusSurface n a b}
    {hφ : IsMonotoneSurface φ.1}
    (B : SosEnlargedCoefficientScales n a b β) (v : Cube) (P : Finset (PeriodicTile n a b)) :
    let ψ := sosLocalitySurfaceShift v φ
    let hψ := sosLocalitySurfaceShift_monotone v φ hφ
    let Q := P.image (sosPeriodicTileTranslate n a b (-diagProj v))
    (sosEnlargedCoefficients (φ := ψ) (hφ := hψ) B Q,
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) B Q,
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) B Q) =
    (sosEnlargedCoefficients (φ := φ) (hφ := hφ) B P,
      sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B P,
      sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B P) := by
  classical
  intro ψ hψ Q
  let t := sosPeriodicTileTranslate n a b (-diagProj v)
  let shift := sosLocalityHistoryShiftEquiv (φ := φ) (hφ := hφ) v
  have hinc (h : twoStepHistory n a b φ hφ) :
      sosEnlargedSummandIncluded B (shift h) Q ↔ sosEnlargedSummandIncluded B h P := by
    let e := (sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv
    let mem_inter := @Finset.mem_inter (PeriodicTile n a b) (sosEnlargedTileDecidableEq n a b)
    let g : sosEnlargedOverlapGraph B h ≃g sosEnlargedOverlapGraph B (shift h) := {
      toEquiv := e
      map_rel_iff' := by
        intro C D
        simp only [sosEnlargedOverlapGraph]
        refine and_congr e.injective.ne_iff ?_
        have hC : sosEnlargedComponentPattern B (shift h) (e C) =
            (sosEnlargedComponentPattern B h C).image t := sosPeriodicEnlargedPattern_shift B v h C
        have hD : sosEnlargedComponentPattern B (shift h) (e D) =
            (sosEnlargedComponentPattern B h D).image t := sosPeriodicEnlargedPattern_shift B v h D
        constructor
        · rintro ⟨x, hx⟩
          obtain ⟨hxp, hxq⟩ := mem_inter.mp hx
          have hp' : x ∈ (sosEnlargedComponentPattern B h C).image t := hC ▸ hxp
          have hq' : x ∈ (sosEnlargedComponentPattern B h D).image t := hD ▸ hxq
          obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hp'
          obtain ⟨q, hq, he'⟩ := Finset.mem_image.mp hq'
          exact ⟨p, mem_inter.mpr ⟨hp, (t.injective (he.trans he'.symm)).symm ▸ hq⟩⟩
        · rintro ⟨p, hp⟩
          obtain ⟨hpc, hpd⟩ := mem_inter.mp hp
          have hp' : t p ∈ (sosEnlargedComponentPattern B h C).image t :=
            Finset.mem_image.mpr ⟨p, hpc, rfl⟩
          have hq' : t p ∈ (sosEnlargedComponentPattern B h D).image t :=
            Finset.mem_image.mpr ⟨p, hpd, rfl⟩
          exact ⟨t p, mem_inter.mpr ⟨hC.symm ▸ hp', hD.symm ▸ hq'⟩⟩ }
    have hconnected : SosEnlargedGraphConnected (sosEnlargedOverlapGraph B (shift h)) ↔
        SosEnlargedGraphConnected (sosEnlargedOverlapGraph B h) :=
      and_congr (Equiv.nonempty_congr e.symm) g.connected_iff.symm
    have hunion : sosEnlargedHistoryUnion B (shift h) = t '' sosEnlargedHistoryUnion B h := by
      ext z
      constructor
      · intro hz
        obtain ⟨C', hC'⟩ := Set.mem_iUnion.mp hz
        obtain ⟨C, rfl⟩ := e.surjective C'
        change z ∈ sosEnlargedComponentPattern B (sosLocalityHistoryShift v h) (e C) at hC'
        rw [sosPeriodicEnlargedPattern_shift] at hC'
        simp only [Finset.mem_image] at hC'
        obtain ⟨u, hu, rfl⟩ := hC'
        exact ⟨u, Set.mem_iUnion.mpr ⟨C, hu⟩, rfl⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨C, hC⟩ := Set.mem_iUnion.mp hu
        apply Set.mem_iUnion.mpr
        refine ⟨e C, ?_⟩
        change t u ∈ sosEnlargedComponentPattern B (sosLocalityHistoryShift v h) (e C)
        rw [sosPeriodicEnlargedPattern_shift]
        simp only [Finset.mem_image]
        exact ⟨u, hC, rfl⟩
    unfold sosEnlargedSummandIncluded
    rw [hconnected, hunion, show (Q : Set _) = t '' (P : Set _) by simp only [Q, t, Finset.coe_image]]
    exact and_congr_right fun _ => (Set.image_injective.mpr t.injective).eq_iff
  have hthin (h : twoStepHistory n a b φ hφ) :
      sosEnlargedSummandIsThin β (shift h) Q ↔ sosEnlargedSummandIsThin β h P := by
    unfold sosEnlargedSummandIsThin sosEnlargedHighExcessFootprintSize
    rw [show Q.card = P.card from Finset.card_image_of_injective _ t.injective]
    let e := (sosLocalityHistoryShift_graphIso v h).connectedComponentEquiv
    have hsum := Fintype.sum_equiv e
      (fun C => if ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess h C then ((sosStackCoverComponentPeriodicTiles h C).card : ℝ) else 0)
      (fun C => if ((sosStackCoverComponentPeriodicTiles (shift h) C).card : ℝ) / Real.sqrt β ≤
        sosComponentTotalExcess (shift h) C then ((sosStackCoverComponentPeriodicTiles (shift h) C).card : ℝ) else 0)
      (fun C => by
        change _ = if ((sosStackCoverComponentPeriodicTiles (sosLocalityHistoryShift v h) (e C)).card : ℝ) /
          Real.sqrt β ≤ sosComponentTotalExcess (sosLocalityHistoryShift v h) (e C)
          then ((sosStackCoverComponentPeriodicTiles (sosLocalityHistoryShift v h) (e C)).card : ℝ) else 0
        rw [sosPeriodicBaseComponentTiles_shift, Finset.card_image_of_injective _ t.injective,
          sosPeriodicBaseComponentExcess_shift])
    exact Iff.of_eq (congrArg (fun s : ℝ => historyThinThreshold β * (P.card : ℝ) ≤ s) hsum.symm)
  have hweight (h : twoStepHistory n a b φ hφ) :
      (shift h).excess = h.excess := sosLocalityHistoryShift_excess v h
  apply Prod.ext
  · unfold sosEnlargedCoefficients
    rw [← shift.tsum_eq]
    apply tsum_congr
    intro h
    by_cases hi : sosEnlargedSummandIncluded B h P
    · have hj := (hinc h).2 hi
      unfold sosEnlargedSummandIncluded at hi hj
      simp only [hi, hj, hweight]
    · have hj : ¬ sosEnlargedSummandIncluded B (shift h) Q := fun h' => hi ((hinc h).1 h')
      unfold sosEnlargedSummandIncluded at hi hj
      simp only [hi, hj, ite_false]
  apply Prod.ext
  · unfold sosEnlargedThinCoefficient sosEnlargedCoefficientWeight
    rw [← shift.tsum_eq]
    exact tsum_congr fun h => by simp only [hinc, hthin, hweight]
  · unfold sosEnlargedFatCoefficient sosEnlargedCoefficientWeight
    rw [← shift.tsum_eq]
    exact tsum_congr fun h => by simp only [hinc, hthin, hweight]

private def shiftedTorusExtension {n a b : ℕ+} {P : Finset (PeriodicTile n a b)}
    (E : SosCanonicalTorusExtension P) (v : Cube) :
    SosCanonicalTorusExtension (P.image (sosPeriodicTileTranslate n a b (-diagProj v))) where
  reference := sosLocalitySurfaceShift v E.reference
  monotone := sosLocalitySurfaceShift_monotone v E.reference E.monotone
  in_reference := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨e, he, rfl⟩ := E.in_reference hq
    refine ⟨translatedEdge (-diagProj v) e, ?_, (sosPeriodicTileTranslate_project n a b _ _).symm⟩
    exact (latticeShiftReference_tiling v (planarHistory_reference E.reference E.monotone) e).mpr he

private theorem canonicalParts_zero_of_no_torusExtension
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {n a b : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n a b β) (P : Finset (PeriodicTile n a b))
    (hrealize : IsSmallSosCanonicalPattern K hK P → Nonempty (SosCanonicalPlanarExtension P) →
      Nonempty (SosCanonicalTorusExtension P))
    (h : ¬ Nonempty (SosCanonicalTorusExtension P)) :
    sosCanonicalCoefficients K hK B P = (0, 0, 0) := by
  by_cases hs : IsSmallSosCanonicalPattern K hK P
  · exact sosCanonicalCoefficients_small_unextendable K hK B P hs (fun he => h (hrealize hs he))
  · exact sosCanonicalCoefficients_large_unextendable K hK B P hs h

/-- Every sufficiently large diagonal torus has covariant native SOS
coefficient parts, including patterns with no containing reference. -/
theorem sosRgTemperatureTorusParts_translation (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) (β : ℝ) :
    ∃ N : ℕ, ∀ cutoff ≥ N, ∀ (T : RGTorusShape) (hT : T ∈ sosRgTemperatureTori K β cutoff)
      (P Q : RGTorusPattern T), rgTorusTranslationRelated T P Q →
      sosRgTemperatureTorusParts K hK β cutoff T hT P =
        sosRgTemperatureTorusParts K hK β cutoff T hT Q := by
  classical
  obtain ⟨N₁, hN₁⟩ := sosCanonicalPlanarExtension_sector_realization K hK
  obtain ⟨N₂, hN₂⟩ := sosCanonicalCoefficients_eq_periodic K hK β
  refine ⟨max N₁ N₂, ?_⟩
  rintro cutoff hcut T ⟨⟨n, a, b⟩, hp, rfl⟩ P Q hPQ
  let T := hmsosRgTorusShape n a b
  let hL : rgPeriodLattice T.basis = diagonalLattice n a b := hmsosRgPeriodBasis_lattice n a b
  obtain ⟨B⟩ := hp.2.2
  let p := hmsosRgPattern T n a b hL P.1
  let q := hmsosRgPattern T n a b hL Q.1
  have hn := hcut.trans ((le_max_right 1000 cutoff).trans hp.1)
  have hreal := hN₁ n a b ((le_max_left _ _).trans hn) hp.2.1
  have hperiodic := hN₂ n a b ((le_max_right _ _).trans hn) hp.2.1 B
  obtain ⟨u, hq⟩ := hmsosRgPattern_translation T n a b hL P Q hPQ
  let t := sortingTranslation u
  let v : Cube := (-t.1, -t.2, 0)
  have hv : -diagProj v = t := by ext <;> simp [diagProj, v]
  have hv' : -diagProj (-v) = -t := by ext <;> simp [diagProj, v]
  have hq' : q = p.image (sosPeriodicTileTranslate n a b (-diagProj v)) := by
    change hmsosRgPattern T n a b hL Q.1 = _
    rw [hq, canonicalPatternTranslation, Equiv.finsetCongr_apply, Finset.map_eq_image, hv]
    rfl
  rw [sosRgTemperatureTorusParts_diagonal K hK β cutoff (n,a,b) hp B P,
    sosRgTemperatureTorusParts_diagonal K hK β cutoff (n,a,b) hp B Q]
  change sosCanonicalCoefficients K hK B p = sosCanonicalCoefficients K hK B q
  by_cases he : Nonempty (SosCanonicalTorusExtension p)
  · obtain ⟨E⟩ := he
    let E' := shiftedTorusExtension E v
    have hpco := hperiodic E.reference E.monotone p E.in_reference
      (hmsosRgPattern_connected T n a b hL P)
    have hqco := hperiodic E'.reference E'.monotone q (hq'.symm ▸ E'.in_reference)
      (hmsosRgPattern_connected T n a b hL Q)
    rw [hpco, hqco, hq']
    exact (sosRgPeriodicParts_translation (hφ := E.monotone) B v p).symm
  · have hnotq : ¬ Nonempty (SosCanonicalTorusExtension q) := by
      rintro ⟨E⟩
      have heq : q.image (sosPeriodicTileTranslate n a b (-diagProj (-v))) = p := by
        rw [hq', Finset.image_image, hv, hv']
        have hcomp : (sosPeriodicTileTranslate n a b (-t) : _ → _) ∘
            sosPeriodicTileTranslate n a b t = id := by
          funext z
          rcases z with ⟨⟨x, c⟩, o⟩
          simp [sosPeriodicTileTranslate, sosQuotientTriangleTranslate, add_assoc]
        rw [hcomp, Finset.image_id]
      exact he ⟨heq ▸ shiftedTorusExtension E (-v)⟩
    rw [canonicalParts_zero_of_no_torusExtension K hK B p (hreal p) he,
      canonicalParts_zero_of_no_torusExtension K hK B q (hreal q) hnotq]

end TiltedIsing.Impl.RG
