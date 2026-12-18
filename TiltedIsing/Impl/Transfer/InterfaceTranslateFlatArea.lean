-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceTranslateWitnessOfFatness
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetLayers
import TiltedIsing.Impl.Lozenge.GeometryPeriodicProximity
import TiltedIsing.Impl.Lozenge.GeometryPeriodicTiles

/-! # Translation of periodic fundamental domains -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris TiltedIsing.Impl.RG
open MeasureTheory
open scoped Classical
noncomputable section

/-- An ambient translation of the orthonormal period cell is again a fundamental domain. -/
theorem interfacePeriodDomain_translate_fundamental {n a b : ℕ+} (d : GeometryPlane) :
    IsAddFundamentalDomain (orthonormalPeriodLattice n a b)
      ((fun x => x + d) '' orthonormalPeriodDomain n a b) volume := by
  let e : GeometryPlane ≃ GeometryPlane := Equiv.addRight d
  have hq : QuasiMeasurePreserving e.symm volume volume := by
    simpa [e] using (measurePreserving_add_right (volume : Measure GeometryPlane) (-d)).quasiMeasurePreserving
  apply (orthonormalPeriodDomain_fundamentalDomain n a b).image_of_equiv e hq (Equiv.refl _)
  intro g x
  change (g.1 + x) + d = g.1 + (x + d)
  abel

/-- A measurable periodic set has the same area in a translated period cell. -/
theorem interfacePeriodicMeasure_domain_translate {n a b : ℕ+} (d : GeometryPlane)
    (A : Set GeometryPlane) (hA : MeasurableSet A)
    (hinv : ∀ g : orthonormalPeriodLattice n a b, (fun x : GeometryPlane => g +ᵥ x) ⁻¹' A = A) :
    volume (A ∩ ((fun x => x + d) '' orthonormalPeriodDomain n a b)) =
      volume (A ∩ orthonormalPeriodDomain n a b) := by
  exact ((orthonormalPeriodDomain_fundamentalDomain n a b).measure_set_eq
    (interfacePeriodDomain_translate_fundamental d) hA hinv).symm

/-- Translating a measurable periodic set preserves its measure in the period cell. -/
theorem interfacePeriodicMeasure_translate {n a b : ℕ+} (d : GeometryPlane)
    (A : Set GeometryPlane) (hA : MeasurableSet A)
    (hinv : ∀ g : orthonormalPeriodLattice n a b, (fun x : GeometryPlane => g +ᵥ x) ⁻¹' A = A) :
    volume (orthonormalPeriodDomain n a b ∩ ((fun x => x + d) '' A)) =
      volume (orthonormalPeriodDomain n a b ∩ A) := by
  let F := orthonormalPeriodDomain n a b
  have hpre : (fun x : GeometryPlane => x + d) ⁻¹' (F ∩ ((fun x => x + d) '' A)) =
      A ∩ ((fun x : GeometryPlane => x + -d) '' F) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_image]
    constructor
    · rintro ⟨hx, y, hy, he⟩
      have hxy : y = x := add_right_cancel he
      subst y
      exact ⟨hy, x + d, hx, by simp⟩
    · rintro ⟨hx, y, hy, he⟩
      have he' : x + d = y := by rw [← he]; simp
      exact ⟨he' ▸ hy, x, hx, rfl⟩
  calc
    volume (F ∩ ((fun x => x + d) '' A)) =
        volume ((fun x : GeometryPlane => x + d) ⁻¹' (F ∩ ((fun x => x + d) '' A))) :=
          (measure_preimage_add_right volume d _).symm
    _ = volume (A ∩ ((fun x : GeometryPlane => x + -d) '' F)) := congrArg volume hpre
    _ = volume (A ∩ F) := interfacePeriodicMeasure_domain_translate (-d) A hA hinv
    _ = volume (F ∩ A) := by rw [Set.inter_comm]

/-- Quotient-area translation invariance for sets whose orthonormal lift is measurable. -/
theorem interfaceFlatTorusArea_translate_of_measurableLift {n a b : ℕ+}
    (z : DiagonalPoint) (W : Set (FlatDiagonalTorus n a b))
    (hW : MeasurableSet (orthonormalTorusLift n a b W)) :
    flatTorusArea n a b ((fun x => x + flatTorusProjection n a b z) '' W) =
      flatTorusArea n a b W := by
  let d := diagonalEuclideanEquiv z
  let e : GeometryPlane ≃ GeometryPlane := Equiv.addRight d
  let f : FlatDiagonalTorus n a b ≃ FlatDiagonalTorus n a b :=
    Equiv.addRight (flatTorusProjection n a b z)
  have hproj (x : GeometryPlane) : orthonormalTorusProjection n a b (e x) =
      f (orthonormalTorusProjection n a b x) := by
    change (orthonormalTorusEquiv n a b).symm (QuotientAddGroup.mk (x + d)) = _
    rw [QuotientAddGroup.mk_add, map_add]
    rw [show (orthonormalTorusEquiv n a b).symm (QuotientAddGroup.mk d) =
      flatTorusProjection n a b z by
        change orthonormalTorusProjection n a b (diagonalEuclideanEquiv z) = _
        exact orthonormalTorusProjection_diagonalEuclidean n a b z]
    rfl
  have hlift : orthonormalTorusLift n a b (f '' W) = e '' orthonormalTorusLift n a b W := by
    ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [orthonormalTorusLift_eq_preimage]
    change orthonormalTorusProjection n a b (e x) ∈ f '' W ↔ e x ∈ e '' orthonormalTorusLift n a b W
    rw [hproj, f.injective.mem_set_image, e.injective.mem_set_image]
    rw [orthonormalTorusLift_eq_preimage]
    rfl
  have hinv : ∀ g : orthonormalPeriodLattice n a b,
      (fun x : GeometryPlane => g +ᵥ x) ⁻¹' orthonormalTorusLift n a b W =
        orthonormalTorusLift n a b W := by
    intro g
    rw [orthonormalTorusLift_eq_preimage]
    ext x
    change orthonormalTorusProjection n a b (g.1 + x) ∈ W ↔ orthonormalTorusProjection n a b x ∈ W
    have hg : (QuotientAddGroup.mk g.1 : GeometryPlane ⧸ orthonormalPeriodLattice n a b) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr g.2
    simp [orthonormalTorusProjection, QuotientAddGroup.mk_add, hg]
  rw [flatTorusArea_eq_orthonormalDomain, flatTorusArea_eq_orthonormalDomain]
  change diagonalAreaFactor * volume (orthonormalPeriodDomain n a b ∩ orthonormalTorusLift n a b (f '' W)) = _
  rw [hlift]
  exact congrArg (fun x : ENNReal => diagonalAreaFactor * x)
    (interfacePeriodicMeasure_translate d (orthonormalTorusLift n a b W) hW hinv)

/-- A fat region with measurable lift remains fat after any torus translation. -/
theorem interfaceFatTorus_translate_of_measurableLift {n a b : ℕ+}
    (z : DiagonalPoint) (W : Set (FlatDiagonalTorus n a b)) (ε r : {x : ℝ // 0 < x})
    (hWmeas : MeasurableSet (orthonormalTorusLift n a b W))
    (hfat : IsFatTorus n a b W ε r) :
    IsFatTorus n a b ((fun x => x + flatTorusProjection n a b z) '' W) ε r := by
  obtain ⟨F, E, hW, ⟨centers, hF⟩, hbound⟩ := hfat
  have hFW : F ⊆ W := by rw [hW]; exact Set.subset_union_left
  have hdiffE : W \ F ⊆ E := by
    intro x hx
    have hw : x ∈ F ∪ E := hW ▸ hx.1
    exact hw.resolve_left hx.2
  have hFopen : IsOpen F := by
    rw [hF]
    unfold flatTorusBallUnion
    exact isOpen_iUnion (fun c => isOpen_iUnion (fun _ => isOpen_flatTorusBall n a b c r.1))
  have hFmeas : MeasurableSet (orthonormalTorusLift n a b F) := by
    rw [orthonormalTorusLift_eq_preimage]
    exact (hFopen.preimage (continuous_orthonormalTorusProjection n a b)).measurableSet
  have hdiffmeas : MeasurableSet (orthonormalTorusLift n a b (W \ F)) := by
    rw [orthonormalTorusLift_eq_preimage, Set.preimage_diff]
    rw [orthonormalTorusLift_eq_preimage] at hWmeas hFmeas
    exact hWmeas.diff hFmeas
  let shift : FlatDiagonalTorus n a b → FlatDiagonalTorus n a b := fun x => x + flatTorusProjection n a b z
  have hballs : flatTorusBallUnion n a b (shift '' centers) r.1 = shift '' flatTorusBallUnion n a b centers r.1 := by
    ext x
    simp only [flatTorusBallUnion, Set.mem_iUnion, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, hx⟩
      have hball : flatTorusBall n a b (shift c) r.1 = shift '' flatTorusBall n a b c r.1 := by
        -- The flat ball is a metric ball for the translation-invariant quotient metric.
        rw [flatTorusBall_eq_dist, flatTorusBall_eq_dist]
        ext y
        simp only [Metric.mem_ball, Set.mem_image]
        constructor
        · intro hy
          refine ⟨y - flatTorusProjection n a b z, ?_, by simp [shift]⟩
          simpa [flatTorusDist, shift, map_sub, map_add, dist_sub_right, dist_add_right] using hy
        · rintro ⟨y, hy, rfl⟩
          simpa [flatTorusDist, shift, map_add, dist_add_right] using hy
      rw [hball] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, ⟨c, hc, hy⟩, rfl⟩
    · rintro ⟨y, ⟨c, hc, hy⟩, rfl⟩
      refine ⟨_, ⟨c, hc, rfl⟩, ?_⟩
      rw [flatTorusBall_eq_dist] at hy ⊢
      simpa [flatTorusDist, shift, map_add, dist_add_right] using hy
  refine ⟨shift '' F, shift '' (W \ F), ?_, ⟨shift '' centers, ?_⟩, ?_⟩
  · have hset : W = F ∪ (W \ F) := by ext x; constructor <;> intro hx <;> simp_all
    change shift '' W = shift '' F ∪ shift '' (W \ F)
    calc
      shift '' W = shift '' (F ∪ (W \ F)) := congrArg (fun A => shift '' A) hset
      _ = shift '' F ∪ shift '' (W \ F) := Set.image_union _ _ _
  · rw [hF, hballs]
  · rw [show shift = (fun x => x + flatTorusProjection n a b z) from rfl,
      interfaceFlatTorusArea_translate_of_measurableLift z (W \ F) hdiffmeas,
      interfaceFlatTorusArea_translate_of_measurableLift z W hWmeas]
    exact (flatTorusArea_mono n a b hdiffE).trans hbound

/-- The covered region of a finite periodic tile pattern has a measurable lift. -/
theorem interfaceWitnessCoveredRegion_measurableLift {n a b : ℕ+}
    (W : Finset (PeriodicTile n a b)) :
    MeasurableSet (orthonormalTorusLift n a b
      (torusCoveredRegion n a b (periodicTilePattern n a b W : Set _))) := by
  classical
  letI : DecidableEq (QuotientHexVertex (diagonalLattice n a b)) := Classical.decEq _
  have hadj : ∀ e ∈ periodicTilePattern n a b W, e ∈ (honeycombTorus n a b).edgeSet := by
    intro e he
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp he
    change (honeycombTorus n a b).Adj q.1 (quotientNeighbor (diagonalLattice n a b) q.1 q.2)
    exact ⟨q.2, rfl⟩
  rw [torusCoveredRegion_eq_supportRegion n a b _ hadj, periodicTilePattern_support]
  let S := periodicCoveredSupportRegion n a b (periodicPatternSupport n a b W)
  have hk : IsCompact (orthonormalTorusEquiv n a b '' S) :=
    (isCompact_periodicCoveredSupportRegion n a b _).image (continuous_orthonormalTorusEquiv n a b)
  have he : orthonormalTorusLift n a b S =
      (QuotientAddGroup.mk : GeometryPlane → GeometryPlane ⧸ orthonormalPeriodLattice n a b) ⁻¹'
        (orthonormalTorusEquiv n a b '' S) := by
    rw [orthonormalTorusLift_eq_preimage]
    ext x
    change (orthonormalTorusEquiv n a b).symm (QuotientAddGroup.mk x) ∈ S ↔
      QuotientAddGroup.mk x ∈ orthonormalTorusEquiv n a b '' S
    constructor
    · intro hx
      exact ⟨_, hx, (orthonormalTorusEquiv n a b).apply_symm_apply _⟩
    · rintro ⟨y, hy, he⟩
      have hy' : (orthonormalTorusEquiv n a b).symm (QuotientAddGroup.mk x) = y := by
        rw [← he, (orthonormalTorusEquiv n a b).symm_apply_apply]
      simpa only [hy'] using hy
  change MeasurableSet (orthonormalTorusLift n a b S)
  rw [he]
  exact (hk.isClosed.preimage continuous_quotient_mk').measurableSet

/-- Fatness of a finite periodic tile pattern is preserved by translation. -/
theorem interfaceWitnessFatness_translate {n a b : ℕ+}
    (z : HexCoord) (W : Finset (PeriodicTile n a b)) (ε r : {x : ℝ // 0 < x})
    (hfat : IsFatTorusPattern n a b (periodicTilePattern n a b W : Set _) ε r) :
    IsFatTorusPattern n a b
      (periodicTilePattern n a b (periodicTileFinsetShift n a b z W) : Set _) ε r := by
  let t : HexCoord := (z.2 - z.1, -z.1)
  have ht : sortingTranslation t = z := by
    dsimp [t, sortingTranslation]
    ext <;> simp <;> ring
  have hp : canonicalPatternTranslation t W = periodicTileFinsetShift n a b z W := by
    ext x
    simp [canonicalPatternTranslation, canonicalTileTranslation, periodicTileFinsetShift,
      periodicTileShift, quotientHexShift, ht, Finset.map_eq_image]
  have hr := canonicalCoveredRegion_translation t W
  rw [hp] at hr
  unfold IsFatTorusPattern at hfat ⊢
  rw [hr, ht]
  exact interfaceFatTorus_translate_of_measurableLift (realHex z) _ ε r
    (interfaceWitnessCoveredRegion_measurableLift W) hfat

end
end TiltedIsing.Impl.Transfer
