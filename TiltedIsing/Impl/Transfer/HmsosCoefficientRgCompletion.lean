-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgMatching
public import TiltedIsing.Impl.Transfer.HmsosCoefficientRgParameter
public import TiltedIsing.Impl.RG.CanonicalCompletionBounds

/-! # RG completion on the physical exact sector

§4.1.1 [`sec:canonical-extension`]; Theorem 5.1 [`thm:coefficient-rg`], and §6.2.3 [`sec:hmsos-rooting`]. Both completions
enumerate the same finite collections, with the same activity per pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.RG TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical BigOperators
noncomputable section

variable {T : RGTorusShape} {n Θ₁ Θ₂ : ℕ+}
variable (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)

local instance coefficientRgCompletionVertexFinite : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
local instance coefficientRgCompletionTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _
local instance coefficientRgCompletionVertexFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  Fintype.ofFinite _

/-- Every connected physical subpattern of the reference has a unique
connected RG subpattern, using exactly the same labeled lozenges. -/
theorem coefficientRgPhysicalPattern_mem_iff (M : RGTorusPerfectEdgeMatching T)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) :
    P ∈ canonicalCompletionPatterns (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M) ↔
      ∃ Q : RGTorusPattern T, Q.1 ⊆ M.1 ∧ hmsosRgPattern T n Θ₁ Θ₂ hL Q.1 = P := by
  let f := hmsosRgTile T n Θ₁ Θ₂ hL
  rw [canonicalCompletionPatterns, ← coefficientRgPhysicalMatching_tiles n Θ₁ Θ₂ hL M,
    Finset.mem_filter, Finset.mem_powerset]
  constructor
  · rintro ⟨hP, hc⟩
    let E := M.1.filter (fun e => f e ∈ P)
    have hEM : E ⊆ M.1 := Finset.filter_subset _ _
    have hPE : hmsosRgPattern T n Θ₁ Θ₂ hL E = P := by
      rw [hmsosRgPattern]
      ext q
      constructor
      · intro hq
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq
        exact (Finset.mem_filter.mp he).2
      · intro hq
        have hq' := hP hq
        rw [hmsosRgPattern] at hq'
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hq'
        exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hq⟩, rfl⟩
    rw [← hPE, hmsosRgPattern_support] at hc
    rw [@Finset.coe_image _ _ (Classical.decEq _) _ _] at hc
    let g := rgQuotientVertexEquiv hL
    let mapBack : ((honeycombTorus n Θ₁ Θ₂).induce
        (g '' (rgTorusEdgeFamilySupport E : Set _))) →g
        ((quotientHoneycomb (rgPeriodLattice T.basis)).induce
          (rgTorusEdgeFamilySupport E : Set _)) :=
      { toFun := fun v => ⟨g.symm v.1, by
          obtain ⟨u, hu, he⟩ := v.2
          rw [← he, g.symm_apply_apply]
          exact hu⟩
        map_rel' := by
          intro v w hw
          obtain ⟨i, hi⟩ := hw
          refine ⟨i, g.injective ?_⟩
          change g (g.symm w.1) = g (quotientNeighbor _ (g.symm v.1) i)
          rw [rgQuotientVertexEquiv_neighbor, g.apply_symm_apply, g.apply_symm_apply]
          exact hi }
    have hconn := hc.map mapBack (by
      intro v
      refine ⟨⟨g v.1, ⟨v.1, v.2, rfl⟩⟩, ?_⟩
      exact Subtype.ext (g.symm_apply_apply v.1))
    have hne : E.Nonempty := by
      obtain ⟨v⟩ := hconn.nonempty
      obtain ⟨e, he, _⟩ := Finset.mem_biUnion.mp v.2
      exact ⟨e, he⟩
    exact ⟨⟨E, hne, fun e he f hf hne => M.2.1 e (hEM he) f (hEM hf) hne, hconn⟩,
      hEM, hPE⟩
  · rintro ⟨Q, hQ, rfl⟩
    refine ⟨?_, hmsosRgPattern_connected _ _ _ _ hL Q⟩
    rw [hmsosRgPattern, hmsosRgPattern]
    exact Finset.image_subset_image hQ

private theorem coefficientRgPhysicalCollections_image (M : RGTorusPerfectEdgeMatching T) :
    ((Finset.univ : Finset (Finset (RGTorusPattern T))).filter (IsAllowedRGFamily M.1)).image
        (fun C => C.image (fun P => hmsosRgPattern T n Θ₁ Θ₂ hL P.1)) =
      canonicalCompletionCollections (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M) := by
  let f := fun P : RGTorusPattern T => hmsosRgPattern T n Θ₁ Θ₂ hL P.1
  have hi : Function.Injective f := fun P Q h =>
    Subtype.ext (hmsosRgPattern_injective _ _ _ _ hL h)
  have hdisj (P Q : RGTorusPattern T) :
      Disjoint (periodicPatternSupport n Θ₁ Θ₂ (f P))
        (periodicPatternSupport n Θ₁ Θ₂ (f Q)) ↔
      Disjoint (rgTorusPatternSupport P) (rgTorusPatternSupport Q) := by
    dsimp only [f]
    rw [hmsosRgPattern_support, hmsosRgPattern_support]
    simpa only [← Finset.disjoint_coe, Finset.coe_image, rgTorusPatternSupport] using
      (Set.disjoint_image_iff (rgQuotientVertexEquiv hL).injective
        (s := (rgTorusPatternSupport P : Set _)) (t := (rgTorusPatternSupport Q : Set _)))
  ext F
  rw [canonicalCompletionCollections, Finset.mem_filter, Finset.mem_powerset]
  constructor
  · intro hF
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hF
    have hh := (Finset.mem_filter.mp hC).2
    refine ⟨?_, ?_⟩
    · intro P hP
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      exact (coefficientRgPhysicalPattern_mem_iff hL M _).mpr ⟨Q, (hh Q hQ).1, rfl⟩
    · intro P hP R hR hne
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
      exact (hdisj Q S).mpr ((hh Q hQ).2 S hS (fun h => hne (congrArg f h)))
  · rintro ⟨hF, hd⟩
    let C := (Finset.univ : Finset (RGTorusPattern T)).filter (fun Q => f Q ∈ F)
    refine Finset.mem_image.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · intro Q hQ
      have hQF := (Finset.mem_filter.mp hQ).2
      obtain ⟨R, hR, he⟩ := (coefficientRgPhysicalPattern_mem_iff hL M _).mp (hF hQF)
      refine ⟨hi he ▸ hR, ?_⟩
      intro S hS hne
      exact (hdisj Q S).mp (hd hQF (Finset.mem_filter.mp hS).2 (fun h => hne (hi h)))
    · ext P
      constructor
      · intro hP
        obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
        exact (Finset.mem_filter.mp hQ).2
      · intro hP
        obtain ⟨Q, hQ, he⟩ := (coefficientRgPhysicalPattern_mem_iff hL M _).mp (hF hP)
        exact Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by change hmsosRgPattern T n Θ₁ Θ₂ hL Q.1 ∈ F; rwa [he]⟩, he⟩

/-- The generic completion sum is the same sum as the physical canonical
completion, when every contributing canonical coefficient is finite. -/
theorem coefficientRgCompletion_eq_canonical_of_finite
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (β : ℝ)
    (hR : 2 ≤ historyRadius β) (M : RGTorusPerfectEdgeMatching T)
    (hfin : ∀ P ∈ canonicalCompletionPatterns (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M),
      (canonicalCoefficients K hK β hR P).1 ≠ ⊤) :
    rgTorusPatternCompletion
      (fun P => (hmsosRgRealParts K hK β hR T n Θ₁ Θ₂ hL P).1) M.1 =
      (canonicalCompletion K hK β hR (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M)).toReal := by
  let f := fun P : RGTorusPattern T => hmsosRgPattern T n Θ₁ Θ₂ hL P.1
  have hi : Function.Injective f := fun P Q h =>
    Subtype.ext (hmsosRgPattern_injective _ _ _ _ hL h)
  unfold canonicalCompletion
  rw [ENNReal.toReal_sum]
  · rw [← coefficientRgPhysicalCollections_image hL M, Finset.sum_image (fun _ _ _ _ h =>
      Finset.image_injective hi h)]
    unfold rgTorusPatternCompletion
    apply Finset.sum_congr rfl
    intro C hC
    rw [ENNReal.toReal_prod, Finset.prod_image (fun _ _ _ _ h => hi h)]
    rfl
  · intro F hF
    apply ENNReal.prod_ne_top
    intro P hP
    apply hfin P
    have hh : F ⊆ canonicalCompletionPatterns (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M) := by
      unfold canonicalCompletionCollections at hF
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hF).1
    exact hh hP

private theorem realParts_congr_temperature
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {a b : ℝ} (hab : a = b) (ha : 2 ≤ historyRadius a) (hb : 2 ≤ historyRadius b)
    (P : RGTorusPattern T) :
    hmsosRgRealParts K hK a ha T n Θ₁ Θ₂ hL P =
      hmsosRgRealParts K hK b hb T n Θ₁ Θ₂ hL P := by
  subst b
  rfl

/-- At a torus of the verified HMSOS family, the RG completion evaluated
on the volume-selected matching is exactly its complete-fiber partition. -/
theorem hmsosCoefficientRgCompletion_eq_physical
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) {β : ℝ}
    (hβ : β ∈ (hmsosRgAdmissible K hK).betaRange)
    (T : RGTorusShape) (hT : T ∈ hmsosRgTori K)
    (ξ : Unit)
    (M : let p := hmsosRgShapePeriods T hT
      RootingVolumeTorusTiling p.1 p.2.1 p.2.2) :
    let p := hmsosRgShapePeriods T hT
    let e := coefficientRgPhysicalSectorEquiv p.1 p.2.1 p.2.2
      (hmsosRgShapePeriods_lattice T hT)
    rgTorusPatternCompletion ((hmsosRgAdmissible K hK).torusCoefficient β ξ T hT)
      (e M).1.1 = physicalHmsosCompleteFiberPartition β M := by
  dsimp only
  let D := hmsosRgVerifiedCore K hK
  let p := hmsosRgShapePeriods T hT
  let hL := hmsosRgShapePeriods_lattice T hT
  let e := coefficientRgPhysicalSectorEquiv p.1 p.2.1 p.2.2 hL
  have hβD : D.betaThreshold ≤ β := hβ
  have hR := D.radiusTwo β hβD
  obtain ⟨hn, hslope⟩ := (hmsosRgShapePeriods_spec T hT).1
  have hMe : coefficientRgPhysicalMatchingEquiv p.1 p.2.1 p.2.2 hL (e M).1 = M.1 :=
    (coefficientRgPhysicalMatchingEquiv p.1 p.2.1 p.2.2 hL).apply_symm_apply M.1
  have hf (P : Finset (PeriodicTile p.1 p.2.1 p.2.2))
      (hP : P ∈ canonicalCompletionPatterns M.1) :
      (canonicalCoefficients K hK β hR P).1 ≠ ⊤ := by
    rw [← hMe] at hP
    obtain ⟨Q, _, rfl⟩ := (coefficientRgPhysicalPattern_mem_iff hL (e M).1 P).mp hP
    exact ((D.positive β hβD).torus T p.1 p.2.1 p.2.2 hn hL).1 Q |>.1
  have hcoeff (P : RGTorusPattern T) :
      (hmsosRgAdmissible K hK).torusCoefficient β ξ T hT P =
        (hmsosRgRealParts K hK β hR T p.1 p.2.1 p.2.2 hL P).1 := by
    change (hmsosRgRealParts K hK (max D.betaThreshold β) _ T p.1 p.2.1 p.2.2 hL P).1 = _
    exact congrArg Prod.fst (realParts_congr_temperature hL K hK (max_eq_right hβD) _ _ P)
  change rgTorusPatternCompletion ((hmsosRgAdmissible K hK).torusCoefficient β ξ T hT)
    (e M).1.1 = _
  rw [funext hcoeff]
  rw [coefficientRgCompletion_eq_canonical_of_finite hL K hK β hR (e M).1
    (fun P hP => hf P (hMe ▸ hP)), hMe, ← physicalHmsosCompleteFiberPartition_eq_rgFactor
      K hK hn hslope β hR ((hmsosRgAdmissible K hK).beta_positive β hβ) M,
    ENNReal.toReal_ofReal (physicalHmsosCompleteFiberPartition_pos β
      ((hmsosRgAdmissible K hK).beta_positive β hβ) M).le]

end
end TiltedIsing.Impl.Transfer
end
