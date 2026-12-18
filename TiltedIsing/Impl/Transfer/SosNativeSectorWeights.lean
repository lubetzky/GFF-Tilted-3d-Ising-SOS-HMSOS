-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosCoefficientRgObligations
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgCompletion
import TiltedIsing.Impl.Transfer.HmsosCoefficientRgPeriods
import TiltedIsing.Impl.Transfer.SosPhysicalPlanarHistoryPalmAveraging
import TiltedIsing.Impl.Sos.CanonicalFermionsCompletion
import TiltedIsing.Impl.Sos.SosMixedEnvelopesLocalityProof

/-! # Native SOS completion on the prescribed sector -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Lozenge Sos Tetris Interface Transfer Filter
open scoped Classical BigOperators ENNReal

noncomputable section

private local instance sosSectorWeightFiniteVertices (T : RGTorusShape) :
    Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
private local instance sosSectorWeightDecidableTile (n a b : ℕ+) :
    DecidableEq (PeriodicTile n a b) := Classical.decEq _
private local instance sosSectorWeightFintypeVertices (n a b : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _

section Collections

variable {T : RGTorusShape} {n Θ₁ Θ₂ : ℕ+}
variable (hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)

private theorem sosSectorCollections_image (M : RGTorusPerfectEdgeMatching T) :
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
        have hQF : f Q ∈ F := by
          change hmsosRgPattern T n Θ₁ Θ₂ hL Q.1 ∈ F
          rwa [he]
        exact Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQF⟩, he⟩

private theorem sosRgCompletion_eq_canonical_of_finite
    (J : Set (ℝ × ℝ)) (hJ : CompactPositiveSlopes J) {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β) (M : RGTorusPerfectEdgeMatching T)
    (hfin : ∀ P, (sosCanonicalCoefficients J hJ B P).1 ≠ ⊤) :
    rgTorusPatternCompletion (fun P => (sosRGTorusParts J hJ B T hL P).1.toReal) M.1 =
      (sosCanonicalCompletion J hJ B (coefficientRgPhysicalMatchingEquiv n Θ₁ Θ₂ hL M)).toReal := by
  let f := fun P : RGTorusPattern T => hmsosRgPattern T n Θ₁ Θ₂ hL P.1
  have hi : Function.Injective f := fun P Q h =>
    Subtype.ext (hmsosRgPattern_injective _ _ _ _ hL h)
  unfold sosCanonicalCompletion
  rw [ENNReal.toReal_sum]
  · rw [← sosSectorCollections_image hL M, Finset.sum_image (fun _ _ _ _ h =>
      Finset.image_injective hi h)]
    unfold rgTorusPatternCompletion
    apply Finset.sum_congr rfl
    intro C _
    rw [ENNReal.toReal_prod, Finset.prod_image (fun _ _ _ _ h => hi h)]
    rfl
  · exact fun F _ => ENNReal.prod_ne_top fun P _ => hfin P

end Collections

private theorem sosTemperatureTorusParts_eq_native
    (J : Set (ℝ × ℝ)) (hJ : CompactPositiveSlopes J) (β : ℝ) (cutoff : ℕ)
    (T : RGTorusShape) (hT : T ∈ sosRgTemperatureTori J β cutoff)
    (n a b : ℕ+) (hn : T.scale = n) (hL : rgPeriodLattice T.basis = diagonalLattice n a b) :
    ∃ _hp : (n,a,b) ∈ sosRgTemperatureDiagonalTori J β cutoff,
      ∀ (B : SosEnlargedCoefficientScales n a b β) (P : RGTorusPattern T),
        sosRgTemperatureTorusParts J hJ β cutoff T hT P = sosRGTorusParts J hJ B T hL P := by
  obtain ⟨⟨m,c,d⟩, hp, rfl⟩ := hT
  change m = n at hn
  subst m
  obtain ⟨rfl,rfl⟩ := hmsosRgWindings_eq_of_lattice_eq n c d a b
    ((hmsosRgPeriodBasis_lattice n c d).symm.trans hL)
  exact ⟨hp, sosRgTemperatureTorusParts_diagonal J hJ β cutoff (n,c,d) hp⟩

/-- The native completion of each prescribed-sector matching is the weight
of its complete physical SOS fibre (§4.2 [`sec:sos-canonical`]).
The period threshold is chosen after temperature and before the torus,
the parameter in the slice, and the matching. -/
theorem sosNativeSectorWeight {K hK D} (hNative : SosNative K hK D) :
    ∀ᶠ β : ℝ in atTop, ∃ N : ℕ, ∀ n a b : ℕ+, N ≤ (n : ℕ) →
      ∀ (hd : (n,a,b) ∈ (D.slice β).diagonalTori) (ξ : ℝ × ℝ),
        let F := D.slice β
        let T := coefficientRgSelectedDiagonalTorus F n a b hd
        let hT := coefficientRgSelectedDiagonalTorus_mem F n a b hd
        let hL := coefficientRgSelectedDiagonalTorus_lattice F n a b hd
        ∀ M : RootingVolumeTorusTiling n a b,
          rgTorusPatternCompletion (F.torusCoefficient β ξ T hT)
            (coefficientRgPhysicalSectorEquiv n a b hL M).1.1 =
              physicalSosMatchingPartition β M := by
  let J := expandedSlopes K hK
  let hJ := expandedSlopes_positive K hK
  obtain ⟨C, β₀, _, hbounds⟩ := sosCanonicalCoefficients_envelopes
  have hcompletion := sosCanonicalFermions_completionIdentity_of_mixedEnvelopes
    sosMixedEnvelopes_statement_node J hJ
  filter_upwards [hNative.2.2, hcompletion, eventually_ge_atTop β₀] with β hn ⟨N,hN⟩ hβ
  obtain ⟨_, _, cutoff, ht, hc⟩ := hn
  refine ⟨N, ?_⟩
  intro n a b hn hd ξ F T hT hL M
  have hscale : T.scale = n := (Classical.choose_spec (F.contains_diagonal _ hd)).2.1
  obtain ⟨hp, hparts⟩ := sosTemperatureTorusParts_eq_native J hJ β cutoff T (ht ▸ hT)
    n a b hscale hL
  obtain ⟨B⟩ := hp.2.2
  let e := coefficientRgPhysicalSectorEquiv n a b hL
  have hcoeff : F.torusCoefficient β ξ T hT =
      fun P => (sosRGTorusParts J hJ B T hL P).1.toReal :=
    funext fun P => (hc ξ T hT P).trans (congrArg (fun p => p.1.toReal) (hparts B P))
  have hfin P : (sosCanonicalCoefficients J hJ B P).1 ≠ ⊤ :=
    ((hbounds β hβ J hJ n a b B P).1.trans_lt ENNReal.ofReal_lt_top).ne
  have hMe : coefficientRgPhysicalMatchingEquiv n a b hL (e M).1 = M.1 :=
    (coefficientRgPhysicalMatchingEquiv n a b hL).apply_symm_apply M.1
  have heq := (hN n a b hn hp.2.1 B).2 (sosPhysicalImageReference M)
    (sosPhysicalImageReference_monotone M)
  rw [sosPhysicalImageReference_descend] at heq
  rw [hcoeff, sosRgCompletion_eq_canonical_of_finite hL J hJ B (e M).1 hfin,
    hMe, heq, sosCompleteHistoryPartition_toReal]

end

end TiltedIsing.Impl.RG.Weak51

end
