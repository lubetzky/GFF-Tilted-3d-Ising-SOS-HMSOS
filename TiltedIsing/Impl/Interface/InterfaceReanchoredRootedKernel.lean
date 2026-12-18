-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceReanchoredBallKernel
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart
import TiltedIsing.Impl.Interface.InterfaceBallPattern

/-! # The physical restricted kernel on a finite rooted tiling patch

Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
* Fix the perturbation, then take sufficiently large inverse temperature.
* Fix the aspect lower bound and radius before choosing the common period threshold.
* The same planar window and observation set are used in both periods.
* The finite connected patch gives the reference orientations, including
 a margin of `historyRadius β + 9` around the window. A root defines
 the height origin in each physical lift.
* The enlargement used by both PMFs tests low cost at `interfaceHistoryBudget β = 2 * historyBudget β`
 (§4 [`sec:model-grassmann`]).
* The PMFs are the actual normalized restricted history laws. The code
 records complete groups as finite sets of expanded components and their
 atoms, with each atom read as a finite set of changed planar cubes.
* Equality is on this countable planar observation type after subtracting
 the chosen root height origin in each chart.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open scoped Classical ENNReal
noncomputable section

/-- The actual restricted PMFs agree on a finite common tiling patch with
the root used to reanchor the two volume lifts. -/
theorem interfaceRestrictedBallKernel_eq_of_rooted_patch
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (_hc : 0 < c) (_hc1 : c ≤ 1) (r : ℝ), 0 ≤ r →
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀), ∀ {n a b n' a' b' : ℕ+}
      (hlarge : n₀ ≤ (n : ℕ)) (hlarge' : n₀ ≤ (n' : ℕ))
      (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b'),
      c * (n : ℝ) ≤ a → c * (n : ℝ) ≤ b →
      c * (n' : ℝ) ≤ a' → c * (n' : ℝ) ≤ b' →
    ∀ (o : DiagonalPoint),
    let hn₃ := hn₀.trans hlarge
    let hn₃' := hn₀.trans hlarge'
    let φ := interfaceReferenceSurface M
    let ψ := interfaceReferenceSurface M'
    ∀ (S : Finset HexVertex) (root : ↥S),
      (honeycomb.induce (S : Set HexVertex)).Connected →
      (∀ v, periodDistance true (triangleCenter v) o ≤ r + historyRadius β + 9 → v ∈ S) →
      (∀ v ∈ S, (physicalMatchingEquiv n a b M.1).val v =
        (physicalMatchingEquiv n' a' b' M'.1).val v) →
    let height := matchingHeight (physicalMatchingEquiv n a b M.1) root.1.1 +
      diagonalTilingRootShift n a b M.1 M.2
    let height' := matchingHeight (physicalMatchingEquiv n' a' b' M'.1) root.1.1 +
      diagonalTilingRootShift n' a' b' M'.1 M'.2
    ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) o ≤ r / 2) →
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let T' := sosTriangleBall n' a' b' (flatTorusProjection n' a' b' o) r
    let W := interfacePerturbedWindowFaces φ T
    let W' := interfacePerturbedWindowFaces ψ T'
    let keep := interfacePerturbedRetainClosedContactInWindow U hn₃ M.1 M.2 φ T
    let keep' := interfacePerturbedRetainClosedContactInWindow U hn₃' M'.1 M'.2 ψ T'
    let E := interfaceWitnessEnlargement U β M
    let E' := interfaceWitnessEnlargement U β M'
    let vis := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b)
      (A₀.image (quotientHex (diagonalLattice n a b)))
    let vis' := interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b')
      (A₀.image (quotientHex (diagonalLattice n' a' b')))
    ∃ (ch : InterfaceHistoryChart n a b) (ch' : InterfaceHistoryChart n' a' b')
      (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
        U β hn₃ M.1 M.2 keep W ≠ ⊤)
      (hf' : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M')
        U β hn₃' M'.1 M'.2 keep' W' ≠ ⊤),
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height) ∘ interfaceChartObservationCode ch) =
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height') ∘ interfaceChartObservationCode ch') := by
  obtain ⟨β₀, compare⟩ := interfaceRestrictedBallKernel_eq_of_reanchored_common_ball U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r hr
  let K : ℤ := ⌈3 * r⌉ + 6
  let ω : ℤ := 8 * K
  let D : ℤ := 49 * K + 8
  let B₁ : ℝ := (4 * (ω : ℝ) + 16) / c
  let B₂ : ℝ := 6 * ((D : ℝ) + 8)
  let B₃ : ℝ := 6 * (r + historyRadius β + 10)
  let B₄ : ℝ := 3 * historyRadius β / interfaceCoverc
  let B : ℝ := max 3 (max B₁ (max B₂ (max B₃ B₄)))
  obtain ⟨n₀, hlarge₀⟩ := exists_nat_gt B
  have h3 : (3 : ℝ) < n₀ := (le_max_left _ _).trans_lt hlarge₀
  have hn₀ : 3 ≤ n₀ := by exact_mod_cast h3.le
  refine ⟨n₀, hn₀, ?_⟩
  intro n a b n' a' b' hlarge hlarge' M M' ha hb ha' hb' o hn₃ hn₃' φ ψ
    S root hS hcover hchoice height height' A₀ hA₀
  have small {m x y : ℕ+} (hm : n₀ ≤ (m : ℕ)) :
      4 * (ω : ℝ) + 16 < c * (m : ℝ) ∧ B₂ < (m : ℝ) ∧ B₃ < (m : ℝ) ∧
      historyRadius β ≤ interfaceCoverc * flatTorusSystole m x y := by
    have hm' : (n₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ht : B < (m : ℝ) := hlarge₀.trans_le hm'
    have h₁ : B₁ < (m : ℝ) := (le_max_left B₁ _).trans_lt ((le_max_right 3 _).trans_lt ht)
    have hmid := (le_max_right B₁ _).trans_lt ((le_max_right 3 _).trans_lt ht)
    have h₂ : B₂ < (m : ℝ) := (le_max_left B₂ _).trans_lt hmid
    have hlast := (le_max_right B₂ _).trans_lt hmid
    have h₃ : B₃ < (m : ℝ) := (le_max_left B₃ _).trans_lt hlast
    have h₄ : B₄ < (m : ℝ) := (le_max_right B₃ _).trans_lt hlast
    have hpos := interfaceCover_spec.2.1
    have hR : 3 * historyRadius β < (m : ℝ) * interfaceCoverc := (div_lt_iff₀ hpos).mp h₄
    have hl : historyRadius β ≤ interfaceCoverc * ((m : ℝ) / 3) := by
      rw [← mul_div_assoc, mul_comm interfaceCoverc]
      linarith
    exact ⟨by simpa only [mul_comm] using (div_lt_iff₀ hc).mp h₁, h₂, h₃,
      hl.trans (mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third m x y) hpos.le)⟩
  obtain ⟨hn, hnD, ht, hs⟩ := small (x := a) (y := b) hlarge
  obtain ⟨hn', hnD', ht', hs'⟩ := small (x := a') (y := b') hlarge'
  let J := height - height'
  have hshift : sosMixedLiftTranslation height - sosMixedLiftTranslation J =
      sosMixedLiftTranslation height' := by
    have hh : height - J = height' := sub_sub_cancel _ _
    exact congrArg sosMixedLiftTranslation hh
  rw [← hshift]
  refine compare β hβ hn₃ hn₃' M M' c hc hc1 ha hb ha' hb' o r hr hn hn' hnD hnD'
    ht ht' hs hs' J (sosMixedLiftTranslation height) (fun q h => ?_) A₀ hA₀
  exact interfaceReferenceFaces_agree_of_tiling_patch_after_shift M M' S hS root J hchoice
    (by dsimp only [J, height, height']; omega) q (hcover _ h)

/-- The actual restricted PMFs agree on a finite common tiling patch with
the root used to reanchor the two volume lifts. -/
theorem interfaceRestrictedBallKernel_eq_of_rooted_patch_withCharts
    {C₀ : ℕ} (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (c : ℝ) (hc : 0 < c) (hc1 : c ≤ 1) (r : ℝ), 0 ≤ r →
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀), ∀ {n a b n' a' b' : ℕ+}
      (hlarge : n₀ ≤ (n : ℕ)) (hlarge' : n₀ ≤ (n' : ℕ))
      (M : RootingVolumeTorusTiling n a b) (M' : RootingVolumeTorusTiling n' a' b'),
      ∀ (ha : c * (n : ℝ) ≤ a) (hb : c * (n : ℝ) ≤ b)
        (ha' : c * (n' : ℝ) ≤ a') (hb' : c * (n' : ℝ) ≤ b'),
    ∀ (o : DiagonalPoint),
    let hn₃ := hn₀.trans hlarge
    let hn₃' := hn₀.trans hlarge'
    let φ := interfaceReferenceSurface M
    let ψ := interfaceReferenceSurface M'
    ∀ (S : Finset HexVertex) (root : ↥S),
      (honeycomb.induce (S : Set HexVertex)).Connected →
      (∀ v, periodDistance true (triangleCenter v) o ≤ r + historyRadius β + 9 → v ∈ S) →
      (∀ v ∈ S, (physicalMatchingEquiv n a b M.1).val v =
        (physicalMatchingEquiv n' a' b' M'.1).val v) →
    let height := matchingHeight (physicalMatchingEquiv n a b M.1) root.1.1 +
      diagonalTilingRootShift n a b M.1 M.2
    let height' := matchingHeight (physicalMatchingEquiv n' a' b' M'.1) root.1.1 +
      diagonalTilingRootShift n' a' b' M'.1 M'.2
    ∀ A₀ : Finset HexVertex,
      (∀ v ∈ A₀, periodDistance true (triangleCenter v) o ≤ r / 2) →
    let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
    let T' := sosTriangleBall n' a' b' (flatTorusProjection n' a' b' o) r
    let W := interfacePerturbedWindowFaces φ T
    let W' := interfacePerturbedWindowFaces ψ T'
    let keep := interfacePerturbedRetainClosedContactInWindow U hn₃ M.1 M.2 φ T
    let keep' := interfacePerturbedRetainClosedContactInWindow U hn₃' M'.1 M'.2 ψ T'
    let E := interfaceWitnessEnlargement U β M
    let E' := interfaceWitnessEnlargement U β M'
    let vis := interfacePerturbedWindowVisible (n := n) (Θ₁ := a) (Θ₂ := b)
      (A₀.image (quotientHex (diagonalLattice n a b)))
    let vis' := interfacePerturbedWindowVisible (n := n') (Θ₁ := a') (Θ₂ := b')
      (A₀.image (quotientHex (diagonalLattice n' a' b')))
    let ω : ℤ := 8 * (⌈3 * r⌉ + 6)
    ∃ (hn : 4 * (ω : ℝ) + 16 < c * (n : ℝ))
      (hn' : 4 * (ω : ℝ) + 16 < c * (n' : ℝ))
      (L B L' B' : Fin 3 → ℤ) (hω0 : 0 ≤ ω)
      (hω : ∀ j, B j - L j ≤ ω) (hω' : ∀ j, B' j - L' j ≤ ω)
      (hf : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M)
        U β hn₃ M.1 M.2 keep W ≠ ⊤)
      (hf' : interfaceWeightedHistorySum (hφ := sosPhysicalImageReference_monotone M')
        U β hn₃' M'.1 M'.2 keep' W' ≠ ⊤),
      ((W : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
        {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1,
          ∀ t ∈ triangleRegion v, periodDistance true t o < r}) ∧
      ((W' : Set _) = quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') ''
        {q ∈ orientedReferenceFaces ψ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1,
          ∀ t ∈ triangleRegion v, periodDistance true t o < r}) ∧
      (∀ f ∈ W, ∃ v ∈ orientedReferenceFaces φ.1,
        v.1.1 ∈ planarHistory_cubeBox L B ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n a b) v = f) ∧
      (∀ f ∈ W', ∃ v ∈ orientedReferenceFaces ψ.1,
        v.1.1 ∈ planarHistory_cubeBox L' B' ∧
        quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b') v = f) ∧
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃ M.1 M.2 keep E W vis hf).map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height) ∘ interfaceChartObservationCode (interfaceWindowBoxChart n a b c hc hc1 ha hb L B ω hω0 hω hn)) =
      (interfacePerturbedRestrictedKernelOfFiniteSum U β hn₃' M'.1 M'.2 keep' E' W' vis' hf').map
        (interfaceChartObservationRelative (sosMixedLiftTranslation height') ∘ interfaceChartObservationCode (interfaceWindowBoxChart n' a' b' c hc hc1 ha' hb' L' B' ω hω0 hω' hn')) := by
  obtain ⟨β₀, compare⟩ := interfaceRestrictedBallKernel_eq_of_reanchored_common_ball_withCharts U
  refine ⟨β₀, ?_⟩
  intro β hβ c hc hc1 r hr
  let K : ℤ := ⌈3 * r⌉ + 6
  let ω : ℤ := 8 * K
  let D : ℤ := 49 * K + 8
  let B₁ : ℝ := (4 * (ω : ℝ) + 16) / c
  let B₂ : ℝ := 6 * ((D : ℝ) + 8)
  let B₃ : ℝ := 6 * (r + historyRadius β + 10)
  let B₄ : ℝ := 3 * historyRadius β / interfaceCoverc
  let B : ℝ := max 3 (max B₁ (max B₂ (max B₃ B₄)))
  obtain ⟨n₀, hlarge₀⟩ := exists_nat_gt B
  have h3 : (3 : ℝ) < n₀ := (le_max_left _ _).trans_lt hlarge₀
  have hn₀ : 3 ≤ n₀ := by exact_mod_cast h3.le
  refine ⟨n₀, hn₀, ?_⟩
  intro n a b n' a' b' hlarge hlarge' M M' ha hb ha' hb' o hn₃ hn₃' φ ψ
    S root hS hcover hchoice height height' A₀ hA₀
  have small {m x y : ℕ+} (hm : n₀ ≤ (m : ℕ)) :
      4 * (ω : ℝ) + 16 < c * (m : ℝ) ∧ B₂ < (m : ℝ) ∧ B₃ < (m : ℝ) ∧
      historyRadius β ≤ interfaceCoverc * flatTorusSystole m x y := by
    have hm' : (n₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have ht : B < (m : ℝ) := hlarge₀.trans_le hm'
    have h₁ : B₁ < (m : ℝ) := (le_max_left B₁ _).trans_lt ((le_max_right 3 _).trans_lt ht)
    have hmid := (le_max_right B₁ _).trans_lt ((le_max_right 3 _).trans_lt ht)
    have h₂ : B₂ < (m : ℝ) := (le_max_left B₂ _).trans_lt hmid
    have hlast := (le_max_right B₂ _).trans_lt hmid
    have h₃ : B₃ < (m : ℝ) := (le_max_left B₃ _).trans_lt hlast
    have h₄ : B₄ < (m : ℝ) := (le_max_right B₃ _).trans_lt hlast
    have hpos := interfaceCover_spec.2.1
    have hR : 3 * historyRadius β < (m : ℝ) * interfaceCoverc := (div_lt_iff₀ hpos).mp h₄
    have hl : historyRadius β ≤ interfaceCoverc * ((m : ℝ) / 3) := by
      rw [← mul_div_assoc, mul_comm interfaceCoverc]
      linarith
    exact ⟨by simpa only [mul_comm] using (div_lt_iff₀ hc).mp h₁, h₂, h₃,
      hl.trans (mul_le_mul_of_nonneg_left (flatTorusSystole_ge_third m x y) hpos.le)⟩
  obtain ⟨hn, hnD, ht, hs⟩ := small (x := a) (y := b) hlarge
  obtain ⟨hn', hnD', ht', hs'⟩ := small (x := a') (y := b') hlarge'
  let J := height - height'
  have hshift : sosMixedLiftTranslation height - sosMixedLiftTranslation J =
      sosMixedLiftTranslation height' := by
    have hh : height - J = height' := sub_sub_cancel _ _
    exact congrArg sosMixedLiftTranslation hh
  refine ⟨hn, hn', ?_⟩
  rw [← hshift]
  refine compare β hβ hn₃ hn₃' M M' c hc hc1 ha hb ha' hb' o r hr hn hn' hnD hnD'
    ht ht' hs hs' J (sosMixedLiftTranslation height) (fun q h => ?_) A₀ hA₀
  exact interfaceReferenceFaces_agree_of_tiling_patch_after_shift M M' S hS root J hchoice
    (by dsimp only [J, height, height']; omega) q (hcover _ h)

/-- A finite connected patch with a specified root can be chosen using
only the planar center and radius of the enlarged observation window. -/
theorem interfaceRootedTilingPatch_exists (o : DiagonalPoint) (ρ : ℝ) :
    ∃ (S : Finset HexVertex) (root : ↥S),
      root.1 = blackVertex (⌊o.1⌋, ⌊o.2⌋) ∧
      (honeycomb.induce (S : Set HexVertex)).Connected ∧
      ∀ v, periodDistance true (triangleCenter v) o ≤ ρ → v ∈ S := by
  let p : HexCoord := (⌊o.1⌋, ⌊o.2⌋)
  let C := {v : HexVertex | periodDistance true (triangleCenter v) o ≤ ρ}
  have hf : C.Finite := RG.triangleCenterBall_finite o ρ
  obtain ⟨B, hB⟩ := (hf.image (fun v => hexL1 v.1 p)).bddAbove
  let R : ℤ := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  have hC : C ⊆ ballCore p R := fun v hv => (hB ⟨v, hv, rfl⟩).trans (le_max_left _ _)
  have hfin : (ballCore p R).Finite := by
    apply ((Set.finite_Icc (p.1 - R, p.2 - R) (p.1 + R, p.2 + R)).prod
      (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
    intro v hv
    have h : |v.1.1 - p.1| + |v.1.2 - p.2| ≤ R := hv
    obtain ⟨hl, hu⟩ := abs_le.mp (show |v.1.1 - p.1| ≤ R by linarith [abs_nonneg (v.1.2 - p.2)])
    obtain ⟨hl', hu'⟩ := abs_le.mp (show |v.1.2 - p.2| ≤ R by linarith [abs_nonneg (v.1.1 - p.1)])
    exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, Set.mem_univ _⟩
  have hroot : blackVertex p ∈ ballCore p R := by
    simpa [ballCore, blackVertex, hexL1] using hR
  have path (v : HexVertex) (hv : v ∈ ballCore p R) :
      Relation.ReflTransGen (BallAdj honeycomb (ballCore p R)) (blackVertex p) v := by
    have hv' : hexL1 v.1 p ≤ R := hv
    have hn := Int.toNat_of_nonneg (hexL1_nonneg v.1 p)
    have hb := ballCore_black_rtg p R (hexL1 v.1 p).toNat v.1 hn.symm (by omega)
    rcases v with ⟨q, color⟩
    cases color
    · exact hb.tail ⟨hv', hv, adj_black_white_same q⟩
    · exact hb
  have hconn : (honeycomb.induce (ballCore p R)).Connected := by
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨blackVertex p, hroot⟩⟩⟩
    intro v w
    exact (reachable_induce_of_rtg _ (path _ v.2) hroot v.2).symm.trans
      (reachable_induce_of_rtg _ (path _ w.2) hroot w.2)
  exact ⟨hfin.toFinset, ⟨blackVertex p, hfin.mem_toFinset.mpr hroot⟩, rfl,
    hfin.coe_toFinset.symm ▸ hconn, fun v hv => hfin.mem_toFinset.mpr (hC hv)⟩

end
end TiltedIsing.Impl.Interface
