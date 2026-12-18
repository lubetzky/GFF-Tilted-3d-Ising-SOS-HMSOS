-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalLocalLimitLawLeafProducer
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCompletionBound
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawFreePressure
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawSparseOrientation
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # The canonical-law leaf with positive liquid orientation densities -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Filter Topology
open scoped Classical

noncomputable section

private theorem exists_small_orientation_entropy (p : ℝ) (hp : 0 < p) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 2 * δ * Real.log δ⁻¹ ≤ p / 4 := by
  have ht : Tendsto (fun δ : ℝ => 2 * δ * Real.log δ⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuous_negMulLog.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rw [Real.negMulLog_zero] at h
    have h' := h.const_mul 2
    rw [mul_zero] at h'
    apply h'.congr
    intro x
    rw [Real.negMulLog, Real.log_inv]
    ring
  have hpos : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have hs : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  obtain ⟨δ, hδ, hs, he⟩ := (hpos.and (hs.and
    (ht.eventually (gt_mem_nhds (show 0 < p / 4 by positivity))))).exists
  exact ⟨δ, hδ, hs.le, he.le⟩

private theorem canonicalCylinderMass_singleton_eq {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    [Fintype (RGTorusPerfectEdgeMatching T)] (w : LiquidHoneycombWeights)
    (hne : Nonempty (RGTorusPerfectEdgeMatching T)) (i : Fin 3) :
    let P := coefficientRgCanonicalLaw F hβ hξ T hT w hne
    coefficientRgCanonicalCylinderMass P {blackVertex 0} (fun _ => i) =
      ∑ M : RGTorusPerfectEdgeMatching T,
        if rgTorusPerfectMatchingOrientationAt M (0, true) = i then (P M).toReal else 0 := by
  intro P
  have he (M : RGTorusPerfectEdgeMatching T) :
      coefficientRgTorusOrientationCylinder M {blackVertex 0} (fun _ => i) ↔
        rgTorusPerfectMatchingOrientationAt M (0, true) = i := by
    constructor
    · intro h
      exact h ⟨blackVertex 0, by simp⟩
    · intro h v
      have hv : v.1 = blackVertex 0 := Finset.mem_singleton.mp v.2
      change rgTorusPerfectMatchingOrientationAt M (quotientHex (rgPeriodLattice T.basis) v.1) = i
      rw [hv]
      exact h
  unfold coefficientRgCanonicalCylinderMass coefficientRgPMFEventMass
  have hu : @Finset.univ (RGTorusPerfectEdgeMatching T) (Fintype.ofFinite _) = Finset.univ :=
    congrArg (@Finset.univ (RGTorusPerfectEdgeMatching T)) (Subsingleton.elim _ _)
  rw [hu, ENNReal.toReal_sum (fun M _ => by split <;> simp [P.apply_ne_top])]
  apply Finset.sum_congr rfl
  intro M _
  simp only [he]
  split <;> simp

private theorem canonicalCompletion_one_le (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β : ℝ) (ξ : ℝ × ℝ) (T : RGTorusShape) (hT : T ∈ (hmsosCoefficientRgFamily K hK).tori)
    (M : RGTorusPerfectEdgeMatching T) :
    1 ≤ rgTorusPatternCompletion ((hmsosCoefficientRgFamily K hK).torusCoefficient β ξ T hT) M.1 := by
  let D := hmsosRgVerifiedCore K hK
  let p := hmsosRgShapePeriods T hT
  exact hmsosRgCompletion_one_le K hK (HmsosRgAssemblyData.temperature D β)
    (D.radiusTwo _ (le_max_left _ _)) T p.1 p.2.1 p.2.2 (hmsosRgShapePeriods_lattice T hT) M

/-- Actual HMSOS canonical probabilities have a strictly positive marginal
of each orientation on a compact liquid weight region and for all sufficiently
large tori at low temperature. Sparse matchings have subleading entropy,
while the completed partition dominates the free partition. -/
theorem hmsosCanonicalOrientationLowerBound : HmsosCanonicalOrientationLowerBound := by
  intro K hK _ W
  obtain ⟨p, hp, hpressure⟩ := hmsosCanonicalFreePressure_lower W
  obtain ⟨δ, hδ, hδhalf, hδent⟩ := exists_small_orientation_entropy p hp
  let K' := expandedSlopes K hK
  let hK' := expandedSlopes_positive K hK
  obtain ⟨Ncost, hcost⟩ := hmsosCanonicalCompletion_pressureCost K' hK' (p / 4) (by positivity)
  obtain ⟨β₀, hβ₀⟩ := eventually_atTop.mp hcost
  refine ⟨β₀, ?_⟩
  intro β hlarge hβ
  let N : ℕ := max Ncost ⌈max 1 (24 * Real.log 2 / p)⌉₊
  refine ⟨N, δ / 2, by positivity, ?_⟩
  intro ξ hξ w hw F hξ' T hT hN hne i
  let nΘ := hmsosRgShapePeriods T hT
  let n := nΘ.1
  let Θ₁ := nΘ.2.1
  let Θ₂ := nΘ.2.2
  let V := torusArea n Θ₁ Θ₂
  have hL : rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ := hmsosRgShapePeriods_lattice T hT
  have hn : T.scale = n := hmsosRgShapePeriods_scale T hT
  have hnN : 24 * Real.log 2 / p ≤ (n : ℝ) := by
    rw [← hn]
    exact (le_max_right _ _).trans ((Nat.le_ceil _).trans (by
      exact_mod_cast (le_max_right Ncost _).trans hN))
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hshape : 6 * Real.log 2 / (n : ℝ) ≤ p / 4 := by
    apply (div_le_iff₀ hnPos).mpr
    have hh := (div_le_iff₀ hp).mp hnN
    linarith
  have hVn : (n : ℝ) ≤ V := by
    unfold V torusArea
    push_cast
    have h₁ : (1 : ℝ) ≤ Θ₁ := by exact_mod_cast Θ₁.pos
    have h₂ : (1 : ℝ) ≤ Θ₂ := by exact_mod_cast Θ₂.pos
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ n + Θ₁ + Θ₂ by linarith) hnPos.le
  have hVpos : 0 < (V : ℝ) := hnPos.trans_le hVn
  have hlargeVol : Real.log 2 ≤ p * V / 4 := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hh := mul_le_mul_of_nonneg_left hVn hp.le
    have h := (div_le_iff₀ hp).mp hnN
    linarith
  letI : Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _
  letI hsites : Finite (HexCoord ⧸ rgPeriodLattice T.basis) :=
    Finite.of_equiv (DiagonalTorus n Θ₁ Θ₂) (AddSubgroup.quotientEquivOfEq hL).symm
  letI : Fintype (HexCoord ⧸ rgPeriodLattice T.basis) := Fintype.ofFinite _
  have hv : Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) = V := by
    rw [← Nat.card_eq_fintype_card,
      Nat.card_congr (AddSubgroup.quotientEquivOfEq hL), diagonalTorus_card]
  have hcard (M : RGTorusPerfectEdgeMatching T) : M.1.card = V := by
    rw [rgTorusPerfectMatching_card_eq_sites, Nat.card_eq_fintype_card, hv]
  have hv' : freeSectorVolume T = V := by
    obtain ⟨M⟩ := hne
    rw [← hcard M]
    exact (hmsosCanonicalFreeWeight_card T M).symm
  let a := interactingWitnessCanonicalWeight (F.torusCoefficient β ξ T hT) w
  let Z : ℝ := ∑ M, a M
  have hlow : Real.exp (p * V) ≤ Z := by
    have hfree := hmsosCanonicalFreeWeight_partition_lower T w
    rw [hv'] at hfree
    apply (Real.exp_le_exp.mpr ?_).trans (hfree.trans ?_)
    · simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hpressure w hw) hVpos.le
    · unfold Z a interactingWitnessCanonicalWeight
      apply Finset.sum_le_sum
      intro M _
      exact le_mul_of_one_le_left (Finset.prod_nonneg fun e _ => by
        split_ifs <;> first | exact w.a_pos.le | exact w.b_pos.le | exact w.c_pos.le)
        (canonicalCompletion_one_le K' hK' β ξ T hT M)
  have hZpos : 0 < Z := (Real.exp_pos _).trans_le hlow
  have hupper (M : RGTorusPerfectEdgeMatching T) : a M ≤ Real.exp (p / 4 * V) := by
    have hmax (j : Fin 3) : (if j = 0 then w.c else if j = 1 then w.b else w.a) ≤ 1 := by
      rw [← w.max_eq_one]
      split_ifs
      · exact (le_max_right _ _).trans (le_max_right _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact le_max_left _ _
    have hprod : 0 ≤ ∏ e ∈ M.1, (if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a) :=
      Finset.prod_nonneg fun _ _ => by split_ifs <;>
        first | exact w.c_pos.le | exact w.b_pos.le | exact w.a_pos.le
    have hprodone := Finset.prod_le_one₀ (s := M.1)
      (f := fun e => if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a)
      (fun e _ => by split_ifs <;>
      first | exact w.c_pos.le | exact w.b_pos.le | exact w.a_pos.le) (fun e _ => hmax e.2)
    have hU := hβ₀ β hlarge hβ T hT ((le_max_left _ _).trans hN) M
    rw [hcard] at hU
    unfold a interactingWitnessCanonicalWeight
    exact (mul_le_mul_of_nonneg_right hU hprod).trans
      (mul_le_of_le_one_right (Real.exp_pos _).le hprodone)
  let S := (Finset.univ : Finset (RGTorusPerfectEdgeMatching T)).filter
    (fun M => (rgTorusPerfectMatchingOrientationCounts M i : ℝ) ≤ δ * V)
  have hsparse : (∑ M ∈ S, a M) ≤ Z / 2 := by
    have hs := hmsosCanonicalSparseMatchings_card_le n Θ₁ Θ₂ hL δ hδ hδhalf i
    have hs' : (S.card : ℝ) ≤ Real.exp (p / 2 * V) :=
      hs.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hVpos.le))
    calc
      _ ≤ ∑ _M ∈ S, Real.exp (p / 4 * V) := Finset.sum_le_sum (fun M _ => hupper M)
      _ = (S.card : ℝ) * Real.exp (p / 4 * V) := by simp [nsmul_eq_mul]
      _ ≤ Real.exp (p / 2 * V) * Real.exp (p / 4 * V) :=
        mul_le_mul_of_nonneg_right hs' (Real.exp_pos _).le
      _ = Real.exp (p * V) / Real.exp (p * V / 4) := by
        rw [← Real.exp_add, ← Real.exp_sub]
        congr 1 <;> ring
      _ ≤ Z / 2 := div_le_div₀ hZpos.le hlow (by norm_num)
        (by simpa [Real.exp_log (by norm_num : (0 : ℝ) < 2)] using Real.exp_le_exp.mpr hlargeVol)
  let P := coefficientRgCanonicalLaw F hβ hξ' T hT w hne
  have hm (M : RGTorusPerfectEdgeMatching T) : (P M).toReal = a M / Z := by
    simpa only [div_eq_mul_inv, tsum_fintype] using
      hmsosCanonicalLaw_toReal_eq_weight F hβ hξ' T hT w hne M
  have hpTotal : (∑ M, (P M).toReal) = 1 := by
    have h := P.tsum_coe
    rw [tsum_fintype] at h
    have hr := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_sum (fun M _ => P.apply_ne_top M), ENNReal.toReal_one] at hr
    exact hr
  have hsMass : (∑ M ∈ S, (P M).toReal) ≤ 1 / 2 := by
    simp_rw [hm]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hZpos).mpr (by linarith)
  have hHigh : (1 / 2 : ℝ) ≤ ∑ M ∈ Finset.univ \ S, (P M).toReal := by
    have htotal := Finset.sum_sdiff (f := fun M => (P M).toReal) (Finset.subset_univ S)
    linarith
  have hcount : δ / 2 * V ≤
      ∑ M : RGTorusPerfectEdgeMatching T,
        (P M).toReal * rgTorusPerfectMatchingOrientationCounts M i := by
    calc
      _ = (1 / 2 : ℝ) * (δ * V) := by ring
      _ ≤ (∑ M ∈ Finset.univ \ S, (P M).toReal) * (δ * V) :=
        mul_le_mul_of_nonneg_right hHigh (by positivity)
      _ = ∑ M ∈ Finset.univ \ S, (P M).toReal * (δ * V) := by rw [Finset.sum_mul]
      _ ≤ ∑ M ∈ Finset.univ \ S, (P M).toReal * rgTorusPerfectMatchingOrientationCounts M i := by
        apply Finset.sum_le_sum
        intro M hM
        apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
        exact le_of_not_ge (fun hc => (Finset.mem_sdiff.mp hM).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun M _ _ => mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
  rw [canonicalCylinderMass_singleton_eq]
  apply le_of_mul_le_mul_right _ hVpos
  have hmass := hmsosCanonicalLaw_blackSiteMarginal F hβ hξ' T hT w hne i 0
  rw [hv] at hmass
  exact hcount.trans_eq hmass.symm

/-- Statement — the `HmsosCanonicalLocalLimitLawLeaf`, the law
projection of Theorem 5.39 [`thm:canonical-local-limit`]. Input `bulk` supplies the
physical analytic response of Theorem 5.34 [`thm:bulk-source-functional`] and input `finite` supplies the
all-twist comparison at the same bulk normalization. The cofinal law is
constructed before the sequence quantifier. Analytic cumulants are identified
with its actual edge cumulants, and mixing extends to measurable events
as in the local-limit criterion at §5.5.1 [`sec:bulk-sources`]. -/
theorem hmsosCanonicalLocalLimitLawLeaf_of_inputs
    (bulk : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) (_ : K.Nonempty)
      (W : CoefficientRgCompactLiquidWeightSet), HmsosCanonicalPhysicalBulkFamily K hK W)
    (finite : ∀ K hK hKne W, HmsosCanonicalTwistedComparisonInput (bulk K hK hKne W)) :
    HmsosCanonicalLocalLimitLawLeaf :=
  hmsosCanonicalLocalLimitLawLeaf_of_inputs_and_orientationBound bulk finite
    hmsosCanonicalOrientationLowerBound

end
end TiltedIsing.Impl.Transfer

end
