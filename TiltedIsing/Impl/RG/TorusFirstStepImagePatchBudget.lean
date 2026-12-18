-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageLiftedWeights
public import TiltedIsing.Impl.RG.TorusFirstTreesFatStencil
import TiltedIsing.Impl.RG.TorusFirstStepImageSmallPatterns
import TiltedIsing.Impl.RG.TorusFirstStepImageMIAssembly

/-! # Canonical patch bounds for the lifted image sum

The column stencil costs at most three, independent of the pattern size.
The canonical field sites lie in the actual monomial support, so the
internal hops in the lift argument (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]) have a diameter
bound independent even of the patch radius.
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped BigOperators Classical ENNReal

/-- The sum of absolute entries in a selected Kasteleyn column is at
most three, including the identity complement and short periods. -/
theorem torusFirstStep_patchColumn_absSum_le
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (j : Fin n) :
    ∑ i, ‖rgTorusPatchMatrix S (torusEntropyPatches_actualBerezinPatchKernel T w y) i j‖ ≤ 3 := by
  let K := rgTorusPatchMatrix S (torusEntropyPatches_actualBerezinPatchKernel T w y)
  change ∑ i, ‖K i j‖ ≤ 3
  by_cases hj : S.patch j = none
  · rw [Finset.sum_eq_single j]
    · norm_num [K, rgTorusPatchMatrix, hj]
    · intro i _ hi
      by_cases hp : S.patch i = none
      · simp [K, rgTorusPatchMatrix, hp, hi]
      · simp [K, rgTorusPatchMatrix, hp, hj, Ne.symm hp]
    · simp
  let hit (i : Fin n) (r : Fin 3) :=
    S.patch i = S.patch j ∧ S.black i = torusFirstTreesIncomingBlack (S.white j) r
  let c (r : Fin 3) := rgBerezinLiquidEdgeWeight w r * y r
  have hentry (i : Fin n) : K i j = ∑ r : Fin 3, if hit i r then c r else 0 := by
    by_cases hp : S.patch i = S.patch j
    · have hne : S.patch i ≠ none := hp ▸ hj
      change (if S.patch i = none then (if i = j then 1 else 0)
        else if S.patch j = S.patch i then
          torusEntropyPatches_actualBerezinPatchKernel T w y (S.black i) (S.white j)
        else 0) = _
      rw [ite_eq_right hne, ite_eq_left hp.symm, torusFirstTrees_torusPatchKernel_incoming]
      simp only [hit, hp, true_and, c]
    · change rgTorusPatchMatrix S (torusEntropyPatches_actualBerezinPatchKernel T w y) i j = _
      rw [rgTorusPatchMatrix_off_block _ _ _ _ hp]
      simp only [hit, hp, false_and, ite_false, Finset.sum_const_zero]
  have hdir (r : Fin 3) : ∑ i, ‖if hit i r then c r else 0‖ ≤ 1 := by
    by_cases hr : ∃ i, hit i r
    · obtain ⟨i, hi⟩ := hr
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left hi]
        exact rgBerezinEdgeCoefficient_norm_le_one w y hy T
          (torusFirstTreesIncomingBlack (S.white j) r, r)
      · intro k _ hk
        have hmiss : ¬ hit k r := fun h => hk (S.black_injective (h.2.trans hi.2.symm))
        simp [hmiss]
      · simp
    · have hmiss (i : Fin n) : ¬ hit i r := fun h => hr ⟨i, h⟩
      simp [hmiss]
  calc
    ∑ i, ‖K i j‖ ≤ ∑ i, ∑ r : Fin 3, ‖if hit i r then c r else 0‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [hentry i]
      exact norm_sum_le _ _
    _ = ∑ r : Fin 3, ∑ i, ‖if hit i r then c r else 0‖ := Finset.sum_comm
    _ ≤ ∑ _r : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun r _ => hdir r
    _ = 3 := by norm_num

/-- The sum of absolute entries in a selected Kasteleyn row is at
most three. This controls the sum over transformed black columns
at a fixed original black site in the support-edge estimate. -/
theorem torusFirstStep_patchRow_absSum_le
    {T : RGTorusShape} {n t : ℕ} (S : RGTorusPatchSupport T n t)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (i : Fin n) :
    ∑ j, ‖rgTorusPatchMatrix S (torusEntropyPatches_actualBerezinPatchKernel T w y) i j‖ ≤ 3 := by
  let K := rgTorusPatchMatrix S (torusEntropyPatches_actualBerezinPatchKernel T w y)
  change ∑ j, ‖K i j‖ ≤ 3
  by_cases hi : S.patch i = none
  · rw [Finset.sum_eq_single i]
    · norm_num [K, rgTorusPatchMatrix, hi]
    · intro j _ hj
      simp [K, rgTorusPatchMatrix, hi, Ne.symm hj]
    · simp
  let ix := rgBerezinCoordinateIndex T
  let b := ix.symm (S.black i).val.1
  let v (j : Fin n) := ix.symm (S.white j).val.1
  have hv : Function.Injective v := by
    intro j k h
    have hcoord := ix.symm.injective h
    apply S.white_injective
    apply Subtype.ext
    exact Prod.ext hcoord ((S.white j).property.trans (S.white k).property.symm)
  let hit (j : Fin n) (r : Fin 3) :=
    S.patch j = S.patch i ∧ (rgBerezinOrbitPair (rgBerezinEdgeAt b r)).2 = v j
  let c (r : Fin 3) := rgBerezinEdgeCoefficient T w y (rgBerezinEdgeAt b r)
  have hentry (j : Fin n) : K i j = ∑ r : Fin 3, if hit j r then c r else 0 := by
    by_cases hp : S.patch j = S.patch i
    · simp [K, rgTorusPatchMatrix, hi, hp, hit, c,
        torusEntropyPatches_actualBerezinPatchKernel, b, v, ix,
        rgBerezinTorusKernel_apply_eq_directions]
    · simp [K, rgTorusPatchMatrix, hi, hp, hit]
  have hdir (r : Fin 3) : ∑ j, ‖if hit j r then c r else 0‖ ≤ 1 := by
    by_cases hr : ∃ j, hit j r
    · obtain ⟨j, hj⟩ := hr
      rw [Finset.sum_eq_single j]
      · rw [ite_eq_left hj]
        exact rgBerezinEdgeCoefficient_norm_le_one w y hy T (rgBerezinEdgeAt b r)
      · intro k _ hk
        have hmiss : ¬ hit k r := fun h => hk (hv (h.2.symm.trans hj.2))
        simp [hmiss]
      · simp
    · have hmiss (j : Fin n) : ¬ hit j r := fun h => hr ⟨j, h⟩
      simp [hmiss]
  calc
    ∑ j, ‖K i j‖ ≤ ∑ j, ∑ r : Fin 3, ‖if hit j r then c r else 0‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [hentry j]
      exact norm_sum_le _ _
    _ = ∑ r : Fin 3, ∑ j, ‖if hit j r then c r else 0‖ := Finset.sum_comm
    _ ≤ ∑ _r : Fin 3, (1 : ℝ) := Finset.sum_le_sum fun r _ => hdir r
    _ = 3 := by norm_num

/-- Summing the possible endpoint slots of one oriented tree edge
costs at most three times the corresponding support-edge sum. The
stencil is summed at a fixed original black position. -/
theorem torusFirstStep_patchSlotPairs_le_supportEdge
    {T : RGTorusShape} {m s n t : ℕ} (A : RGTorusPatchSupport T m s)
    (B : RGTorusPatchSupport T n t) (w : LiquidHoneycombWeights)
    (y : Fin 3 → ℂ) (hy : ∀ r, ‖y r‖ = 1)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (U V : Finset (QuotientHexVertex (rgPeriodLattice T.basis)))
    (hU : ∀ i, (A.white i).val ∈ U) (hV : ∀ l, (B.black l).val ∈ V) :
    (∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin n, ENNReal.ofReal
      ‖rgTorusPatchMatrix B (torusEntropyPatches_actualBerezinPatchKernel T w y) l j‖ *
      k (A.white i).val (B.black l).val) ≤
      3 * ∑ x ∈ U, ∑ z ∈ V, k x z := by
  let K := rgTorusPatchMatrix B (torusEntropyPatches_actualBerezinPatchKernel T w y)
  have ha : Function.Injective (fun i => (A.white i).val) :=
    fun _ _ h => A.white_injective (Subtype.ext h)
  have hb : Function.Injective (fun l => (B.black l).val) :=
    fun _ _ h => B.black_injective (Subtype.ext h)
  have hrow (l : Fin n) : (∑ j, ENNReal.ofReal ‖K l j‖) ≤ 3 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _),
      ← ENNReal.ofReal_ofNat]
    exact ENNReal.ofReal_le_ofReal (torusFirstStep_patchRow_absSum_le B w y hy l)
  change (∑ i : Fin m, ∑ j : Fin n, ∑ l : Fin n, ENNReal.ofReal ‖K l j‖ *
    k (A.white i).val (B.black l).val) ≤ _
  calc
    _ = ∑ i : Fin m, ∑ l : Fin n, (∑ j, ENNReal.ofReal ‖K l j‖) *
        k (A.white i).val (B.black l).val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ ≤ 3 * ∑ i : Fin m, ∑ l : Fin n, k (A.white i).val (B.black l).val := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (hrow l) bot_le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ bot_le
      calc
        _ = ∑ x ∈ Finset.univ.image (fun i => (A.white i).val),
            ∑ z ∈ Finset.univ.image (fun l => (B.black l).val), k x z := by
          rw [Finset.sum_image ha.injOn]
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_image hb.injOn]
        _ ≤ _ := by
          exact (Finset.sum_le_sum fun _ _ =>
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun l _ => hV l)).trans
              (Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun i _ => hU i))

/-- The triangle support of an embedded planar pattern projects
exactly onto the support of its quotient edge orbits. -/
theorem torusFirstStep_projectedPattern_support_eq (T : RGTorusShape) (P : RGPlanarPattern)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset P : Set HexVertex)) :
    rgTorusPatternSupport (torusFirstTrees_projectPlanarPattern T P hi) =
      (rgPlanarPatternSupportFinset P).image (quotientHex (rgPeriodLattice T.basis)) := by
  let π := quotientHex (rgPeriodLattice T.basis)
  change ((rgPlanarPatternEdges P).image (rgPlanarEdgeOrbit T)).biUnion rgTorusEdgeOrbitSupport = _
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hv⟩
    rw [torusFirstTrees_projectedEdge_support T e (P.1.2.1 e (P.2.1.mem_toFinset.mp he))] at hv
    rcases Finset.mem_insert.mp hv with h | h
    · exact ⟨e.1, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, h.symm⟩
    · exact ⟨e.2, Finset.mem_biUnion.mpr ⟨e, he, by simp⟩, (Finset.mem_singleton.mp h).symm⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hx
    refine ⟨rgPlanarEdgeOrbit T e, ⟨e, he, rfl⟩, ?_⟩
    rw [torusFirstTrees_projectedEdge_support T e (P.1.2.1 e (P.2.1.mem_toFinset.mp he))]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxe ⊢
    exact hxe.imp (congrArg π) (congrArg π)

/-- Projected patch endpoints remain in the original quotient
pattern support, including unused columns in the identity block. -/
theorem torusFirstStep_projectedCanonicalPatch_endpoints_mem
    (T : RGTorusShape) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex)) :
    let S := torusFirstStepCanonicalProjectedPatch T L M p hi
    let U := rgTorusPatternSupport (torusFirstTrees_projectPlanarPattern T p.1 hi)
    (∀ i, (S.black i).val ∈ U) ∧ ∀ i, (S.white i).val ∈ U := by
  intro ST U
  let S := (firstTreeCanonicalInputData L M p).2.2
  let π := quotientHex (rgPeriodLattice T.basis)
  have mem (x : HexVertex) (hx : firstTreePatchVertexEquiv x ∈ firstTreePatchSupport S) :
      π x ∈ U := by
    rw [firstTreeCanonicalInputData_support] at hx
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp hx
    change π x ∈ rgTorusPatternSupport (torusFirstTrees_projectPlanarPattern T p.1 hi)
    rw [torusFirstStep_projectedPattern_support_eq T p.1 hi]
    exact Finset.mem_image.mpr ⟨v, hv, congrArg π (firstTreePatchVertexEquiv.injective he)⟩
  constructor
  · intro i
    exact mem (blackVertex (S.black i))
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  · intro i
    exact mem (whiteVertex (S.white i))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))

/-- Both thin and fat canonical data have diameter bounded by the
actual connected monomial size. -/
theorem torusFirstStep_patternDiam_le_size (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput) (v : Fin (r + 1)) :
    torusFirstStepPatternDiam L M p v ≤ 2 * (rgPlanarPatternSize (p v).1 : ℝ) + 1 := by
  let S := (firstTreeCanonicalInputData L M (p v)).2.2
  let V := rgPlanarPatternSupportFinset (p v).1
  have chart {x : HexVertex} (hx : firstTreePatchVertexEquiv x ∈ firstTreePatchSupport S) :
      x.1 ∈ torusFirstTreesLiftChart V := by
    rw [firstTreeCanonicalInputData_support] at hx
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
    have h := firstTreePatchVertexEquiv.injective he
    exact Finset.mem_image.mpr ⟨a, Finset.mem_union_left _ ha, congrArg Prod.fst h⟩
  have site {x : HexCoord} (hx : x ∈ torusFirstStepPatternSites L M p v) :
      ∃ a ∈ torusFirstTreesLiftChart V, x = torusFirstStepModeCoordinates a := by
    rcases Finset.mem_union.mp hx with hw | hb
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      refine ⟨S.white i, chart (x := whiteVertex (S.white i)) ?_, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨S.black i, chart (x := blackVertex (S.black i)) ?_, rfl⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  unfold torusFirstStepPatternDiam finsetDiam
  split_ifs with h
  · apply Finset.sup'_le
    intro xy hxy
    obtain ⟨a, ha, he⟩ := site (Finset.mem_product.mp hxy).1
    obtain ⟨b, hb, hf⟩ := site (Finset.mem_product.mp hxy).2
    rw [he, hf, ← map_sub, torusFirstStepHexNorm_modeCoordinates]
    have hnorm : torusFirstStepHexNorm (a - b) = ‖jetShellSite a - jetShellSite b‖ := by
      simp [torusFirstStepHexNorm, momentumNorm, jetShellSite, Complex.norm_def,
        Complex.normSq_apply, pow_two]
    rw [hnorm]
    exact torusFirstStep_planarPattern_liftChart_diameter (p v).1 a b ha hb
  · positivity

/-- Any positive linear size reserve pays the stretched-exponential
cost of the patch diameter with a uniform per-pattern constant. -/
theorem torusFirstStep_patternDiam_exp_mul_reserve_le
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    {r : ℕ} (p : Fin (r + 1) → FirstTreeCanonicalInput) (v : Fin (r + 1))
    (c κ : ℝ) (hc : 0 ≤ c) (hκ : 0 < κ) :
    Real.exp (2 * c * Real.sqrt (torusFirstStepPatternDiam L M p v)) *
      Real.exp (-(κ * (rgPlanarPatternSize (p v).1 : ℝ))) ≤
      Real.exp ((2 * c) ^ 2 * 3 / (4 * κ)) := by
  have hsize : 1 ≤ (rgPlanarPatternSize (p v).1 : ℝ) := by
    rw [← rgPlanarPatternEdges_card]
    obtain ⟨e, he⟩ := (p v).1.nonempty
    exact_mod_cast Finset.card_pos.mpr ⟨e, (p v).1.2.1.mem_toFinset.mpr he⟩
  apply torusFirstStep_windingRate_mul_sizeReserve_le _ _ _ _ _
    (by positivity) hκ (by norm_num) (by positivity)
    (finsetDiam_nonneg torusFirstStepHexNorm_nonneg _)
  change torusFirstStepPatternDiam L M p v ≤ _
  linarith [torusFirstStep_patternDiam_le_size L M p v]

end TiltedIsing.Impl.RG
