-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletCutChart
import TiltedIsing.Impl.RG.TorusFirstStepImageRegularCharts
import TiltedIsing.Impl.RG.FirstTreesCanonicalPatchData
import Mathlib.Tactic

/-! # Realizing the regular canonical patches in one cut cell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge

/-- Choose a translated cut cell containing the black centers of a
small input. The inverse-shape bound turns the planar diameter into
a coordinate range smaller than one in both period directions
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_exists_cutCell_of_small
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori) (P : RGPlanarPattern)
    (hsmall : (rgPlanarPatternSize P : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    ∃ a b : ℝ, ∀ e ∈ rgPlanarPatternEdges P, triangleCenter e.1 ∈ rgTorusHalfOpenCutCell T a b := by
  let N : ℝ := T.scale
  let H := A.shapeConstant
  let B := T.basis
  let I := rgMatrixFrobenius (N * B.i₁₁) (N * B.i₁₂) (N * B.i₂₁) (N * B.i₂₂)
  have hN : 0 < N := by dsimp only [N]; exact_mod_cast T.scale.property
  have hH : 0 < H := A.shapeConstant_pos
  have hI : I ≤ H := by
    refine le_trans ?_ (A.bounded_shape T hT)
    unfold rgTorusShapeNorm
    exact le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hi {x : ℝ} (hx : |N * x| ≤ I) : |x| ≤ H / N := by
    refine (le_div_iff₀ hN).mpr ?_
    simpa only [abs_mul, abs_of_pos hN, mul_comm N |x|] using hx.trans hI
  have h₁₁ : |B.i₁₁| ≤ H / N := hi (by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg (N * B.i₁₂), sq_nonneg (N * B.i₂₁), sq_nonneg (N * B.i₂₂)])
  have h₁₂ : |B.i₁₂| ≤ H / N := hi (by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg (N * B.i₁₁), sq_nonneg (N * B.i₂₁), sq_nonneg (N * B.i₂₂)])
  have h₂₁ : |B.i₂₁| ≤ H / N := hi (by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg (N * B.i₁₁), sq_nonneg (N * B.i₁₂), sq_nonneg (N * B.i₂₂)])
  have h₂₂ : |B.i₂₂| ≤ H / N := hi (by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    nlinarith [sq_nonneg (N * B.i₁₁), sq_nonneg (N * B.i₁₂), sq_nonneg (N * B.i₂₁)])
  let m : ℝ := rgPlanarPatternSize P
  have hsize : 18 * H * m < N := by
    have hh : m < N / (18 * H) := by simpa only [div_eq_inv_mul] using hsmall
    simpa only [mul_comm m] using (lt_div_iff₀ (by positivity : 0 < 18 * H)).mp hh
  have hrate : 2 * ((H / N) * (2 * m)) < 1 / 2 := by
    have he : 2 * ((H / N) * (2 * m)) = (4 * H * m) / N := by ring
    rw [he, div_lt_iff₀ hN]
    nlinarith
  obtain ⟨e₀, he₀⟩ := P.nonempty
  let u := torusCutCoordinates B (triangleCenter e₀.1)
  refine ⟨u.1 - 1 / 2, u.2 - 1 / 2, fun e he => ?_⟩
  have he' := P.2.1.mem_toFinset.mp he
  have hs (f : HexVertex × HexVertex) (hf : f ∈ P.val.1) :
      f.1 ∈ rgPlanarPatternSupportFinset P :=
    Finset.mem_biUnion.mpr ⟨f, P.2.1.mem_toFinset.mpr hf, Finset.mem_insert_self _ _⟩
  have hd := torusFirstStep_planarPatternSupport_dist_le P (hs e he') (hs e₀ he₀)
  have hd' : ‖jetShellSite e.1.1 - jetShellSite e₀.1.1‖ ≤ 2 * m := by
    dsimp only [m]
    linarith
  let x : ℝ := (e.1.1.1 : ℝ) - e₀.1.1.1
  let y : ℝ := (e.1.1.2 : ℝ) - e₀.1.1.2
  have hx : |x| ≤ 2 * m := (Complex.abs_re_le_norm _).trans hd'
  have hy : |y| ≤ 2 * m := (Complex.abs_im_le_norm _).trans hd'
  have hlin {b c : ℝ} (hb : |b| ≤ H / N) (hc : |c| ≤ H / N) :
      |b * x + c * y| < 1 / 2 := by
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul hb hx (abs_nonneg _) (by positivity))
      (mul_le_mul hc hy (abs_nonneg _) (by positivity))).trans_lt ?_
    rwa [← two_mul]
  let v := torusCutCoordinates B (triangleCenter e.1)
  have hdiff₁ : v.1 - u.1 = B.i₁₁ * x + B.i₁₂ * y := by
    simp only [v, u, torusCutCoordinates, triangleCenter, P.blackFirst e he',
      P.blackFirst e₀ he₀, ite_true, Prod.fst_add, Prod.snd_add, latticePoint, x, y]
    ring
  have hdiff₂ : v.2 - u.2 = B.i₂₁ * x + B.i₂₂ * y := by
    simp only [v, u, torusCutCoordinates, triangleCenter, P.blackFirst e he',
      P.blackFirst e₀ he₀, ite_true, Prod.fst_add, Prod.snd_add, latticePoint, x, y]
    ring
  have h₁ := abs_lt.mp (show |v.1 - u.1| < 1 / 2 by rw [hdiff₁]; exact hlin h₁₁ h₁₂)
  have h₂ := abs_lt.mp (show |v.2 - u.2| < 1 / 2 by rw [hdiff₂]; exact hlin h₂₁ h₂₂)
  change (u.1 - 1 / 2 ≤ v.1 ∧ v.1 < u.1 - 1 / 2 + 1) ∧
    (u.2 - 1 / 2 ≤ v.2 ∧ v.2 < u.2 - 1 / 2 + 1)
  exact ⟨⟨by linarith [h₁.1], by linarith [h₁.2]⟩, ⟨by linarith [h₂.1], by linarith [h₂.2]⟩⟩

/-- On the small-pattern class, use the canonical patch in the
moving regular forest estimate with a cut that exposes the very same
black and white site representatives. Both thin and fat labels are
covered (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem lastMode_movingVacuum_canonicalPatch_eq_cutOpen_of_small
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ A.tori)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (p : FirstTreeCanonicalInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis))
      (rgPlanarPatternSupportFinset p.1 : Set HexVertex))
    (hsmall : (rgPlanarPatternSize p.1 : ℝ) < (18 * A.shapeConstant)⁻¹ * (T.scale : ℝ)) :
    let P := torusFirstTrees_projectPlanarPattern T p.1 hi
    let S := (firstTreeCanonicalInputData L M p).2.2
    ∃ a b : ℝ,
      ∃ (hB : Set.range S.black = (torusEntropyPatches_cutOpenSelectedPattern T a b P).black)
        (hW : Set.range S.white = (torusEntropyPatches_cutOpenSelectedPattern T a b P).white),
        torusFirstStepCanonicalProjectedPatch T L M p hi =
          torusEntropyPatches_quotientPatchSupport T a b P S hB hW := by
  intro P S
  obtain ⟨a, b, hcut⟩ := lastMode_movingVacuum_exists_cutCell_of_small A hT p.1 hsmall
  have he := lastMode_movingVacuum_cutOpenPattern_eq T a b p.1 hi hcut
  have hb : Set.range S.black = ((firstNodePattern p.1).black : Set HexCoord) := by
    rcases p with ⟨p, b⟩
    cases b
    · exact selectedPatchIdentitySupport_black_range _ _ _
    · exact firstTreeCanonicalData_black_range L _ M
  have hw : Set.range S.white = ((firstNodePattern p.1).white : Set HexCoord) := by
    rcases p with ⟨p, b⟩
    cases b
    · exact selectedPatchIdentitySupport_white_range _ _ _
    · exact firstTreeCanonicalData_white_range L _ M
  exact ⟨a, b, by rw [he]; exact hb, by rw [he]; exact hw, rfl⟩

end TiltedIsing.Impl.Transfer
