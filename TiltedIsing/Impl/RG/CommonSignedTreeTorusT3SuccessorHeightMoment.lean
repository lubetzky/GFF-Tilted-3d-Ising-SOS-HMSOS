-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMoments
import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeMomentInterpolation

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Lozenge MeasureTheory

private theorem packet8_liftHeight_on_triangle (M : PlaneHoneycombMatching) (v : HexVertex) :
    ∃ q : HexCoord, ∀ t ∈ triangleRegion v, diagonalLiftHeight M t = diagonalFaceHeight M q t := by
  rcases v with ⟨p, b⟩
  cases b
  · let i := M.val (whiteVertex p)
    let q := honeycombWhiteNeighborCoord p i
    have hblack : M.val (blackVertex q) = i := by
      simpa [q, lozengeNeighbor, whiteVertex] using (M.choice_neighbor_iff (whiteVertex p) i).mpr rfl
    have hcoord (j : Fin 3) : honeycombNeighborCoord (honeycombWhiteNeighborCoord p j) j = p := by
      fin_cases j <;> simp [honeycombWhiteNeighborCoord, honeycombNeighborCoord]
    refine ⟨q, fun t ht => diagonalFaceHeight_eq_on_white M q i t hblack ?_⟩
    change t ∈ triangleRegion (whiteVertex (honeycombNeighborCoord (honeycombWhiteNeighborCoord p i) i))
    rw [hcoord i]
    exact ht
  · exact ⟨p, fun t ht => diagonalFaceHeight_eq_on_black M p t ht⟩

private theorem packet8_affineCenteredHeight
    (ν : StationaryErgodicLozengeLaw) (t : DiagonalPoint) :
    ∃ (ι : Type) (_ : Fintype ι) (w : ι → ℝ) (x : ι → HexCoord),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      (∀ i, coordinateLength (diagonalPointOfHexCoord (x i)) ≤ 2 * ‖t‖ + 2) ∧
      ∀ M : PlaneHoneycombMatching, quantitativeCoordinateChangeG ν M t =
        ∑ i, w i * quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord (x i)) := by
  classical
  obtain ⟨v, hv⟩ := exists_mem_triangleRegion t
  obtain ⟨ι, inst, w, z, hw, hw1, hz, ht⟩ := mem_convexHull_iff_exists_fintype.mp hv
  let fintypeIndex := inst
  have hz' (i) : ∃ x : HexCoord, diagonalPointOfHexCoord x = z i ∧ z i ∈ triangleRegion v := by
    have hi := hz i
    have htriangle : z i ∈ triangleRegion v := subset_convexHull ℝ _ hi
    refine ⟨(⌊(z i).1⌋, ⌊(z i).2⌋), ?_, htriangle⟩
    change z i ∈ {latticePoint v.1, latticePoint v.1 + (if v.2 then (1, 0) else (0, 1)),
      latticePoint v.1 + (1, 1)} at hi
    rcases v with ⟨p, b⟩
    cases b <;> rcases hi with h | h | h <;>
      rw [h] <;> ext <;>
      simp [latticePoint, diagonalPointOfHexCoord, Int.cast_add]
  choose x hx hxtriangle using hz'
  have hx₁ : ∑ i, w i * (z i).1 = t.1 := by
    simpa only [Prod.fst_sum, Prod.smul_fst, smul_eq_mul] using congrArg Prod.fst ht
  have hx₂ : ∑ i, w i * (z i).2 = t.2 := by
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd ht
  refine ⟨ι, inst, w, x, hw, hw1, ?_, ?_⟩
  · intro i
    rw [hx i]
    obtain ⟨ht₁, ht₂, ht₃, ht₄, _⟩ := (mem_triangleRegion_iff v t).mp hv
    obtain ⟨hz₁, hz₂, hz₃, hz₄, _⟩ := (mem_triangleRegion_iff v (z i)).mp (hxtriangle i)
    have h1 : |(z i).1 - t.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2 : |(z i).2 - t.2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have ht1 : |t.1| ≤ ‖t‖ := by rw [Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
    have ht2 : |t.2| ≤ ‖t‖ := by rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]; exact le_max_right _ _
    have h1' : |(z i).1| ≤ ‖t‖ + 1 :=
      (abs_sub_abs_le_abs_sub _ _).trans h1 |> fun h => by linarith
    have h2' : |(z i).2| ≤ ‖t‖ + 1 :=
      (abs_sub_abs_le_abs_sub _ _).trans h2 |> fun h => by linarith
    unfold coordinateLength
    linarith
  · intro M
    obtain ⟨q, hface⟩ := packet8_liftHeight_on_triangle M v
    have hzface (i) := hface _ (hxtriangle i)
    simp only [quantitativeCoordinateChangeG, hx, hface _ hv, hzface]
    have hlin (c A B : ℝ) :
        c + A * t.1 + B * t.2 = ∑ i, w i * (c + A * (z i).1 + B * (z i).2) := by
      have hterm (i : ι) : w i * (c + A * (z i).1 + B * (z i).2) =
          w i * c + A * (w i * (z i).1) + B * (w i * (z i).2) := by ring
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hw1, hx₁, hx₂, one_mul]
    let r := lozengeOrientationDensity ν 0
    let s := lozengeOrientationDensity ν 1
    dsimp only [diagonalFaceHeight]
    split_ifs
    · calc
        _ = ((q.1 + matchingHeight M q : ℤ) : ℝ) + (r - 1) * t.1 + s * t.2 := by dsimp [r, s]; ring
        _ = _ := (hlin _ _ _).trans (Finset.sum_congr rfl fun _ _ => by dsimp [r, s]; ring)
    · calc
        _ = ((q.2 + matchingHeight M q : ℤ) : ℝ) + r * t.1 + (s - 1) * t.2 := by dsimp [r, s]; ring
        _ = _ := (hlin _ _ _).trans (Finset.sum_congr rfl fun _ _ => by dsimp [r, s]; ring)
    · exact hlin _ _ _

private theorem packet8_weightedSquare_le {ι : Type} [Fintype ι] (w X : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∑ i, w i * X i) ^ 2 ≤ ∑ i, w i * (X i) ^ 2 := by
  let m := ∑ i, w i * X i
  have he (i : ι) : w i * (X i - m) ^ 2 =
      w i * X i ^ 2 - (w i * X i) * (2 * m) + w i * m ^ 2 := by ring
  have hn : 0 ≤ ∑ i, w i * (X i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hs, one_mul] at hn
  change 0 ≤ _ - m * (2 * m) + m ^ 2 at hn
  change m ^ 2 ≤ _
  linarith

private theorem packet8_log_le_sqrt (r : ℝ) (hr : 0 ≤ r) :
    Real.log (2 + r) ≤ (1 + r) ^ (1 / 2 : ℝ) := by
  let y := Real.sqrt (1 + r)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hysq : y ^ 2 = 1 + r := Real.sq_sqrt (by positivity)
  have hexp := Real.sum_le_exp_of_nonneg hy 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at hexp
  have hpoly : 1 + y ^ 2 ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    nlinarith [mul_nonneg hy (sq_nonneg (y - 3 / 2))]
  have h := Real.log_le_log (by positivity : 0 < 2 + r)
    (show 2 + r ≤ Real.exp y by linarith)
  simpa only [Real.log_exp, y, Real.sqrt_eq_rpow] using h

/-- Affine interpolation transfers the lattice logarithmic bound to the
actual real-point centered height (eq. (5.81) [`eq:logarithmic-height-variance`]; the proof of Corollary 5.57 [`cor:height-covariance-limit`]).
The returned moment is exactly the weak RG consumer's predicate. -/
theorem packet8HeightSecondMoment_of_logarithmicVariance
    (ν : StationaryErgodicLozengeLaw) (hvar : LogarithmicHeightVarianceInput ν) :
    HmsosDiagonalHeightSecondMoment ν := by
  obtain ⟨C, hC, hlat⟩ := coordinateChangeGSecondMoment_lattice_log_bound ν hvar
  refine ⟨2 * C + 1, by positivity, fun t => ⟨coordinateChangeG_square_integrable ν t, ?_, ?_⟩⟩
  · obtain ⟨ι, inst, w, x, hw, hw1, hx, haff⟩ := packet8_affineCenteredHeight ν t
    let fintypeIndex := inst
    let X (i : ι) (M : PlaneHoneycombMatching) :=
      |quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord (x i))| ^ 2
    have hI (i : ι) : Integrable (fun M => w i * X i M) ν.measure :=
      (coordinateChangeG_square_integrable ν _).const_mul _
    have hpoint (M : PlaneHoneycombMatching) :
        |quantitativeCoordinateChangeG ν M t| ^ 2 ≤ ∑ i, w i * X i M := by
      rw [haff M, sq_abs]
      simpa only [X, sq_abs] using packet8_weightedSquare_le w
        (fun i => quantitativeCoordinateChangeG ν M (diagonalPointOfHexCoord (x i))) hw hw1
    have hJ : coordinateChangeGSecondMoment ν t ≤
        ∑ i, w i * coordinateChangeGSecondMoment ν (diagonalPointOfHexCoord (x i)) := by
      unfold coordinateChangeGSecondMoment
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum _ (fun i _ => hI i)]
      exact integral_mono (coordinateChangeG_square_integrable ν t)
        (integrable_finsetSum _ (fun i _ => hI i)) hpoint
    have hlog (i : ι) : Real.log (2 + coordinateLength (diagonalPointOfHexCoord (x i))) ≤
        2 * Real.log (2 + ‖t‖) := by
      rw [show 2 * Real.log (2 + ‖t‖) = Real.log ((2 + ‖t‖) ^ (2 : ℕ)) by simp [Real.log_pow]]
      apply Real.log_le_log
      · unfold coordinateLength
        positivity
      · nlinarith [hx i, norm_nonneg t, sq_nonneg ‖t‖]
    have hl : 0 ≤ Real.log (2 + ‖t‖) := Real.log_nonneg (by have := norm_nonneg t; linarith)
    calc
      _ ≤ ∑ i, w i * coordinateChangeGSecondMoment ν (diagonalPointOfHexCoord (x i)) := hJ
      _ ≤ ∑ i, w i * (C * (2 * Real.log (2 + ‖t‖))) := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ((hlat _).trans (mul_le_mul_of_nonneg_left (hlog i) hC)) (hw i)
      _ ≤ _ := by rw [← Finset.sum_mul, hw1, one_mul]; linarith
  · exact mul_le_mul_of_nonneg_left (packet8_log_le_sqrt _ (norm_nonneg t)) (by positivity)

end TiltedIsing.Impl.Transfer

end
