-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorReplacementActivity
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorDiameterTransport
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorValenceTransport
import TiltedIsing.Impl.RG.JetKernelCarry
import Mathlib.Tactic

/-! # The sampled patch envelope in grid coordinates

This identifies the pointwise Taylor estimate with the summable
anchor row and the diameter weights used in the inductive norm.
Only the grid point of the replaced field can add a new pin.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable {N : ℕ}

/-- The grid support of an ordered jet word. -/
@[expose] def taylorWordGridSupport (word : List (TaylorTrimLeg N)) : Finset (Fin N × Fin N) :=
  (word.map TaylorTrimLeg.point).toFinset

/-- The support diameter of a word measured in shell units. -/
@[expose] noncomputable def taylorWordDiameter (L : ℝ) (N k : ℕ) (word : List (TaylorTrimLeg N)) : ℝ :=
  Metric.diam (↑((taylorWordGridSupport word).image (scaleTorusPoint L N k)) :
    Set (AddCircle (L / 2^k) × AddCircle (L / 2^k)))

private theorem norm_patch_sign (p : TaylorTrimPatch N) (L : ℝ) : ‖p.sign L‖ = 1 := by
  unfold TaylorTrimPatch.sign
  induction p.anchored with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.prod_cons, norm_mul, ih, mul_one,
      TaylorTrimLeg.liftSign, norm_imageSign]

/-- An individual signed patch is paid by the input diameter and the
summable next-scale anchor row, with one dyadic scale factor per
derivative gained in the Taylor remainder. -/
theorem norm_taylorTrimPatch_activity_le (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
        ∀ {N : ℕ}, 0 < N → ∀ (p : TaylorTrimPatch N) (j : Fin N × Fin N) (i : Fin 3),
        let s' := ((2 : ℝ)^(k + 1))⁻¹
        let x := samplePoint L N p.anchor.point
        let d := nearestTaylorDisplacement L (p.anchor.displacement L p.moved)
        let ℓ := L / (2 : ℝ)^(k + 1)
        s' ^ p.replacement.moment *
            Real.exp (κ * Real.sqrt (taylorWordDiameter L N (k + 1) (p.word j i))) *
            ‖p.sign L * p.anchor.liftSign L p.moved *
              p.replacement.row c0 L N k p.moved.plus x d j *
              p.replacement.direction p.moved.plus d i‖ ≤
          K * Real.exp (κ * Real.sqrt (taylorWordDiameter L N k p.sourceWord)) *
            taylorAnchorKernel (κ / 16) ℓ N (samplePoint ℓ N p.anchor.point) j := by
  classical
  obtain ⟨κmax, hκmax, h⟩ := TaylorReplacement.norm_coordinateActivity_le c0 hc
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨K, hK, h⟩ := h κ hκ
  refine ⟨4 * K, by positivity, ?_⟩
  intro k L hL N hN p j i
  let s := ((2 : ℝ)^k)⁻¹
  let s' := ((2 : ℝ)^(k + 1))⁻¹
  let ℓ := L / (2 : ℝ)^(k + 1)
  let φ (u : Fin N × Fin N) := taylorTorusPoint L (samplePoint L N u)
  let A := taylorWordGridSupport p.sourceWord
  let B := taylorWordGridSupport (p.word j i)
  let X := (↑(A.image φ) : Set (AddCircle L × AddCircle L))
  let Y := (↑(B.image φ) : Set (AddCircle L × AddCircle L))
  have hLpos : 0 < L := (show 0 < (2 : ℝ)^k by positivity).trans_le hL
  have hx : φ p.anchor.point ∈ X := by
    apply Finset.mem_coe.mpr
    apply Finset.mem_image_of_mem
    simp [A, taylorWordGridSupport, TaylorTrimPatch.sourceWord]
  have hy : φ p.moved.point ∈ X := by
    apply Finset.mem_coe.mpr
    apply Finset.mem_image_of_mem
    simp [A, taylorWordGridSupport, TaylorTrimPatch.sourceWord]
  have hsub : Y ⊆ insert (φ j) X := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    rcases p.point_mem_of_mem_word j i a ha with ha | ha
    · exact Set.mem_insert_of_mem _ (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem φ (List.mem_toFinset.mpr ha)))
    · simp [ha]
  have hX : Bornology.IsBounded X := (A.image φ).finite_toSet.isBounded
  have hD := Metric.diam_mono hsub (hX.insert (φ j))
  have hdA : taylorWordDiameter L N k p.sourceWord = s * Metric.diam X := by
    unfold taylorWordDiameter
    rw [diam_scaleTorusPoint_image_eq_div hLpos, div_eq_inv_mul]
  have hdB : taylorWordDiameter L N (k + 1) (p.word j i) = s' * Metric.diam Y := by
    unfold taylorWordDiameter
    rw [diam_scaleTorusPoint_image_eq_div hLpos, div_eq_inv_mul]
  have hstep : s' = s / 2 := by dsimp [s', s]; rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hD' : Real.exp (κ * Real.sqrt (taylorWordDiameter L N (k + 1) (p.word j i))) ≤
      Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert (φ j) X))) := by
    rw [hdB, hstep]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hD (by dsimp [s]; positivity))) hκ.1.le)
  have hrow := h k hL hN p.replacement p.anchor p.moved j i X hX hx hy
  let x := samplePoint L N p.anchor.point
  let d := nearestTaylorDisplacement L (p.anchor.displacement L p.moved)
  let R := p.replacement.row c0 L N k p.moved.plus x d j
  let D := p.replacement.direction p.moved.plus d i
  let point := p.anchor.point
  let E := Real.exp (κ * Real.sqrt (taylorWordDiameter L N k p.sourceWord))
  have hsamp (v : Fin N × Fin N) : samplePoint ℓ N v = s' • samplePoint L N v := by
    apply Prod.ext <;> simp only [samplePoint, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, ℓ, s', div_eq_mul_inv] <;> ring
  have hdist : (s / 2) * dist (φ point) (φ j) =
      quotientRadius ℓ (samplePoint ℓ N j - samplePoint ℓ N point) := by
    rw [← hstep, hsamp, hsamp, ← smul_sub, dist_taylorTorusPoint hLpos]
    rw [show ℓ = L / (2 : ℝ)^(k+1) from rfl, show s' = ((2 : ℝ)^(k+1))⁻¹ from rfl,
      quotientRadius_div L _ (by positivity), div_eq_inv_mul]
  have harea : ((L / (2 : ℝ)^k) / N)^2 = 4 * (ℓ / N)^2 := by
    dsimp [ℓ]
    rw [show (2 : ℝ)^(k+1) = (2 : ℝ)^k * 2 from pow_succ _ _]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  change s'^p.replacement.moment * _ * ‖p.sign L * p.anchor.liftSign L p.moved * R * D‖ ≤
    4 * K * E * taylorAnchorKernel (κ / 16) ℓ N (samplePoint ℓ N point) j
  rw [hstep, show p.sign L * p.anchor.liftSign L p.moved * R * D =
      p.sign L * (p.anchor.liftSign L p.moved * R * D) by ring,
    norm_mul (p.sign L), norm_patch_sign, one_mul]
  calc
    _ ≤ (s / 2)^p.replacement.moment *
        Real.exp (κ * Real.sqrt ((s / 2) * Metric.diam (insert (φ j) X))) *
        ‖p.anchor.liftSign L p.moved * R * D‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' (by dsimp [s]; positivity)) (norm_nonneg _)
    _ ≤ K * E * ((L / (2 : ℝ)^k) / N)^2 *
        Real.exp (-(κ / 16) * Real.sqrt ((s / 2) * dist (φ point) (φ j))) := by
      rw [show E = Real.exp (κ * Real.sqrt (s * Metric.diam X)) by dsimp only [E]; rw [hdA]]
      exact hrow
    _ = _ := by rw [taylorAnchorKernel, hdist, harea]; ring

/-- Including the field normalization and valence and engineering weights
in a sampled patch costs a common constant times the input activity and
the same anchor row. -/
theorem taylorTrimPatch_weightedCoefficient_le_of_mem (c0 : ℝ) (hc : 0 < c0) :
    ∃ κmax : ℝ, 0 < κmax ∧ ∀ κ ∈ Set.Ioc 0 κmax,
      ∃ K : ℝ, 0 < K ∧ ∀ (k : ℕ) {L : ℝ}, (2 : ℝ)^k ≤ L →
        ∀ {N : ℕ}, 0 < N → ∀ (word : List (TaylorTrimLeg N))
        (ps : List (TaylorTrimPatch N)), taylorTrimPatches word = some ps →
        ∀ p ∈ ps, ∀ (j : Fin N × Fin N) (i : Fin 3) (u ζ : ℂ), ‖ζ - 1‖ ≤ 1 / 96 →
        ∀ ρ : ℝ, 0 ≤ ρ →
        let n := word.length
        let m := (word.map (fun a => taylorJetDegree a.order)).sum
        let m' := ((p.word j i).map (fun a => taylorJetDegree a.order)).sum
        let s := ((2 : ℝ)^k)⁻¹
        let s' := ((2 : ℝ)^(k + 1))⁻¹
        let x := samplePoint L N p.anchor.point
        let d := nearestTaylorDisplacement L (p.anchor.displacement L p.moved)
        let ℓ := L / (2 : ℝ)^(k + 1)
        ‖ζ⁻¹ ^ (n / 2)‖ * (s' ^ ((n : ℝ) / 2 - 2) * s' ^ m') * ρ ^ n *
          Real.exp (κ * Real.sqrt (taylorWordDiameter L N (k + 1) (p.word j i))) *
            ‖u * (p.sign L * p.anchor.liftSign L p.moved *
              p.replacement.row c0 L N k p.moved.plus x d j *
              p.replacement.direction p.moved.plus d i)‖ ≤
          K * (‖u‖ * (s ^ ((n : ℝ) / 2 - 2) * s ^ m) * (7 * ρ / 8) ^ n *
            Real.exp (κ * Real.sqrt (taylorWordDiameter L N k word))) *
            taylorAnchorKernel (κ / 16) ℓ N (samplePoint ℓ N p.anchor.point) j := by
  obtain ⟨κmax, hκmax, h⟩ := norm_taylorTrimPatch_activity_le c0 hc
  refine ⟨κmax, hκmax, fun κ hκ => ?_⟩
  obtain ⟨K, hK, h⟩ := h κ hκ
  refine ⟨4 * K, by positivity, ?_⟩
  intro k L hL N hN word ps hpw p hp j i u ζ hζ ρ hρ
  dsimp only
  let n := word.length
  let m := (word.map (fun a => taylorJetDegree a.order)).sum
  let r := p.replacement.moment
  let s := ((2 : ℝ)^k)⁻¹
  let s' := ((2 : ℝ)^(k + 1))⁻¹
  let x := samplePoint L N p.anchor.point
  let d := nearestTaylorDisplacement L (p.anchor.displacement L p.moved)
  let A := p.sign L * p.anchor.liftSign L p.moved *
    p.replacement.row c0 L N k p.moved.plus x d j *
    p.replacement.direction p.moved.plus d i
  let E := Real.exp (κ * Real.sqrt (taylorWordDiameter L N k word))
  let E' := Real.exp (κ * Real.sqrt (taylorWordDiameter L N (k + 1) (p.word j i)))
  let ℓ := L / (2 : ℝ)^(k + 1)
  let H := taylorAnchorKernel (κ / 16) ℓ N (samplePoint ℓ N p.anchor.point) j
  let B := (s ^ ((n : ℝ) / 2 - 2) * s ^ m) * (7 * ρ / 8) ^ n
  have hstep : s' = s / 2 := by
    dsimp [s', s]
    rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hfactor :=
    rootedJetActivity_halve_valence_factor_le s (by dsimp [s]; positivity) ζ⁻¹
      (jetCarry_inverse_norm_le ζ hζ) ρ hρ n m
  rw [← hstep] at hfactor
  have hsource := (taylorTrimPatch_support word ps hpw p hp j i).1
  have hpatch := h k hL hN p j i
  dsimp only at hpatch
  rw [hsource] at hpatch
  change s'^r * E' * ‖A‖ ≤ K * E * H at hpatch
  have hm := taylorTrimPatch_totalOrder word ps hpw p hp j i
  rw [hm, pow_add s' m r, norm_mul u]
  change ‖ζ⁻¹ ^ (n / 2)‖ * (s' ^ ((n : ℝ) / 2 - 2) * (s'^m * s'^r)) * ρ^n *
    E' * (‖u‖ * ‖A‖) ≤
      4 * K * (‖u‖ * (s ^ ((n : ℝ) / 2 - 2) * s^m) * (7 * ρ / 8)^n * E) * H
  calc
    _ = (‖ζ⁻¹ ^ (n / 2)‖ * (s' ^ ((n : ℝ) / 2 - 2) * s'^m) * ρ^n) *
        (s'^r * E' * ‖A‖) * ‖u‖ := by ring
    _ ≤ (4 * B) * (K * E * H) * ‖u‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (by simpa only [B, mul_assoc] using hfactor) hpatch (by dsimp [s', E']; positivity)
          (by dsimp [B, s]; positivity)) (norm_nonneg u)
    _ = _ := by dsimp only [B]; ring

end TiltedIsing.Impl.Reference.GMT20Parameters
