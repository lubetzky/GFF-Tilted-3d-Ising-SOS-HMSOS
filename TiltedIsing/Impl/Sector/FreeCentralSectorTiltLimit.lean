-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorTilt

import TiltedIsing.Impl.Sector.FreeCentralSectorAtom
import TiltedIsing.Impl.Sector.FreeCentralSectorPartition
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! # Reduction of the winding Laplace estimate to tilted partition sums -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open scoped BigOperators Classical Matrix

noncomputable section

/-- The summand of the discrete Gaussian transform before normalization. -/
def freeSectorGaussianTerm (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) (p : HexCoord) : ℝ :=
  let x : Fin 2 → ℝ := ![(p.1 : ℝ), (p.2 : ℝ)]
  Real.exp (-(x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x)) / 2 + t.1 * p.1 + t.2 * p.2)

/-- The unnormalized lattice sum in the proof of Lemma 5.41 [`lem:free-central-sector`]. -/
def freeSectorGaussianSum (T : RGTorusShape) (ρ : OpenDensitySimplex) (t : ℝ × ℝ) : ℝ :=
  ∑' p, freeSectorGaussianTerm T ρ t p

theorem freeSectorGaussianLaplace_eq_sum_ratio (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (t : ℝ × ℝ) :
    freeSectorGaussianLaplace T ρ t = freeSectorGaussianSum T ρ t / freeSectorGaussianSum T ρ 0 := by
  simp only [freeSectorGaussianLaplace, freeSectorGaussianSum, freeSectorGaussianTerm,
    Prod.fst_zero, Prod.snd_zero, zero_mul, add_zero]

/-- Statement — internal finite-size comparison for the proof of Lemma 5.41 [`lem:free-central-sector`].
The compact density set and shape bound come first. The error tolerance sets
one threshold for all attainable density-matched data. At each torus and
density, the same finite-size multiplier compares the centered partition
sum to the Gaussian sum at every real tilt in the fixed neighborhood,
including zero. -/
def FreeSectorTiltedPartitionAsymptoticStatement : Prop :=
  ∀ (K : Set OpenDensitySimplex), IsCompact K → ∀ shapeBound : ℝ,
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ,
      ∀ T : RGTorusShape, N₀ ≤ (T.scale : ℕ) → rgTorusShapeNorm T ≤ shapeBound →
        ∀ (counts : Fin 3 → ℕ),
          (∃ M : RGTorusPerfectEdgeMatching T,
            rgTorusPerfectMatchingOrientationCounts M = counts) →
          ∀ ρ : OpenDensitySimplex, ρ ∈ K →
            (∀ i, ρ.1 i = (counts i.rev : ℝ) / freeSectorVolume T) →
            ∃ a : ℝ, ∀ t : ℝ × ℝ, ‖t‖ ≤ r →
              |freeSectorCenteredPartition T ρ t - a * freeSectorGaussianSum T ρ t| ≤ ε

private theorem abs_intCast_le_sq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  by_cases h : z = 0
  · simp [h]
  have hi : (1 : ℤ) ≤ |z| := Int.add_one_le_iff.mpr (abs_pos.mpr h)
  have hr : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast hi
  calc
    _ ≤ |(z : ℝ)| * |(z : ℝ)| := le_mul_of_one_le_right (abs_nonneg _) hr
    _ = _ := by rw [abs_mul_abs_self, sq]

private theorem freeSectorGaussianSum_bounds {c : ℝ} (hc : 0 < c) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (T : RGTorusShape) (ρ : OpenDensitySimplex),
      (∀ x : Fin 2 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (freeSectorPrecision T ρ *ᵥ x)) →
      ∀ t : ℝ × ℝ, ‖t‖ ≤ c / 4 → 1 ≤ freeSectorGaussianSum T ρ t ∧
        freeSectorGaussianSum T ρ t ≤ D := by
  let g (z : ℤ) := Real.exp (-(c / 4) * |(z : ℝ)|)
  let bound (p : HexCoord) := g p.1 * g p.2
  have hg : Summable g := by
    apply summable_int_iff_summable_nat_and_neg.mpr
    have hn : Summable (fun n : ℕ => Real.exp ((n : ℝ) * -(c / 4))) :=
      Real.summable_exp_nat_mul_iff.mpr (by linarith)
    exact ⟨by simpa only [g, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      mul_comm] using hn,
      by simpa only [g, Int.cast_neg, Int.cast_natCast, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm] using hn⟩
  have hb : Summable bound :=
    hg.mul_of_nonneg hg (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  refine ⟨∑' p, bound p, ?_, ?_⟩
  · simpa [g, bound] using hb.le_tsum (0 : HexCoord) (fun p _ => by dsimp [bound, g]; positivity)
  intro T ρ hprec t ht
  have hnonneg (p : HexCoord) : 0 ≤ freeSectorGaussianTerm T ρ t p := Real.exp_nonneg _
  have hterm (p : HexCoord) : freeSectorGaussianTerm T ρ t p ≤ bound p := by
    have hQ := hprec ![(p.1 : ℝ), (p.2 : ℝ)]
    have hcoords := norm_prod_le_iff.mp ht
    have htilt (u : ℝ) (z : ℤ) (hu : ‖u‖ ≤ c / 4) :
        u * (z : ℝ) ≤ (c / 4) * |(z : ℝ)| :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using hu) (abs_nonneg _))
    dsimp [freeSectorGaussianTerm, bound, g]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hQ ⊢
    have hsize := mul_le_mul_of_nonneg_left
      (add_le_add (abs_intCast_le_sq p.1) (abs_intCast_le_sq p.2)) hc.le
    rw [sq, sq] at hsize
    linarith [htilt t.1 p.1 hcoords.1, htilt t.2 p.2 hcoords.2]
  have hs : Summable (freeSectorGaussianTerm T ρ t) :=
    hb.of_nonneg_of_le hnonneg hterm
  exact ⟨by simpa [freeSectorGaussianSum, freeSectorGaussianTerm, dotProduct, Fin.sum_univ_two,
    HexCoord] using hs.le_tsum (0 : HexCoord) (fun p _ => hnonneg p),
    by simpa only [freeSectorGaussianSum] using hs.tsum_le_tsum hterm hb⟩

private theorem abs_ratio_sub_ratio_le {Z Z₀ G G₀ a b D δ : ℝ}
    (hb : 0 < b) (hZ₀ : b ≤ Z₀) (hG₀ : 1 ≤ G₀) (hG : 0 ≤ G)
    (hD : G ≤ D) (hδ : 0 ≤ δ) (hz : |Z - a * G| ≤ δ)
    (hz₀ : |Z₀ - a * G₀| ≤ δ) :
    |Z / Z₀ - G / G₀| ≤ δ * (1 + D) / b := by
  have hZpos := hb.trans_le hZ₀
  have hGpos : 0 < G₀ := zero_lt_one.trans_le hG₀
  have hGdiv : 0 ≤ G / G₀ := div_nonneg hG hGpos.le
  have hGdiv' : G / G₀ ≤ D := (div_le_self hG hG₀).trans hD
  have heq : Z / Z₀ - G / G₀ =
      ((Z - a * G) - (G / G₀) * (Z₀ - a * G₀)) / Z₀ := by
    field_simp [hZpos.ne', hGpos.ne']
    ring
  rw [heq, abs_div, abs_of_pos hZpos]
  calc
    _ ≤ (|Z - a * G| + (G / G₀) * |Z₀ - a * G₀|) / Z₀ := by
      refine div_le_div_of_nonneg_right ?_ hZpos.le
      simpa only [sub_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg hGdiv] using
        abs_sub_le (Z - a * G) 0 ((G / G₀) * (Z₀ - a * G₀))
    _ ≤ (δ + D * δ) / Z₀ := div_le_div_of_nonneg_right
      (add_le_add hz (mul_le_mul hGdiv' hz₀ (abs_nonneg _) (hGdiv.trans hGdiv'))) hZpos.le
    _ = δ * (1 + D) / Z₀ := by ring
    _ ≤ δ * (1 + D) / b :=
      div_le_div_of_nonneg_left (mul_nonneg hδ (by linarith [hG.trans hD])) hb hZ₀

/-- Statement — the proof of Lemma 5.41 [`lem:free-central-sector`]. The tilted finite-size comparison
implies the uniform Laplace estimate. The proved absolute normalization
bounds the denominator, and ellipticity gives a common Gaussian sum bound.
Both bounds hold for the same compact set and shape bound. -/
theorem freeSectorLaplaceStatement_of_tiltedPartition
    (hpart : FreeSectorTiltedPartitionAsymptoticStatement) : FreeSectorLaplaceStatement := by
  intro K hK shapeBound
  obtain ⟨r, hr, hpart⟩ := hpart K hK shapeBound
  obtain ⟨c, _, hc, _, hprec⟩ := freeSectorPrecisionStatement K hK shapeBound
  obtain ⟨D, hD, hgauss⟩ := freeSectorGaussianSum_bounds hc
  obtain ⟨b, hb, N₁, hlower⟩ := freeCanonicalNormalizationLowerStatement K hK shapeBound
  refine ⟨min r (c / 4), lt_min hr (by linarith), ?_⟩
  intro ε hε
  let δ := ε * b / (1 + D)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N₂, hpart⟩ := hpart δ hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro T hN hshape counts hk ρ hρ hcounts t ht
  obtain ⟨a, ha⟩ := hpart T ((le_max_right _ _).trans hN) hshape counts hk ρ hρ hcounts
  have hZ := hlower (T.scale : ℕ) ((le_max_left _ _).trans hN) T rfl hshape counts hk ρ hρ hcounts
  have hZ₀ : b ≤ freeSectorCenteredPartition T ρ 0 := by
    simp only [freeSectorCenteredPartition, Prod.fst_zero, Prod.snd_zero, zero_mul,
      add_zero, sub_zero, freeSectorTiltedPartition_zero, Real.exp_neg]
    rw [← div_eq_inv_mul, le_div_iff₀ (Real.exp_pos _)]
    exact hZ
  have hcQ (x : Fin 2 → ℝ) := (hprec T hshape ρ hρ x).1
  have hG₀ := (hgauss T ρ hcQ 0 (by simpa using (show 0 ≤ c / 4 by positivity))).1
  have hGt := hgauss T ρ hcQ t (ht.trans (min_le_right _ _))
  have hAt := ha t (ht.trans (min_le_left _ _))
  have hA₀ := ha 0 (by simpa using hr.le)
  rw [freeSectorCenteredLaplace_eq_partition_ratio, freeSectorGaussianLaplace_eq_sum_ratio]
  have herr := abs_ratio_sub_ratio_le hb hZ₀ hG₀ (zero_le_one.trans hGt.1) hGt.2 hδ.le hAt hA₀
  have heq : δ * (1 + D) / b = ε := by
    dsimp [δ]
    field_simp [hb.ne', show 1 + D ≠ 0 by linarith]
  exact herr.trans_eq heq

/-- The free central atom follows from the one remaining comparison of
the actual tilted partition sums with their Gaussian finite-size formula. -/
theorem freeCentralSectorMassStatement_of_tiltedPartition
    (hpart : FreeSectorTiltedPartitionAsymptoticStatement) : FreeCentralSectorMassStatement :=
  freeCentralSectorMassStatement_of_inputs ⟨freeSectorLaplaceStatement_of_tiltedPartition hpart⟩

end

end TiltedIsing.Impl.RG

end
