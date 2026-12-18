-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorThetaPartition
public import TiltedIsing.Impl.Sector.FreeCentralSectorTiltLimit

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Translation and summability of the winding Gaussian -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge Matrix

noncomputable section

/-- The summand of a winding lattice Gaussian with a real center. -/
def freeSectorShiftedGaussianTerm (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (m : ℝ × ℝ) (p : HexCoord) : ℝ :=
  let x : Fin 2 → ℝ := ![(p.1 : ℝ) - m.1, (p.2 : ℝ) - m.2]
  Real.exp (-(x ⬝ᵥ (Q *ᵥ x)) / 2)

private theorem abs_int_le_sq (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  by_cases h : z = 0
  · simp [h]
  have hz : (1 : ℝ) ≤ |(z : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |z| from Int.add_one_le_iff.mpr (abs_pos.mpr h))
  rw [← sq_abs, sq]
  exact le_mul_of_one_le_right (abs_nonneg _) hz

private theorem int_exp_abs_summable {d : ℝ} (hd : 0 < d) :
    Summable (fun z : ℤ => Real.exp (-d * |(z : ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  have hn : Summable (fun n : ℕ => Real.exp ((n : ℝ) * -d)) :=
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr hd)
  exact ⟨by simpa [mul_comm] using hn, by simpa [mul_comm] using hn⟩

/-- A summable bound shared by the winding Gaussian terms when the
precision has a common lower bound and the centers stay bounded. -/
theorem freeSectorShiftedGaussianTerm_domination {c R : ℝ} (hc : 0 < c) :
    ∃ g : HexCoord → ℝ, Summable g ∧ ∀ (Q : Matrix (Fin 2) (Fin 2) ℝ),
      (∀ x : Fin 2 → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) →
      ∀ m : ℝ × ℝ, ‖m‖ ≤ R → ∀ p : HexCoord,
        ‖freeSectorShiftedGaussianTerm Q m p‖ ≤ g p := by
  let f (z : ℤ) := Real.exp (-(c / 4) * |(z : ℝ)|)
  let g (p : HexCoord) := Real.exp (c * R ^ 2) * (f p.1 * f p.2)
  have hf : Summable f := int_exp_abs_summable (by positivity)
  have hg : Summable g :=
    (hf.mul_of_nonneg hf (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)).mul_left _
  refine ⟨g, hg, fun Q hQ m hm p => ?_⟩
  have hm₁ : |m.1| ≤ R := by simpa using (norm_prod_le_iff.mp hm).1
  have hm₂ : |m.2| ≤ R := by simpa using (norm_prod_le_iff.mp hm).2
  have hm₁sq : m.1 ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hm₁ _
  have hm₂sq : m.2 ^ 2 ≤ R ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hm₂ _
  let x : Fin 2 → ℝ := ![(p.1 : ℝ) - m.1, (p.2 : ℝ) - m.2]
  have he : c * (((p.1 : ℝ) - m.1) ^ 2 + ((p.2 : ℝ) - m.2) ^ 2) ≤
      x ⬝ᵥ (Q *ᵥ x) := by
    simpa only [x, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      sq] using hQ x
  have hhalf (z : ℤ) (u : ℝ) (hu : u ^ 2 ≤ R ^ 2) :
      c * |(z : ℝ)| / 2 - c * R ^ 2 ≤ c * ((z : ℝ) - u) ^ 2 := by
    nlinarith only [mul_le_mul_of_nonneg_left (abs_int_le_sq z) hc.le,
      mul_le_mul_of_nonneg_left hu hc.le, mul_nonneg hc.le (sq_nonneg ((z : ℝ) - 2 * u))]
  change ‖Real.exp (-(x ⬝ᵥ (Q *ᵥ x)) / 2)‖ ≤ g p
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
  dsimp [g, f]
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  linarith only [he, hhalf p.1 m.1 hm₁sq, hhalf p.2 m.2 hm₂sq]

/-- The nested lattice sum for the theta factor can also be summed
on the product lattice. -/
theorem freeSectorShiftedGaussianSum_eq_tsum (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (m : ℝ × ℝ) :
    freeSectorShiftedGaussianSum T ρ m =
      ∑' p : HexCoord, freeSectorShiftedGaussianTerm (freeSectorPrecision T ρ) m p := by
  obtain ⟨c, _, hc, _, hprec⟩ :=
    freeSectorPrecisionStatement {ρ} isCompact_singleton (rgTorusShapeNorm T)
  obtain ⟨g, hg, hbound⟩ := freeSectorShiftedGaussianTerm_domination (R := ‖m‖) hc
  have hs : Summable (freeSectorShiftedGaussianTerm (freeSectorPrecision T ρ) m) :=
    hg.of_norm_bounded (hbound _ (fun x => (hprec T le_rfl ρ rfl x).1) m le_rfl)
  calc
    _ = ∑' p : ℤ × ℤ, freeSectorShiftedGaussianTerm (freeSectorPrecision T ρ) m (p.2, p.1) :=
      hs.prod_symm.tsum_prod.symm
    _ = _ := (Equiv.prodComm ℤ ℤ).tsum_eq _

/-- Translating the center by an integral winding leaves the lattice
sum unchanged. -/
theorem freeSectorShiftedGaussianSum_add_int (T : RGTorusShape) (ρ : OpenDensitySimplex)
    (m : ℝ × ℝ) (q : HexCoord) :
    freeSectorShiftedGaussianSum T ρ (m + realHex q) =
      freeSectorShiftedGaussianSum T ρ m := by
  rw [freeSectorShiftedGaussianSum_eq_tsum, freeSectorShiftedGaussianSum_eq_tsum]
  let e : HexCoord ≃ HexCoord := Equiv.addRight (-q)
  rw [← e.tsum_eq (freeSectorShiftedGaussianTerm (freeSectorPrecision T ρ) m)]
  refine tsum_congr fun p => ?_
  change freeSectorShiftedGaussianTerm (freeSectorPrecision T ρ) (m + realHex q) p =
    freeSectorShiftedGaussianTerm (freeSectorPrecision T ρ) m (p + -q)
  have hx : (![↑p.1 - (m + realHex q).1, ↑p.2 - (m + realHex q).2] : Fin 2 → ℝ) =
      ![↑(p + -q).1 - m.1, ↑(p + -q).2 - m.2] := by
    ext i
    fin_cases i <;> simp [realHex] <;> ring
  unfold freeSectorShiftedGaussianTerm
  rw [hx]

/-- At the origin the shifted lattice sum is the Gaussian normalization
used in the centered transform. -/
theorem freeSectorShiftedGaussianSum_zero (T : RGTorusShape) (ρ : OpenDensitySimplex) :
    freeSectorShiftedGaussianSum T ρ 0 = freeSectorGaussianSum T ρ 0 := by
  rw [freeSectorShiftedGaussianSum_eq_tsum]
  simp [freeSectorGaussianSum, freeSectorGaussianTerm, freeSectorShiftedGaussianTerm]

end

end TiltedIsing.Impl.RG

end
