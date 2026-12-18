-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesQuotientGeometry
public import TiltedIsing.Impl.RG.RGBerezin
import TiltedIsing.Impl.RG.InfraredCovarianceLatticeSum
import Mathlib.Tactic

/-! # A uniform profile for pinned exterior positions -/

public section
namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal

/-- A reserved spatial exponent supplies a common pin profile for every
external leg. The same upper cost pays the unpinned leg. -/
theorem torusFirstTrees_pin_le_of_reservedExternalRow
    {X : Type*} [Fintype X] (cost : X → ℝ) (f : X → ℂ)
    (a ε B : ℝ)
    (hB : (∑ i, ‖f i‖ * Real.exp ((a + ε) * cost i)) ≤ B)
    (x : X) :
    ‖f x‖ * Real.exp (a * cost x) ≤ B * Real.exp (-ε * cost x) := by
  have h := (Finset.single_le_sum (f := fun i => ‖f i‖ * Real.exp ((a + ε) * cost i))
    (fun i _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ x)).trans hB
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [mul_assoc, ← Real.exp_add, show (a + ε) * cost x + -ε * cost x = a * cost x by ring]

/-- The common pin profile has a fixed row sum on every quotient. The
bound counts both colours and uses a shortest representative of each
quotient displacement (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_pinProfile_uniform_row (ε : ℝ) (hε : 0 < ε) :
    ∃ L : ℝ≥0∞, L ≠ ⊤ ∧ ∀ (T : RGTorusShape)
      (root : QuotientHexVertex (rgPeriodLattice T.basis)),
        (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
          ENNReal.ofReal (Real.exp (-ε * torusFirstTreesQuotientEdgeCost
            (rgPeriodLattice T.basis) root.1 x.1))) ≤ L := by
  classical
  let f (x : HexCoord) := Real.exp (-ε * Real.sqrt (momentumNorm (x.1, x.2)))
  obtain ⟨_, _, hsum⟩ := infrared_exp_sqrt_lattice_sum ε 1 hε zero_lt_one
  have hf' : Summable f := by simpa [f] using (hsum 1 zero_lt_one le_rfl).1
  refine ⟨ENNReal.ofReal (2 * ∑' x, f x), ENNReal.ofReal_ne_top, ?_⟩
  intro T root
  let Γ := rgPeriodLattice T.basis
  let Q := HexCoord ⧸ Γ
  let g (q : Q) := Real.exp (-ε * torusFirstTreesQuotientEdgeCost Γ root.1 q)
  have hmin : ∀ q : Q, ∃ x : HexCoord,
      (x : Q) = root.1 - q ∧
      infraredTorusDistance Γ (root.1 - q) = momentumNorm (x.1, x.2) :=
    fun q => infraredTorusDistance_attained Γ (root.1 - q)
  choose lift hproj hdist using hmin
  have hI : Function.Injective lift := by
    intro p q h
    apply (Equiv.subLeft root.1).injective
    exact (hproj p).symm.trans ((congrArg (fun x : HexCoord => (x : Q)) h).trans (hproj q))
  have hle (q : Q) : g q ≤ f (lift q) := by
    unfold g f torusFirstTreesQuotientEdgeCost
    rw [hdist]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hε.le)
    exact Real.sqrt_le_sqrt (by linarith)
  have hQ : (∑ q : Q, g q) ≤ ∑' x : HexCoord, f x := by
    calc
      _ ≤ ∑ q : Q, f (lift q) := Finset.sum_le_sum fun q _ => hle q
      _ = ∑ x ∈ Finset.univ.image lift, f x := by
        rw [Finset.sum_image]
        exact fun _ _ _ _ h => hI h
      _ ≤ _ := hf'.sum_le_tsum _ (fun x _ => (Real.exp_pos _).le)
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun x _ => (Real.exp_pos _).le)]
  apply ENNReal.ofReal_le_ofReal
  have hcolour : (∑ x : QuotientHexVertex Γ, g x.1) = 2 * ∑ q : Q, g q := by
    have hu : @Finset.univ (QuotientHexVertex Γ) (rgBerezinVertexFintype T) =
        @Finset.univ (Q × Bool) (instFintypeProd Q Bool) := by
      ext x
      simp
    rw [hu, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul, Finset.mul_sum]
  rw [hcolour]
  exact mul_le_mul_of_nonneg_left hQ (by norm_num)

end TiltedIsing.Impl.RG
