-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareQuotientRows
import Mathlib.Tactic

/-! # Summing the actual input degree masses in the marked chart difference -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem ordinaryErrorDegreeProduct_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r : ℕ}
    (err : Fin r) (F : Finset ℕ) (X U : FiniteVolumeJetChart Γ) :
    let u (j : Fin r) := if j = err then X - U else if j < err then X else U
    (∏ j, ∑ n ∈ F, finiteVolumeJetChartDegreeMass Γ (u j) n) ≤
      ‖X - U‖ * max ‖X‖ ‖U‖ ^ (r - 1) := by
  intro u
  let A (j : Fin r) := ∑ n ∈ F, finiteVolumeJetChartDegreeMass Γ (u j) n
  have hnon (j : Fin r) (n : ℕ) : 0 ≤ finiteVolumeJetChartDegreeMass Γ (u j) n :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hA (j : Fin r) : A j ≤ ‖u j‖ := by
    obtain ⟨hs, he⟩ := finiteVolumeJetChartDegreeMass_tsum Γ (u j)
    exact (hs.sum_le_tsum F fun n _ => hnon j n).trans_eq he
  have hApos (j : Fin r) : 0 ≤ A j := Finset.sum_nonneg fun n _ => hnon j n
  have hordinary (j : Fin r) (hj : j ≠ err) : A j ≤ max ‖X‖ ‖U‖ := by
    refine (hA j).trans ?_
    simp only [u, ite_eq_right hj]
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  have herror : A err ≤ ‖X - U‖ := by simpa only [u, ite_true] using hA err
  change (∏ j, A j) ≤ _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ err)]
  refine mul_le_mul herror ?_ (Finset.prod_nonneg fun j _ => hApos j) (norm_nonneg _)
  calc
    _ ≤ ∏ _ ∈ Finset.univ.erase err, max ‖X‖ ‖U‖ :=
      Finset.prod_le_prod₀ (fun j _ => hApos j)
        (fun j hj => hordinary j (Finset.ne_of_mem_erase hj))
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ err),
      Finset.card_univ, Fintype.card_fin]

set_option backward.isDefEq.respectTransparency false in
/-- The degree masses of the signed physical root and of all ordinary
rows in one mixed bare term sum with exactly one chart discrepancy
factor. For the root the bound retains the distance from the chosen
pivot to the marked position. The scalar coefficient shares the same
input budget through the pivot estimate (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedDegreeMass_le_of_anchoredNorm
    {T : RGTorusShape} {n d r : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (v : HexCoord)
    (hv : (v : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ s : ℝ) (hc₁ : 0 ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hs : 0 < s)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a)
    (pivot : (l : Fin (2 * n)) → Fin (l.val + 1))
    (root err : Fin (r + 1)) (hne : err ≠ root) (F : Finset ℕ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T)) :
    let Γ := torusFirstStepModePeriodLattice T
    let u (j : Fin r) := if root.succAbove j = err then X - U
      else if (root.succAbove j).val < err.val then X else U
    let coeff (l : Fin (2 * n)) (z : Fin (l.val + 1) → JetLeg × Q[Γ]) :=
      ∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
        witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) out Y i else 0
    let mass (l : Fin (2 * n)) :=
      ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
          finiteVolumeJetBBFLineWeight Γ κ s
            (((-torusFirstStepModeCoordinates v : HexCoord) : Q[Γ]) - (z (pivot l)).2)) * ‖coeff l z‖
    (∑ l : Fin (2 * n), (s ^ 2 * c₁ ^ (l.val + 1)) * mass l) *
      (∏ j, ∑ m ∈ F, finiteVolumeJetChartDegreeMass Γ (u j) m) ≤
      singleInsertionNorm out a c₀ x Y * (‖X - U‖ * max ‖X‖ ‖U‖ ^ (r - 1)) := by
  intro Γ u coeff mass
  let A := ∑ l : Fin (2 * n), (s ^ 2 * c₁ ^ (l.val + 1)) * mass l
  have hA : A ≤ singleInsertionNorm out a c₀ x Y := by
    have h := witnessEndpoint_bareQuotientRows_pivot_le_of_anchoredNorm y cut out grid p Y hY
      x v hv base hbase a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha pivot
    change ‖(monomialBasis n).coord ∅ Y‖ + A ≤ _ at h
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans h
  have hApos : 0 ≤ A := by
    apply Finset.sum_nonneg
    intro l _
    apply mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hc₁ _))
    exact Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) (norm_nonneg _)
  have huPos : 0 ≤ ∏ j, ∑ m ∈ F, finiteVolumeJetChartDegreeMass Γ (u j) m :=
    Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun m _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨e, he⟩ : ∃ e : Fin r, root.succAbove e = err := by
    induction err using root.succAboveCases
    · exact (hne rfl).elim
    · exact ⟨_, rfl⟩
  have hu : u = fun j => if j = e then X - U else if j < e then X else U := by
    funext j
    have hlt : (root.succAbove j).val < (root.succAbove e).val ↔ j < e :=
      Fin.succAbove_lt_succAbove_iff
    simp only [u, ← he, Fin.succAbove_inj, hlt]
  have hproduct : (∏ j, ∑ m ∈ F, finiteVolumeJetChartDegreeMass Γ (u j) m) ≤
      ‖X - U‖ * max ‖X‖ ‖U‖ ^ (r - 1) := by
    rw [hu]
    exact ordinaryErrorDegreeProduct_le Γ e F X U
  exact mul_le_mul hA hproduct huPos (hApos.trans hA)

end TiltedIsing.Impl.Transfer
