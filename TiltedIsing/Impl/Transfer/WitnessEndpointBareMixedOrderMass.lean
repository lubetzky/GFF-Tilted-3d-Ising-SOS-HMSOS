-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareMixedDegreeMass
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # The branching count on the mixed marked and error degrees -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The root and discrepancy are distinct. Summing both placements
cancels the two factors from the connected tree count at every
nonlinear order. The degree sum can use any finite ordinary degree
cutoff and any nonnegative bound for the actual mixed masses
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedCountedOrder_le_of_degreeMass
    {r m : ℕ} (hr : 0 < r) (F : Finset ℕ)
    (A : Fin m → ℝ) (O : (root err : Fin (r + 1)) → Fin r → ℕ → ℝ)
    (hA : ∀ l, 0 ≤ A l) (hO : ∀ root err j k, 0 ≤ O root err j k)
    (a t Λ B : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) (hΛ : 0 ≤ Λ) (hreserve : a + 4 * t ≤ 1)
    (hB : ∀ root err : Fin (r + 1), err ≠ root →
      (∑ l, A l) * (∏ j, ∑ k ∈ F, O root err j k) ≤ B) :
    (∑ root : Fin (r + 1), ∑ err ∈ Finset.univ.erase root, ∑ l : Fin m,
      ∑ f : Fin r → {k // k ∈ F},
        jetKernelOneStepCountedBranching
          (root.insertNth (l.val + 1) (fun j => (f j).val + 2)) a t Λ *
          (A l * ∏ j, O root err j (f j).val)) ≤
      (4 * Λ ^ r * (1 / 2 : ℝ) ^ (r + 1)) * B := by
  let C := 4 / (((r : ℝ) + 1) * (r : ℝ)) * Λ ^ r * (1 / 2 : ℝ) ^ (r + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcount (f : Fin (r + 1) → ℕ) : jetKernelOneStepCountedBranching f a t Λ ≤ C := by
    have h := jetKernelOneStep_counted_branching_reserve f (by omega) a t Λ ha ht hΛ hreserve
    simpa only [C, jetKernelOneStepCountedBranching, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using h
  have hpair (root err : Fin (r + 1)) (he : err ≠ root) :
      (∑ l : Fin m, ∑ f : Fin r → {k // k ∈ F},
        jetKernelOneStepCountedBranching
          (root.insertNth (l.val + 1) (fun j => (f j).val + 2)) a t Λ *
          (A l * ∏ j, O root err j (f j).val)) ≤ C * B := by
    have hprod :
        (∑ f : Fin r → {k // k ∈ F}, ∏ j, O root err j (f j).val) =
          ∏ j, ∑ k ∈ F, O root err j k := by
      rw [← Fintype.prod_sum (fun j (k : {k // k ∈ F}) => O root err j k.val)]
      exact Finset.prod_congr rfl fun j _ => Finset.sum_coe_sort F _
    calc
      _ ≤ ∑ l : Fin m, ∑ f : Fin r → {k // k ∈ F},
          C * (A l * ∏ j, O root err j (f j).val) := by
        apply Finset.sum_le_sum
        intro l _
        apply Finset.sum_le_sum
        intro f _
        apply mul_le_mul_of_nonneg_right (hcount _)
        exact mul_nonneg (hA l) (Finset.prod_nonneg fun j _ => hO root err j _)
      _ = C * ((∑ l, A l) * ∏ j, ∑ k ∈ F, O root err j k) := by
        simp_rw [← Finset.mul_sum, hprod, ← Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB root err he) hC
  calc
    _ ≤ ∑ root : Fin (r + 1), ∑ _ ∈ Finset.univ.erase root, C * B := by
      apply Finset.sum_le_sum
      intro root _
      apply Finset.sum_le_sum
      intro err he
      exact hpair root err (Finset.ne_of_mem_erase he)
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hr)
      have hr₁ : (r : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [C]
      field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The positive counted envelope for the physical mixed bare rows is
summable over the branching orders. The majorant is linear in both the
anchored insertion norm and the single chart discrepancy. The root
retains its pivot-to-anchor weight (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedCountedMass_le_of_anchoredNorm
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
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
    (F : Finset ℕ) (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (b t Λ : ℝ) (hb : 0 ≤ b) (ht : 0 ≤ t) (hΛ : 0 ≤ Λ) (hreserve : b + 4 * t ≤ 1)
    (hsmall : Λ * max ‖X‖ ‖U‖ / 2 < 1) :
    let Γ := torusFirstStepModePeriodLattice T
    let coeff (l : Fin (2 * n)) (z : Fin (l.val + 1) → JetLeg × Q[Γ]) :=
      ∑ i : WitnessBareSiteWords n, if witnessBareSiteWord out i = List.ofFn z then
        witnessBareSiteCoefficient y (1 / Real.sqrt cut.cutoff.d.1)
          (Real.sqrt cut.cutoff.d.1) out Y i else 0
    let A (l : Fin (2 * n)) := (s ^ 2 * c₁ ^ (l.val + 1)) *
      ∑ z : Fin (l.val + 1) → JetLeg × Q[Γ],
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z j).2) *
          finiteVolumeJetBBFLineWeight Γ κ s
            (((-torusFirstStepModeCoordinates v : HexCoord) : Q[Γ]) - (z (pivot l)).2)) * ‖coeff l z‖
    let O {r : ℕ} (root err : Fin (r + 1)) (j : Fin r) (k : ℕ) :=
      finiteVolumeJetChartDegreeMass Γ (if root.succAbove j = err then X - U
        else if (root.succAbove j).val < err.val then X else U) k
    let M (k : ℕ) :=
      ∑ root : Fin ((k + 1) + 1), ∑ err ∈ Finset.univ.erase root, ∑ l : Fin (2 * n),
        ∑ f : Fin (k + 1) → {j // j ∈ F},
          jetKernelOneStepCountedBranching
            (root.insertNth (l.val + 1) (fun i => (f i).val + 2)) b t Λ *
            (A l * ∏ i, O root err i (f i).val)
    Summable M ∧ (∑' k, M k) ≤
      Λ * singleInsertionNorm out a c₀ x Y * ‖X - U‖ / (1 - Λ * max ‖X‖ ‖U‖ / 2) := by
  intro Γ coeff A O M
  let q := singleInsertionNorm out a c₀ x Y
  let H := max ‖X‖ ‖U‖
  let D := ‖X - U‖
  have hA (l : Fin (2 * n)) : 0 ≤ A l := by
    apply mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hc₁ _))
    exact Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)
      (Real.exp_pos _).le) (norm_nonneg _)
  have hO {r : ℕ} (root err : Fin (r + 1)) (j : Fin r) (k : ℕ) : 0 ≤ O root err j k :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hm (k : ℕ) : 0 ≤ M k := by
    refine Finset.sum_nonneg fun root _ => Finset.sum_nonneg fun err _ =>
      Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun f _ => ?_
    refine mul_nonneg ?_ (mul_nonneg (hA l) (Finset.prod_nonneg fun i _ => hO root err i _))
    unfold jetKernelOneStepCountedBranching
    positivity
  let G (k : ℕ) := (Λ * q * D) * (Λ * H / 2) ^ k
  have hMG (k : ℕ) : M k ≤ G k := by
    have h := witnessEndpoint_bareMixedCountedOrder_le_of_degreeMass (Nat.succ_pos k) F A O hA hO
      b t Λ (q * (D * H ^ k)) hb ht hΛ hreserve (fun root err hne => by
        simpa only [q, D, H, Nat.add_sub_cancel] using
          witnessEndpoint_bareMixedDegreeMass_le_of_anchoredNorm y cut out grid p Y hY
            x v hv base hbase a c₀ c₁ κ ℓ s hc₁ hc hκ hℓ hs ha pivot root err hne F X U)
    refine h.trans_eq ?_
    dsimp only [G]
    simp only [pow_succ, mul_pow, div_pow]
    ring
  have hH : 0 ≤ H := (norm_nonneg _).trans (le_max_left _ _)
  have hsmall₀ : 0 ≤ Λ * H / 2 := div_nonneg (mul_nonneg hΛ hH) (by norm_num)
  have hG : Summable G := (summable_geometric_of_lt_one hsmall₀ hsmall).mul_left _
  have hM : Summable M := hG.of_nonneg_of_le hm hMG
  refine ⟨hM, (hM.tsum_le_tsum hMG hG).trans_eq ?_⟩
  unfold G
  rw [tsum_mul_left, tsum_geometric_of_lt_one hsmall₀ hsmall]
  exact (div_eq_mul_inv (Λ * q * D) (1 - Λ * H / 2)).symm

end TiltedIsing.Impl.Transfer
