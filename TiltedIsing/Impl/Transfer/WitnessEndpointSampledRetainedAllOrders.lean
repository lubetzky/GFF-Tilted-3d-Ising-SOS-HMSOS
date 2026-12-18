-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointSampledRetainedSiteMass
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLinearChart
import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # Counting retained selections including the one-vertex order -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem retainedCanonicalCount_le_counted {k : ℕ}
    (d : Fin k → ℕ) (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (W : (i : Fin k) → (Fin (d i + 2) → Bool) → ℝ≥0∞) :
    (∑ e : {e // e ∈ jetKernelOneStepRetainedBox d},
      ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        ∑ b : JetKernelOneStepColorFiber d e.val S,
          ENNReal.ofReal ((4 * lam ^ (k - 1) / (k.factorial : ℝ)) *
            (Nat.card (JetKernelOneStepAssignedWickTrees
              (fun i => d i + 2 - e.val i)) : ℝ) *
            (∏ i, a ^ e.val i * τ ^ (d i + 2 - e.val i))) *
          ∏ i, W i (b.val i)) ≤
      ENNReal.ofReal (jetKernelOneStepCountedBranching (fun i => d i + 2) a τ lam) *
        ∏ i, ∑ b, W i b := by
  let E := jetKernelOneStepRetainedBox d
  let C := 4 * lam ^ (k - 1) / (k.factorial : ℝ)
  let A (e : Fin k → ℕ) :=
    (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => d i + 2 - e i)) : ℝ) *
      ∏ i, a ^ e i * τ ^ (d i + 2 - e i)
  have hc : 0 ≤ C := by dsimp [C]; positivity
  have hA (e) : 0 ≤ A e := by dsimp [A]; positivity
  let P := ∏ i, ∑ b, W i b
  have hcolor (e : {e // e ∈ E})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ b : JetKernelOneStepColorFiber d e.val S, ∏ i, W i (b.val i)) ≤ P := by
    let f (b : (i : Fin k) → Fin (d i + 2) → Bool) := ∏ i, W i (b i)
    change (∑ b : JetKernelOneStepColorFiber d e.val S, f b.val) ≤ P
    refine (Finset.sum_le_sum_of_injOn (g := f) Subtype.val
      (fun _ _ _ _ h => Subtype.ext h) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => le_rfl) (fun _ _ _ => bot_le)).trans_eq ?_
    exact (Finset.prod_univ_sum (fun i => (Finset.univ : Finset (Fin (d i + 2) → Bool))) W).symm
  calc
    _ ≤ ∑ e : {e // e ∈ E},
          ENNReal.ofReal (C * A e.val) *
            ((Fintype.card (JetKernelOneStepSelections (fun i => d i + 2) e.val) : ℝ≥0∞) * P) := by
      apply Finset.sum_le_sum
      intro e _
      simp only [A, C, mul_assoc, ← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ bot_le
      exact (Finset.sum_le_sum fun S _ => hcolor e S).trans_eq (by simp [nsmul_eq_mul])
    _ = ENNReal.ofReal (C * ∑ e ∈ E,
          A e * ∏ i, ((d i + 2).choose (e i) : ℝ)) * P := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun e _ =>
        mul_nonneg hc (mul_nonneg (hA e) (by positivity))), Finset.sum_mul]
      rw [Finset.sum_subtype E (fun _ => Iff.rfl)]
      apply Finset.sum_congr rfl
      intro e _
      rw [jetKernelOneStepSelections_card, ← ENNReal.ofReal_natCast, ← mul_assoc,
        ← ENNReal.ofReal_mul (mul_nonneg hc (hA e.val))]
      congr 2
      push_cast
      ring
    _ = _ := by
      congr 2
      dsimp only [jetKernelOneStepCountedBranching, C, E, jetKernelOneStepRetainedBox]
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      simp only [A, Finset.prod_mul_distrib]
      ring

private theorem sampledCountedSingle_le (f : ℕ) (a τ lam : ℝ)
    (ha : 0 ≤ a) (hτ : 0 ≤ τ) :
    jetKernelOneStepCountedBranching (fun _ : Fin 1 => f) a τ lam ≤ 4 * (a + τ) ^ f := by
  unfold jetKernelOneStepCountedBranching
  simp only [Nat.sub_self, pow_zero, Nat.factorial_one, Nat.cast_one,
    div_one, mul_one, Fin.prod_univ_one]
  let E := Fintype.piFinset (fun _ : Fin 1 => Finset.range (f + 1))
  change 4 * (∑ e ∈ E, (Nat.card (JetKernelOneStepAssignedWickTrees
    (fun i => f - e i)) : ℝ) * (((f.choose (e 0) : ℝ) * a ^ e 0) * τ ^ (f - e 0))) ≤ 4 * (a + τ) ^ f
  have hsum : (∑ e ∈ E, (f.choose (e 0) : ℝ) * a ^ e 0 * τ ^ (f - e 0)) =
      (a + τ) ^ f := by
    rw [add_pow]
    refine Finset.sum_bij (fun e _ => e 0)
      (fun e he => (Fintype.mem_piFinset.mp he) 0)
      (fun e _ e' _ h => by funext i; simpa only [Subsingleton.elim i (0 : Fin 1)] using h)
      (fun j hj => ⟨fun _ => j, Fintype.mem_piFinset.mpr (fun _ => hj), rfl⟩) ?_
    intro e _
    ring
  calc
    _ ≤ 4 * (∑ e ∈ E, (f.choose (e 0) : ℝ) * a ^ e 0 * τ ^ (f - e 0)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro e _
      refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans_eq (one_mul _)
      exact_mod_cast jetKernelOneStep_single_assignment_count (fun i : Fin 1 => f - e i)
    _ = 4 * (a + τ) ^ f := by rw [hsum]

/-- The numerical factor for one marked order, including the single
vertex order at `r = 0`. -/
@[expose] noncomputable def witnessEndpointSampledOrderFactor (r : ℕ) (Λ a τ : ℝ) : ℝ :=
  if r = 0 then 4 * (a + τ) ^ 2 else
    4 / (((r + 1 : ℕ) : ℝ) * (r : ℝ)) * Λ ^ r * (1 / 2 : ℝ) ^ (r + 1)

private theorem sampledCountedBranching_le {r : ℕ} (d : Fin (r + 1) → ℕ)
    (a τ Λ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hreserve : a + 4 * τ ≤ 1) :
    jetKernelOneStepCountedBranching (fun i => d i + 2) a τ Λ ≤
      witnessEndpointSampledOrderFactor r Λ a τ := by
  cases r with
  | zero =>
    rw [show (fun i => d i + 2) = fun _ => d 0 + 2 from
      funext (fun i => by rw [Fin.fin_one_eq_zero i])]
    refine (sampledCountedSingle_le (d 0 + 2) a τ Λ ha hτ).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact pow_le_pow_of_le_one (add_nonneg ha hτ) (by linarith) (by omega)
  | succ r =>
    simpa only [witnessEndpointSampledOrderFactor, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel, jetKernelOneStepCountedBranching] using
      jetKernelOneStep_counted_branching_reserve (fun i => d i + 2)
        (by omega) a τ Λ ha hτ hΛ hreserve

/-- The signed sample coefficients obey the same canonical summation for
all orders. For a single input the bound is the binomial reserve for
carry and same-vertex contractions (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sampledRetainedCoefficients_weightedMass_le_of_allSectorBounds
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r m d n : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (idx : JetLeg × Q[Γ] → Fin m)
    (c mark : FiniteVolumeBBFSiteWordIndex Γ d → ℂ) (t : ℂ)
    (W : FiniteVolumeBBFSiteWordIndex Γ n → ℝ) (hW : ∀ i, 0 ≤ W i)
    (a τ Λ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hΛ : 0 ≤ Λ) (hreserve : a + 4 * τ ≤ 1)
    (B : (root i : Fin (r + 1)) → (k : Fin (2 * d)) → (Fin (k.val + 2) → Bool) → ℝ≥0∞) :
    let term (root : Fin (r + 1)) (z : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
        (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) :=
      (witnessEndpointSampledRetainedRow Γ C idx idx c mark root t z).elim 0
        (fun (j, u) => W j * ‖u‖)
    let fac := ‖((r + 1).factorial : ℂ)⁻¹‖
    (∀ (root : Fin (r + 1)) (f : Fin (r + 1) → Fin (2 * d))
        (e : {e // e ∈ jetKernelOneStepRetainedBox (fun i => (f i).val)})
        (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
        (b : JetKernelOneStepColorFiber (fun i => (f i).val) e.val S),
      ENNReal.ofReal (fac *
        ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
            (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b.val},
          term root ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
            ⟨f, ⟨e, S⟩, y.val⟩)) ≤
      ENNReal.ofReal ((4 * Λ ^ r / ((r + 1).factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees
          (fun i => (f i).val + 2 - e.val i)) : ℝ) *
        (∏ i, a ^ e.val i * τ ^ ((f i).val + 2 - e.val i))) *
        ∏ i, B root i (f i) (b.val i)) →
    ENNReal.ofReal (∑ i, W i *
      ‖witnessEndpointSampledRetainedCoefficients Γ C idx idx (r := r) c mark t i‖) ≤
      ENNReal.ofReal (witnessEndpointSampledOrderFactor r Λ a τ) *
      ∑ root, ∏ i, ∑ k, ∑ b, B root i k b := by
  intro term fac hsector
  have hnonneg (root : Fin (r + 1)) (z : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) : 0 ≤ term root z := by
    unfold term
    cases witnessEndpointSampledRetainedRow Γ C idx idx (n := n) c mark root t z with
    | none => exact le_rfl
    | some j => exact mul_nonneg (hW _) (norm_nonneg _)
  have hroot (root : Fin (r + 1)) :
      ENNReal.ofReal (fac * ∑ z, term root z) ≤
        ENNReal.ofReal (witnessEndpointSampledOrderFactor r Λ a τ) *
        ∏ i, ∑ k, ∑ b, B root i k b := by
    rw [witnessEndpoint_sampledRetainedMass_eq_canonical Γ C idx c mark root t W, Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (norm_nonneg _)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    rw [Finset.prod_univ_sum (fun _ => Finset.univ)
      (fun i k => ∑ b, B root i k b), Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ => ?_
    have hpartial := retainedCanonicalCount_le_counted
      (fun i => (f i).val) a τ Λ ha hτ hΛ (fun i => B root i (f i))
    simp only [Nat.add_sub_cancel] at hpartial
    refine le_trans ?_ (hpartial.trans (mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (sampledCountedBranching_le
        (fun i => (f i).val) a τ Λ ha hτ hΛ hreserve)) bot_le))
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    refine Finset.sum_le_sum fun S _ => ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun _ _ =>
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ => hnonneg _ _))]
    exact Finset.sum_le_sum fun b _ => hsector root f e S b
  apply (ENNReal.ofReal_le_ofReal
    (witnessEndpoint_sampledRetainedCoefficients_weightedMass_le
      Γ C idx idx c mark t W hW)).trans
  change ENNReal.ofReal (fac * ∑ root, ∑ z, term root z) ≤ _
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun root _ => mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun z _ => hnonneg root z)),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun root _ => hroot root

end TiltedIsing.Impl.Transfer
