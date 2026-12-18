-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFRescaledInput
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFVacuum
import TiltedIsing.Impl.RG.JetKernelOneStepAbstractSelf
import Mathlib.Tactic

/-! # The vacuum order bound at the positive-degree shell radius -/

public section

open Classical
open scoped InnerProductSpace

namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- With every occurrence integrated, the log factorial and the
vacuum degree reserve give a geometric bound in the perturbative
order. The anchored input chart contributes only its color masses
(the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem coefficientRgReferenceVacuum_contraction_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r q : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (f : Fin (r + 1) → ℕ) (hlen : ∀ i, (a.words i).length = f i + 2)
    (heven : ∀ i, Even (f i + 2))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w z, ‖τ w z‖ = 1)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (A B : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ l, ‖B l‖ ≤ 1)
    (κ s lam t : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hlam : 0 ≤ lam)
    (ht₀ : 0 ≤ t) (hreserve : 4 * t ≤ 1)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (color : (i : Fin (r + 1)) → Fin (f i + 2) → Bool) :
    let K (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
        (x : Fin (a.words i).length → Q[Γ]) :=
      finiteVolumeBBFRescaledInput Γ τ κ s (u i) (f i) (color i)
        (α ∘ Fin.cast (hlen i).symm) (x ∘ Fin.cast (hlen i).symm)
    (∏ i, t ^ (f i + 2)) / ((r + 1).factorial : ℝ) *
      ‖jetKernelOneStepNormalizedContraction a g K Fin.elim0 Fin.elim0‖ ≤
      (Fintype.card Q[Γ] : ℝ) * s ^ 2 * (lam / 2) ^ r *
        ∏ i, finiteVolumeJetChartColorMass Γ (u i) (f i) (color i) := by
  intro K
  let mass i := finiteVolumeJetChartColorMass Γ (u i) (f i) (color i)
  let cap : Fin (r + 1) → ℕ := fun i => f i + 2
  let count := (Nat.card (JetKernelOneStepAssignedWickTrees cap) : ℝ)
  let pivot (i : Fin (r + 1)) : Fin (a.words i).length :=
    ⟨0, by rw [hlen]; omega⟩
  have hK (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → Q[Γ]) (z : Q[Γ]) :
      ‖K i α (fun j => x j + z)‖ = ‖K i α x‖ :=
    congrArg norm (finiteVolumeBBFRescaledInput_translate Γ τ κ s (u i)
      (f i) (color i) (α ∘ Fin.cast (hlen i).symm) (x ∘ Fin.cast (hlen i).symm) z)
  have hmass (i : Fin (r + 1)) :
      (∑' y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2)) *
          ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) =
        ((f i + 2).factorial : ℝ) * mass i := by
    let ei := finCongr (hlen i)
    let X := JetLeg × Q[Γ]
    let E : {y : Fin (f i + 2) → X // (y (ei (pivot i))).2 = 0} ≃
        {y : Fin (a.words i).length → X // (y (pivot i)).2 = 0} :=
      { toFun := fun y => ⟨y.val ∘ ei, y.property⟩
        invFun := fun y => ⟨y.val ∘ ei.symm, by simpa [Function.comp_apply] using y.property⟩
        left_inv := by intro y; ext j <;> simp [Function.comp_apply]
        right_inv := by intro y; ext j <;> simp [Function.comp_apply] }
    rw [← E.tsum_eq, ← finiteVolumeBBFRescaledInput_pinned_mass Γ τ hτ κ s hs
      (u i) (f i) (color i) (ei (pivot i))]
    apply tsum_congr
    intro y
    have hcast {m n : ℕ} (h : m = n) (z : Fin n → Q[Γ]) :
        finiteVolumeJetBBFPositionWeight Γ κ s (z ∘ Fin.cast h) =
          finiteVolumeJetBBFPositionWeight Γ κ s z := by
      subst n
      rfl
    change ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
      ((fun j => (y.val j).2) ∘ Fin.cast (hlen i))) *
      ‖K i (fun j => (y.val (ei j)).1) (fun j => (y.val (ei j)).2)‖ = _
    rw [hcast]
    simp [K, ei, Function.comp_def]
  have hd := finiteVolumeJetBBF_vacuum_datum_le Γ a (fun i => (hlen i).symm ▸ heven i)
    g ht A B hg hA hB κ s lam hκ hs hlam hline K hK 0 pivot
    (fun i => ((f i + 2).factorial : ℝ) * mass i) (fun i => (hmass i).le)
  have hcap : (fun v => Nat.card {j : Fin q ⊕ Fin q //
      Sum.elim a.blackVertex a.whiteVertex j = v}) = cap :=
    funext fun i => (a.vacuum_capacity_eq_wordLength i).trans (hlen i)
  rw [hcap, Finset.prod_mul_distrib] at hd
  have hnorm := jetKernelOneStep_datum_normalization_norm a
    (jetKernelOneStepContraction a g K Fin.elim0 Fin.elim0)
  simp only [Nat.factorial_zero, Nat.cast_one, div_one, hlen] at hnorm
  let F := ∏ i, ((f i + 2).factorial : ℝ)
  have hF : 0 < F := Finset.prod_pos (fun _ _ => by positivity)
  have hcancel :
      ‖jetKernelOneStepNormalizedContraction a g K Fin.elim0 Fin.elim0‖ ≤
        (Fintype.card Q[Γ] : ℝ) * s ^ 2 * (count * (∏ i, mass i) * lam ^ r) := by
    change ‖jetKernelOneStepDatumNormalization a *
      jetKernelOneStepContraction a g K Fin.elim0 Fin.elim0‖ ≤ _
    rw [hnorm]
    apply (div_le_iff₀ hF).mpr
    have h := mul_le_mul_of_nonneg_left hd (sq_nonneg s)
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul] at h
    refine h.trans_eq ?_
    change s ^ 2 * ((Fintype.card Q[Γ] : ℝ) *
      (count * ((F * ∏ i, mass i) * lam ^ r))) = _
    ring
  have ht₁ : t ≤ 1 := by linarith
  have hcount :
      (lam ^ r / ((r + 1).factorial : ℝ)) * (count * ∏ i, t ^ (f i + 2)) ≤
        (lam / 2) ^ r := by
    cases r with
    | zero =>
      have hc : count ≤ 1 := by
        dsimp only [count]
        exact_mod_cast jetKernelOneStep_single_assignment_count cap
      simp only [pow_zero, Nat.zero_add, Nat.factorial_one, Nat.cast_one, div_one, one_mul]
      refine (mul_le_mul_of_nonneg_right hc
        (Finset.prod_nonneg (fun _ _ => pow_nonneg ht₀ _))).trans ?_
      rw [one_mul]
      exact Finset.prod_le_one₀ (fun _ _ => pow_nonneg ht₀ _)
        (fun _ _ => pow_le_one₀ ht₀ ht₁)
    | succ r =>
      refine (finiteVolumeJetBBF_vacuum_degree_reserve cap (by omega)
        t lam ht₀ hlam hreserve).trans ?_
      have hr : 1 ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos r
      have hr' : 1 ≤ ((r + 1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (r + 1)
      have hdiv : 1 / (((r + 1 + 1 : ℕ) : ℝ) * (r + 1 : ℕ)) ≤ 1 := by
        exact (div_le_one (by positivity)).mpr (one_le_mul_of_one_le_of_one_le hr' hr)
      calc
        _ ≤ 1 * lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1 + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (pow_nonneg hlam _))
            (pow_nonneg (by norm_num) _)
        _ ≤ lam ^ (r + 1) * (1 / 2 : ℝ) ^ (r + 1) := by
          rw [one_mul, pow_succ (1 / 2 : ℝ) (r + 1), ← mul_assoc]
          exact mul_le_of_le_one_right (by positivity) (by norm_num)
        _ = _ := by
          simpa only [div_eq_mul_inv, one_mul] using (mul_pow lam (2⁻¹ : ℝ) (r + 1)).symm
  have hm : 0 ≤ ∏ i, mass i := by
    apply Finset.prod_nonneg
    intro i _
    unfold mass finiteVolumeJetChartColorMass
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      by split_ifs <;> positivity))
  calc
    _ ≤ (∏ i, t ^ (f i + 2)) / ((r + 1).factorial : ℝ) *
      ((Fintype.card Q[Γ] : ℝ) * s ^ 2 * (count * (∏ i, mass i) * lam ^ r)) :=
      mul_le_mul_of_nonneg_left hcancel (by positivity)
    _ = ((Fintype.card Q[Γ] : ℝ) * s ^ 2 * ∏ i, mass i) *
      ((lam ^ r / ((r + 1).factorial : ℝ)) * (count * ∏ i, t ^ (f i + 2))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hcount (by positivity)).trans_eq (by ring)

end TiltedIsing.Impl.RG
