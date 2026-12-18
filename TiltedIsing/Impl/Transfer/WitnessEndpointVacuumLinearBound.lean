-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointVacuumBranching
import Mathlib.Tactic

/-! # Linear estimate for the scalar derivative of one shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped Classical ENNReal

private theorem vacuumSingletonOrderFactor (j : ℕ) :
    (j + 1 : ℝ) * (if j = 0 then 1 else
      ((j - 1).factorial : ℝ) / ((j + 1).factorial * 2 ^ (j + 1))) ≤ (2 : ℝ)⁻¹ ^ j := by
  cases j with
  | zero => norm_num
  | succ j =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, Nat.factorial_succ (j + 1),
      Nat.factorial_succ j, Nat.cast_mul, Nat.cast_succ, inv_pow, pow_succ' (2 : ℝ) (j + 1)]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    calc
      _ = (1 : ℝ) / ((↑j + 1) * 2 * 2 ^ (j + 1)) := by
        field_simp
      _ ≤ _ := by
        rw [← one_div]
        apply one_div_le_one_div_of_le (by positivity)
        exact le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ (↑j + 1 : ℝ) * 2)

/-- The singleton-position factor cancels against the branching factorial,
so the scalar derivative has an order-geometric majorant linear in the
marked mass. Here the ordinary mass controls the geometric ratio.
The order with no tree lines is included. -/
private theorem vacuumSingletonMass_le
    (ordinary marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ)
    (ho : ∀ w, 0 ≤ ordinary w) (hm : ∀ w, 0 ≤ marked w)
    (s lam O M : ℝ) (hlam : 0 ≤ lam) (hO : 0 ≤ O) (hM : 0 ≤ M)
    (hsmall : lam * (O / 2) < 1)
    (hordinary : (∑' w, ENNReal.ofReal (ordinary w)) ≤ ENNReal.ofReal O)
    (hmarked : (∑' w, ENNReal.ofReal (marked w)) ≤ ENNReal.ofReal M)
    (C : (Σ j : ℕ, SourceRGVacuumColorDatum (j + 1) ×
      {S : Finset (Fin (j + 1)) // S.card = 1}) → ℂ)
    (hC : ∀ j z, ‖C ⟨j, z⟩‖ ≤
      (s ^ 2 * lam ^ j * (if j = 0 then 1 else
        ((j - 1).factorial : ℝ) / ((j + 1).factorial * 2 ^ (j + 1)))) *
      ∏ i, if i ∈ z.2.val then marked ⟨z.1.degree i, z.1.color i⟩
        else ordinary ⟨z.1.degree i, z.1.color i⟩) :
    ‖∑' z, C z‖ ≤ s ^ 2 * M * (1 - lam * (O / 2))⁻¹ := by
  let a (j : ℕ) := s ^ 2 * lam ^ j * (if j = 0 then 1 else
      ((j - 1).factorial : ℝ) / ((j + 1).factorial * 2 ^ (j + 1)))
  let B j := s ^ 2 * M * (lam * (O / 2)) ^ j
  have ha (j : ℕ) : 0 ≤ a j := by unfold a; split_ifs <;> positivity
  have hB₀ (j : ℕ) : 0 ≤ B j := by unfold B; positivity
  have hB : HasSum B (s ^ 2 * M * (1 - lam * (O / 2))⁻¹) :=
    (hasSum_geometric_of_lt_one (by positivity) hsmall).mul_left (s ^ 2 * M)
  have hmass (j : ℕ) :
      (∑' z, ENNReal.ofReal ‖C ⟨j, z⟩‖) ≤ ENNReal.ofReal (B j) := by
    let D := SourceRGVacuumColorDatum (j + 1) × {S : Finset (Fin (j + 1)) // S.card = 1}
    let P (z : D) := ∏ i, if i ∈ z.2.val then ENNReal.ofReal (marked ⟨z.1.degree i, z.1.color i⟩)
      else ENNReal.ofReal (ordinary ⟨z.1.degree i, z.1.color i⟩)
    have hpoint (z : D) : ENNReal.ofReal ‖C ⟨j, z⟩‖ ≤ ENNReal.ofReal (a j) * P z := by
      refine (ENNReal.ofReal_le_ofReal (hC j z)).trans_eq ?_
      rw [ENNReal.ofReal_mul (ha j), ENNReal.ofReal_prod_of_nonneg]
      · congr 1
        apply Finset.prod_congr rfl
        intro i _
        split_ifs <;> rfl
      · intro i _
        split_ifs <;> first | apply hm | apply ho
    have hcoeff : a j * ((j + 1 : ℝ) * (M * O ^ j)) ≤ B j := by
      calc
        _ = (s ^ 2 * M * (lam * O) ^ j) *
            ((j + 1 : ℝ) * (if j = 0 then 1 else
              ((j - 1).factorial : ℝ) / ((j + 1).factorial * 2 ^ (j + 1)))) := by
          dsimp [a]
          rw [mul_pow]
          ring
        _ ≤ (s ^ 2 * M * (lam * O) ^ j) * (2 : ℝ)⁻¹ ^ j :=
          mul_le_mul_of_nonneg_left (vacuumSingletonOrderFactor j) (by positivity)
        _ = B j := by unfold B; rw [mul_assoc, ← mul_pow]; congr 2; ring
    have hcast : ((↑(j + 1) : ℝ≥0∞)) = ENNReal.ofReal (j + 1 : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (ENNReal.ofReal_natCast (j + 1)).symm
    calc
      _ ≤ ∑' z : D, ENNReal.ofReal (a j) * P z := ENNReal.tsum_le_tsum hpoint
      _ = ENNReal.ofReal (a j) * (∑' z : D, P z) := ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (a j) * ((↑(j + 1) : ℝ≥0∞) *
          (ENNReal.ofReal M * (ENNReal.ofReal O) ^ j)) := by
        apply mul_le_mul_of_nonneg_left _ bot_le
        exact (witnessEndpoint_vacuumSingletonAssignment_sum_le (j + 1)
          (fun w => ENNReal.ofReal (ordinary w)) (fun w => ENNReal.ofReal (marked w))).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul' hmarked (pow_le_pow_left' hordinary j)) bot_le)
      _ ≤ _ := by
        rw [hcast, ← ENNReal.ofReal_pow hO, ← ENNReal.ofReal_mul hM,
          ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ j + 1), ← ENNReal.ofReal_mul (ha j)]
        exact ENNReal.ofReal_le_ofReal hcoeff
  have htotal : (∑' z, ENNReal.ofReal ‖C z‖) ≤
      ENNReal.ofReal (s ^ 2 * M * (1 - lam * (O / 2))⁻¹) := by
    rw [ENNReal.tsum_sigma', ← hB.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hB₀ hB.summable]
    exact ENNReal.tsum_le_tsum hmass
  have hfinite := (htotal.trans_lt ENNReal.ofReal_lt_top).ne
  have hsummable : Summable (fun z => ‖C z‖) := by
    simpa only [ENNReal.toReal_ofReal (norm_nonneg _)] using ENNReal.summable_toReal hfinite
  apply (norm_tsum_le_tsum_norm hsummable).trans
  apply ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ s ^ 2 * M * (1 - lam * (O / 2))⁻¹) |>.mp
  rwa [ENNReal.ofReal_tsum_of_nonneg (fun z => norm_nonneg _) hsummable]

set_option backward.isDefEq.respectTransparency false in
/-- The full scalar source increment has a derivative at zero bounded
linearly by the marked row mass. The ordinary mass alone determines
the constant in this bound. The total mass reserve justifies
differentiating the affine increment before selecting the singleton
assignments (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_sourceOnlyIncrement_linearBound_of_inputRows
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (κ ρ s c₁ cΓ : ℝ) (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (V : JetKernel p) (Q : SourceRGRawKernel) (hρ : 0 < ρ) (hV : V.FiniteAt κ ρ s)
    (marked : (Σ k : ℕ, Fin (k + 2) → Bool) → ℝ) (hm : ∀ w, 0 ≤ marked w)
    (O M : ℝ) (hO : 0 ≤ O) (hM : 0 ≤ M)
    (hsmall : c₁ / cΓ * ((O + M) / 2) < 1) :
    let ordinary (w : Σ k : ℕ, Fin (k + 2) → Bool) :=
      (s ^ 2)⁻¹ * (V.maskedDegreeNorm κ s w.1 (jetKernelOneStepWordColorMask w.2)).toReal
    (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * ordinary w)) ≤
      ENNReal.ofReal O →
    (∑' w, ENNReal.ofReal ((4 * Real.sqrt (cΓ * s)) ^ (w.1 + 2) * marked w)) ≤
      ENNReal.ofReal M →
    let W (j : ℕ) (d : SourceRGVacuumColorDatum (j + 1)) (i : Fin (j + 1))
        (z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ)) :=
      (s ^ 2)⁻¹ * jetPositionWeight κ s (fun k => (z k).2) *
        ‖(s : ℂ) ^ jetWordOrder (fun k => (z k).1) *
          sourceRGRawMaskedInput d.family d.mask (fun _ => Q) i (fun k => (z k).1)
            (fun k => (z k).2)‖
    (∀ j d i, Summable (W j d i) ∧
      (∑' z, W j d i z) ≤ (d.degree i + 2).factorial * marked ⟨d.degree i, d.color i⟩) →
    ∃ b : ℂ, HasDerivAt
      (fun t : ℂ => sourceRGSourceOnlyIncrement g V.value (fun n a x => t * Q n a x)) b 0 ∧
      ‖b‖ ≤ s ^ 2 * M * (1 - c₁ / cΓ * (O / 2))⁻¹ := by
  intro ordinary hordinary hmarked W hMarked
  let lam := c₁ / cΓ
  have hlam : 0 ≤ lam := div_nonneg S.line_pos.le S.gram_pos.le
  have hsmallO : lam * (O / 2) < 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : O / 2 ≤ (O + M) / 2) hlam).trans_lt hsmall
  let G := Real.sqrt (cΓ * s)
  let gpower (w : Σ k : ℕ, Fin (k + 2) → Bool) := (4 * G) ^ (w.1 + 2)
  let o w := gpower w * ordinary w
  let m w := gpower w * marked w
  have hG : 0 ≤ G := Real.sqrt_nonneg _
  have hg₀ (w) : 0 ≤ gpower w := by unfold gpower; positivity
  have ho (w) : 0 ≤ ordinary w :=
    mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) ENNReal.toReal_nonneg
  have ho' (w) : 0 ≤ o w := mul_nonneg (hg₀ _) (ho _)
  have hm' (w) : 0 ≤ m w := mul_nonneg (hg₀ _) (hm _)
  have hmass : (∑' w, ENNReal.ofReal (gpower w * (marked w + ordinary w))) ≤
      ENNReal.ofReal (O + M) := by
    have he (w) : ENNReal.ofReal (gpower w * (marked w + ordinary w)) =
        ENNReal.ofReal (m w) + ENNReal.ofReal (o w) := by
      rw [mul_add]
      exact ENNReal.ofReal_add (hm' w) (ho' w)
    simp only [he, ENNReal.tsum_add]
    rw [add_comm O, ENNReal.ofReal_add hM hO]
    exact add_le_add hmarked hordinary
  have hderiv := witnessEndpoint_sourceOnlyIncrement_hasDerivAt_of_inputRows
    g κ ρ s c₁ cΓ S V Q hρ hV marked hm (O + M) (add_nonneg hO hM) hsmall hmass hMarked
  refine ⟨_, hderiv, ?_⟩
  let I := Σ j : ℕ, SourceRGVacuumColorDatum (j + 1) ×
    {A : Finset (Fin (j + 1)) // A.Nonempty}
  let c (i : I) := ((i.1 + 1).factorial : ℂ)⁻¹ *
    sourceRGVacuumContraction g (i.1 + 1) i.2.1 (fun k => if k ∈ i.2.2.val then Q else V.value)
  let J := Σ j : ℕ, SourceRGVacuumColorDatum (j + 1) ×
    {A : Finset (Fin (j + 1)) // A.card = 1}
  let P : Set I := {i : I | i.2.2.val.card = 1}
  let E : J ≃ P :=
    { toFun := fun i => by
        let h : 0 < i.2.2.val.card := by rw [i.2.2.property]; exact Nat.one_pos
        refine ⟨(⟨i.1, i.2.1, ⟨i.2.2.val, Finset.card_pos.mp h⟩⟩ : I), ?_⟩
        exact i.2.2.property
      invFun := fun i => (⟨i.val.1, i.val.2.1, ⟨i.val.2.2.val, i.property⟩⟩ : J)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change ‖∑' i : I, if i.2.2.val.card = 1 then c i else 0‖ ≤ _
  have he := tsum_subtype P c
  simp only [P, Set.indicator_apply, Set.mem_setOf_eq] at he
  have hsigma : (∑' j : J, c (E j).val) =
      ∑' j : P, c j.val := E.tsum_eq (fun j : P => c j.val)
  rw [← he, ← hsigma]
  apply vacuumSingletonMass_le o m ho' hm' s lam O M hlam hO hM hsmallO hordinary hmarked
  intro j z
  let d := z.1
  let slots := z.2.val
  let K (i : Fin (j + 1)) := if i ∈ slots then Q else V.value
  let A (i : Fin (j + 1)) :=
    if i ∈ slots then marked ⟨d.degree i, d.color i⟩ else ordinary ⟨d.degree i, d.color i⟩
  let pin (i : Fin (j + 1)) : Fin (d.family.words i).length := ⟨0, by rw [d.length]; omega⟩
  have hK (i) (hi : i ∉ slots) k α x t :
      ‖K i k α (fun l => x l + t)‖ = ‖K i k α x‖ := by
    simp only [K, ite_eq_right hi]
    rw [V.translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one]
  have hA (i) : 0 ≤ A i := by dsimp [A]; split_ifs <;> first | apply hm | apply ho
  have hroot (i) := hMarked j d i
  have hord (i) := witnessEndpoint_vacuumOrdinaryRow_of_norm hV hρ S.scale_pos d i (pin i)
  have hdatum := witnessEndpoint_vacuumContraction_le_of_differentiatedRows g d slots
    (Finset.card_pos.mp (z.2.property.symm ▸ Nat.one_pos)) pin K hK κ s c₁ cΓ S A hA
    (fun i hi => by simpa only [W, sourceRGRawMaskedInput, K, ite_eq_left hi] using (hroot i).1)
    (fun i hi => by simpa only [W, sourceRGRawMaskedInput, K, A, ite_eq_left hi] using (hroot i).2)
    (fun i hi => by simpa only [sourceRGRawMaskedInput, K, ite_eq_right hi] using (hord i).1)
    (fun i hi => by simpa only [ordinary, sourceRGRawMaskedInput, K, A, ite_eq_right hi]
      using (hord i).2.le)
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  have hdegree : (∑ i, (d.degree i + 2)) = q + q := witnessEndpoint_vacuum_total_degree d
  have hscale : (cΓ * s) ^ q * (∏ i, (4 : ℝ) ^ (d.degree i + 2) * A i) =
      ∏ i, (4 * G) ^ (d.degree i + 2) * A i := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum, hdegree, mul_pow (4 : ℝ) G, pow_add G, ← mul_assoc]
    have hsq : G ^ q * G ^ q = (cΓ * s) ^ q := by
      rw [← mul_pow, ← pow_two, Real.sq_sqrt (mul_pos S.gram_pos S.scale_pos).le]
    rw [hsq]
    ring
  have hmul (i : Fin (j + 1)) :
      (4 * G) ^ (d.degree i + 2) * A i =
        if i ∈ slots then m ⟨d.degree i, d.color i⟩ else o ⟨d.degree i, d.color i⟩ := by
    by_cases hi : i ∈ slots <;> simp only [A, m, o, gpower, hi, ite_true, ite_false]
  change ‖((j + 1).factorial : ℂ)⁻¹ * sourceRGVacuumContraction g (j + 1) d K‖ ≤
    (s ^ 2 * lam ^ j * (if j = 0 then 1 else
      ((j - 1).factorial : ℝ) / ((j + 1).factorial * 2 ^ (j + 1)))) *
      ∏ i, if i ∈ slots then m ⟨d.degree i, d.color i⟩ else o ⟨d.degree i, d.color i⟩
  simp only [← hmul]
  rw [← hscale]
  refine hdatum.trans_eq ?_
  dsimp only [q, lam]
  ring

end TiltedIsing.Impl.Transfer
