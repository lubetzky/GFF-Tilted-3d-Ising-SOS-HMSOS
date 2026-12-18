-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledVacuumAnchoredMass
import all TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCarriedProducts
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumDegreeReserve
import Mathlib.Tactic

/-! # The carried vacuum difference on a complete Wick datum -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed complete Wick datum, compare the carried marked product at
two incoming histories. Each term has one marked or ordinary difference.
A marked pin is retained in both terms, so the position sum has no volume
factor (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumChannel_carriedMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {κ s Λ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (htranslate : ∀ l m, g l m = g (l.1, l.2 - m.2) (m.1, 0))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hGram : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hp : ∀ l m t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ)
    (hm : ∀ l m, s ^ 2 * (∑ t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    let Y (i : Fin (r + 1)) := Fin (a.words i).length → JetLeg × Q[Γ]
    let X := Fin (q + q + 0) → JetLeg × Q[Γ]
    let shift (i : Fin (r + 1)) (y : Y i) (t : Q[Γ]) := fun j => ((y j).1, (y j).2 + t)
    ∀ (U V K P : (i : Fin (r + 1)) → Y i → ℂ),
      (∀ i ∉ pins, ∀ y t, U i (shift i y t) = U i y) →
      (∀ i ∉ pins, ∀ y t, V i (shift i y t) = V i y) →
    let mass (i : Fin (r + 1)) (C : Y i → ℂ) :=
      ∑ y : {y : Y i // (y (pivot i)).2 = 0},
        let f (t : Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2) *
          ‖C (shift i y.val t)‖
        if i ∈ pins then ∑ t, f t else f 0
    let prod (O M : (i : Fin (r + 1)) → Y i → ℂ) (z : X) :=
      ∏ i, if i ∈ pins then M i (z ∘ (a.words i).get) else O i (z ∘ (a.words i).get)
    let W (z : X) := renormalizedVertexBBFChannel a
      (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val
    let upper (i : Fin (r + 1)) (y : Y i) : ℂ :=
      if i ∈ pins then (max ‖K i y‖ ‖P i y‖ : ℝ) else (max ‖U i y‖ ‖V i y‖ : ℝ)
    let diff (i : Fin (r + 1)) (y : Y i) : ℂ :=
      if i ∈ pins then K i y - P i y else U i y - V i y
    (s ^ 2) ^ r * (∑ z, ‖((prod U K z - prod U 0 z) - (prod V P z - prod V 0 z)) * W z‖) ≤
      (∑ i, ∏ j, mass j (if j = i then diff j else upper j)) *
        (Λ ^ r * (s ^ 2) ^ (pins.card - 1)) := by
  classical
  intro Y X shift U V K P hU hV mass prod W upper diff
  let C (i j : Fin (r + 1)) : Y j → ℂ := if j = i then diff j else upper j
  have prod_zero (O : (i : Fin (r + 1)) → Y i → ℂ) (z : X) : prod O 0 z = 0 := by
    exact Finset.prod_eq_zero (Finset.mem_univ root) (by simp [hroot])
  have hpoint (z : X) :
      ‖((prod U K z - prod U 0 z) - (prod V P z - prod V 0 z)) * W z‖ ≤
        ∑ i, ‖(∏ j, C i j (z ∘ (a.words j).get)) * W z‖ := by
    rw [prod_zero, prod_zero, sub_zero, sub_zero]
    let u (i : Fin (r + 1)) := if i ∈ pins then K i (z ∘ (a.words i).get)
      else U i (z ∘ (a.words i).get)
    let v (i : Fin (r + 1)) := if i ∈ pins then P i (z ∘ (a.words i).get)
      else V i (z ∘ (a.words i).get)
    have hprod := norm_prod_sub_prod_le Finset.univ u v
    change ‖((∏ i, u i) - ∏ i, v i) * W z‖ ≤ _
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_right hprod (norm_nonneg _)).trans_eq ?_
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hi : ‖diff i (z ∘ (a.words i).get)‖ = ‖u i - v i‖ := by
      by_cases hpins : i ∈ pins <;> simp [diff, u, v, hpins]
    have hUp (j : Fin (r + 1)) :
        ‖upper j (z ∘ (a.words j).get)‖ = max ‖u j‖ ‖v j‖ := by
      by_cases hpins : j ∈ pins <;>
        simp [upper, u, v, hpins, Real.norm_of_nonneg (le_max_of_le_left (norm_nonneg _))]
    rw [norm_mul]
    congr 1
    rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    simp only [C, ite_eq_left rfl, hi]
    congr 1
    have hErase : @Finset.erase _ (Classical.decEq _) Finset.univ i =
        @Finset.erase _ (instDecidableEqFin _) Finset.univ i :=
      congrArg (fun dec => @Finset.erase _ dec Finset.univ i) (Subsingleton.elim _ _)
    rw [hErase]
    refine Finset.prod_congr rfl ?_
    intro j hj
    rw [ite_eq_right (Finset.ne_of_mem_erase hj), hUp]
  calc
    _ ≤ (s ^ 2) ^ r * ∑ z, ∑ i, ‖(∏ j, C i j (z ∘ (a.words j).get)) * W z‖ :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => hpoint z) (by positivity)
    _ = ∑ i, (s ^ 2) ^ r * ∑ z, ‖(∏ j, C i j (z ∘ (a.words j).get)) * W z‖ := by
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ i, (∏ j, mass j (C i j)) * (Λ ^ r * (s ^ 2) ^ (pins.card - 1)) := by
      apply Finset.sum_le_sum
      intro i _
      exact hmsosSampledShell_vacuumChannel_absoluteMass_le Γ hκ hs hΛ g htranslate
        A B hGram hA hB hp hm a h pins root hroot pivot (C i) (by
          intro j hj y t
          change ‖C i j (shift j y t)‖ = ‖C i j y‖
          by_cases hji : j = i
          · rw [show C i j = diff j from ite_eq_left hji,
              show diff j = (fun z => U j z - V j z) from funext fun _ => ite_eq_right hj]
            dsimp only
            rw [hU j hj y t, hV j hj y t]
          · rw [show C i j = upper j from ite_eq_right hji,
              show upper j = (fun z => (↑(max ‖U j z‖ ‖V j z‖) : ℂ)) from
                funext fun _ => ite_eq_right hj]
            dsimp only
            rw [hU j hj y t, hV j hj y t])
    _ = _ := (Finset.sum_mul Finset.univ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Sum the complete carried vacuum channels at fixed degrees and
colours. The degree reserve pays the actual compatible history count
and the logarithmic factorial. Ordinary child masses use a relative
sum divided by `s^2`, while marked children use the absolute sum
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_vacuumChannels_carriedMass_le_of_degreeReserve
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    {κ s Λ : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (htranslate : ∀ l m, g l m = g (l.1, l.2 - m.2) (m.1, 0))
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H) (hGram : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (hp : ∀ l m t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t ≤ Λ)
    (hm : ∀ l m, s ^ 2 * (∑ t, ‖g (l, t) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s t) ≤ Λ)
    {r q : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + 0))
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (ρ cGram : ℝ) (hρ : 0 < ρ) (hcGram : 0 ≤ cGram)
    (hReserve : 4 * ((5 / 4) * Real.sqrt cGram / ρ) ≤ 1) :
    let Y (i : Fin (r + 1)) := Fin (a.words i).length → JetLeg × Q[Γ]
    let X := Fin (q + q + 0) → JetLeg × Q[Γ]
    let shift (i : Fin (r + 1)) (y : Y i) (t : Q[Γ]) := fun j => ((y j).1, (y j).2 + t)
    ∀ (U V K P : (i : Fin (r + 1)) → Y i → ℂ),
      (∀ i ∉ pins, ∀ y t, U i (shift i y t) = U i y) →
      (∀ i ∉ pins, ∀ y t, V i (shift i y t) = V i y) →
    let mass (i : Fin (r + 1)) (C : Y i → ℂ) :=
      ∑ y : {y : Y i // (y (pivot i)).2 = 0},
        let f (t : Q[Γ]) := finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y.val j).2) *
          ‖C (shift i y.val t)‖
        if i ∈ pins then ∑ t, f t else f 0
    let prod (O M : (i : Fin (r + 1)) → Y i → ℂ) (z : X) :=
      ∏ i, if i ∈ pins then M i (z ∘ (a.words i).get) else O i (z ∘ (a.words i).get)
    let normalized (i : Fin (r + 1)) (C : Y i → ℂ) :=
      (if i ∈ pins then 1 else (s ^ 2)⁻¹) * mass i C
    let upper (i : Fin (r + 1)) (y : Y i) : ℂ :=
      if i ∈ pins then (max ‖K i y‖ ‖P i y‖ : ℝ) else (max ‖U i y‖ ‖V i y‖ : ℝ)
    let diff (i : Fin (r + 1)) (y : Y i) : ℂ :=
      if i ∈ pins then K i y - P i y else U i y - V i y
    let term (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) (z : X) :=
      ((prod U K z - prod U 0 z) - (prod V P z - prod V 0 z)) *
        renormalizedVertexBBFChannel a
          (jetKernelOneStepCovariance g (fun j => z (Fin.castAdd 0 j))) h.1.val h.2.val
    let factor : ℂ := ((r + 1).factorial : ℂ)⁻¹ * ((cGram : ℂ) / (ρ : ℂ)^2)^q
    ‖factor‖ * (∑ h, ∑ z, ‖term h z‖) ≤
      witnessLastModeVacuumBranching Λ r *
        ∑ i, ∏ j, normalized j (if j = i then diff j else upper j) := by
  classical
  intro Y X shift U V K P hU hV mass prod normalized upper diff term factor
  let f (i j : Fin (r + 1)) : Y j → ℂ := if j = i then diff j else upper j
  let M := ∑ i, ∏ j, normalized j (f i j)
  have hM : 0 ≤ M := by
    apply Finset.sum_nonneg
    intro i _
    apply Finset.prod_nonneg
    intro j _
    apply mul_nonneg
    · split_ifs <;> positivity
    · refine Finset.sum_nonneg (fun y _ => ?_)
      dsimp only
      split_ifs
      · exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
      · exact mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hpins : 1 ≤ pins.card := Finset.card_pos.mpr ⟨root, hroot⟩
  have hcount : pins.card ≤ r + 1 := by
    simpa only [Fintype.card_fin] using pins.card_le_univ
  let ordinaryScale (j : Fin (r + 1)) := if j ∈ pins then (1 : ℝ) else s ^ 2
  have hscale : (∏ j, ordinaryScale j) = (s ^ 2) ^ ((r + 1) - pins.card) := by
    have hsplit := Finset.prod_filter_mul_prod_filter_not
      (s := (Finset.univ : Finset (Fin (r + 1)))) (p := fun j => j ∈ pins) (f := ordinaryScale)
    have hleft : Finset.univ.filter (fun j => j ∈ pins) = pins := by ext j; simp
    have hright : Finset.univ.filter (fun j => j ∉ pins) = pinsᶜ := by ext j; simp
    rw [hleft, hright] at hsplit
    rw [← hsplit]
    have hgate : (∏ j ∈ pins, ordinaryScale j) = 1 :=
      Finset.prod_eq_one fun j hj => ite_eq_left hj
    rw [hgate, one_mul]
    refine (Finset.prod_congr rfl (fun j hj => ite_eq_right (Finset.mem_compl.mp hj))).trans ?_
    rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin]
  have hmass : (∑ i, ∏ j, mass j (f i j)) =
      (s ^ 2) ^ ((r + 1) - pins.card) * M := by
    rw [show M = ∑ i, ∏ j, normalized j (f i j) from rfl, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hscale, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ pins
    · simp only [ordinaryScale, normalized, ite_eq_left hj, one_mul]
    · simp only [ordinaryScale, normalized, ite_eq_right hj, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hs.ne'), one_mul]
  have hline (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      (∑ z, ‖term h z‖) ≤ M * Λ ^ r := by
    have this := hmsosSampledShell_vacuumChannel_carriedMass_le Γ hκ hs hΛ g htranslate
      A B hGram hA hB hp hm a h pins root hroot pivot U V K P hU hV
    change (s ^ 2) ^ r * (∑ z, ‖term h z‖) ≤
      (∑ i, ∏ j, mass j (f i j)) * (Λ ^ r * (s ^ 2) ^ (pins.card - 1)) at this
    rw [hmass] at this
    apply (mul_le_mul_iff_of_pos_left (pow_pos (sq_pos_of_pos hs) r)).mp
    refine this.trans_eq ?_
    calc
      _ = ((s ^ 2) ^ ((r + 1) - pins.card) * (s ^ 2) ^ (pins.card - 1)) * (M * Λ ^ r) := by ring
      _ = _ := by rw [← pow_add, show ((r + 1) - pins.card) + (pins.card - 1) = r by omega]
  let nHistory := Nat.card (JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
  let assignments := Nat.card (JetKernelOneStepAssignedWickTrees
    (fun v => Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = v}))
  have hHist : (nHistory : ℝ) ≤ (assignments : ℝ) := by
    exact_mod_cast jetKernelOneStep_wick_histories_card_le a.blackVertex a.whiteVertex
  have hSum : (∑ h, ∑ z, ‖term h z‖) ≤ (assignments : ℝ) * (M * Λ ^ r) := by
    calc
      _ ≤ ∑ _h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex, M * Λ ^ r :=
        Finset.sum_le_sum fun h _ => hline h
      _ = (nHistory : ℝ) * (M * Λ ^ r) := by
        simp only [nHistory, Nat.card_eq_fintype_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hHist (mul_nonneg hM (pow_nonneg hΛ _))
  have hDeg := witnessLastMode_vacuumDefect_degreeReserve_allOrders a ρ cGram Λ hρ hcGram hΛ hReserve
  have hDegree : ‖factor‖ * ((assignments : ℝ) * Λ ^ r) ≤ witnessLastModeVacuumBranching Λ r :=
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (n := 2 * q) (by norm_num : (1 : ℝ) ≤ 5 / 4))) (norm_nonneg _)).trans hDeg
  change ‖factor‖ * (∑ h, ∑ z, ‖term h z‖) ≤ witnessLastModeVacuumBranching Λ r * M
  calc
    _ ≤ ‖factor‖ * ((assignments : ℝ) * (M * Λ ^ r)) :=
      mul_le_mul_of_nonneg_left hSum (norm_nonneg _)
    _ = (‖factor‖ * ((assignments : ℝ) * Λ ^ r)) * M := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hDegree hM

end TiltedIsing.Impl.Transfer
