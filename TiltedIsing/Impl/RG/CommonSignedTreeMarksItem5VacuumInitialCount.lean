-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEndpointHistory
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumAllocation

import Mathlib.Tactic

/-! # Sum actual shell-zero vacuum labels over their colours and allocations -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

/-- The absolute coefficient of an actual shell-zero label. The
common cutoff at this shell selects only the regular components. -/
@[expose] noncomputable def vacuumInitialLabelMass {D : KernelChart} (B : Item5PrimitivePrefix D)
    (e : PosWord) (d : Item5VacuumColor) (a : d.Label e) : ENNReal :=
  if ∀ i, a.2.2.2 i (Finset.mem_univ i) = .regular then
    ‖a.coefficient d.2.mask (B.paired 0).value
      (fun f _ => (B.centeredProductionState 0).component
        (fun i : Fin 1 => B.history i.val) (B.source 0) f)
      (fun i => (Fin.cast d.2.vacuum i).elim0) (fun i => (Fin.cast d.2.vacuum i).elim0)‖ₑ
  else 0

/-- At fixed centre, allocation and history only one input component tuple
contributes to the shell-zero label mass. -/
private theorem vacuumInitialLabelMass_sum_components {D : KernelChart}
    (B : Item5PrimitivePrefix D) (e : PosWord) (d : Item5VacuumColor)
    (owner : Fin (e.1 :: e.2).length → Fin (d.1 + 1)) (h : ChannelIx d.2.family)
    (z : Fin (vacuumPairs d.2 + vacuumPairs d.2) → JetLeg × Pt) :
    (∑' a, B.vacuumInitialLabelMass e d ⟨owner, h, z, a⟩) =
      B.vacuumInitialLabelMass e d ⟨owner, h, z, fun _ _ => .regular⟩ := by
  rw [tsum_eq_single (fun _ _ => Item5InputComponent.regular)]
  intro a ha
  have hn : ¬ ∀ i, a i (Finset.mem_univ i) = Item5InputComponent.regular := by
    intro h
    apply ha
    funext i hi
    exact h i
  exact ite_eq_right hn

private theorem vacuumPairs_arity_le (d : Item5VacuumColor) : d.1 ≤ vacuumPairs d.2 := by
  have h := d.2.sum_degree_eq
  change (∑ i, (d.2.degree i + 2)) = vacuumPairs d.2 + vacuumPairs d.2 at h
  have hh : (∑ _i : Fin (d.1 + 1), 2) ≤ ∑ i, (d.2.degree i + 2) :=
    Finset.sum_le_sum fun _ _ => Nat.le_add_left 2 _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  change (d.1 + 1) * 2 ≤ _ at hh
  rw [h] at hh
  omega

private theorem vacuumInitial_countedHistory {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (e : PosWord) (d : Item5VacuumColor)
    (owner : Fin (e.1 :: e.2).length → Fin (d.1 + 1)) (h : ChannelIx d.2.family)
    {κ b ρ c₁ cΓ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (B.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    {C : ENNReal} (hC : C < ⊤) :
    let s := infraredScale D.shell 0
    let f : SourceWord := e.1 :: e.2
    let c := d.2
    wickJoinedNormAt B.ordinary κ b s < ⊤ →
    item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b s ρ ≤ C →
    let T := ENNReal.ofReal ((f.length.factorial : ℝ)⁻¹ *
      ∏ i, ((subword f owner i).length.factorial : ℝ))
    let A i n l := s ^ (subword f owner i).length * B.vacuumInitialLabelBudget κ s (subword f owner i) n l
    let M (i : Fin (d.1 + 1)) :=
      ∑ l, if jetKernelOneStepWordColorMask (c.color i) l then
        ENNReal.ofReal (sineBranchDegreeWeight b s (c.degree i + 2) * A i (c.degree i + 2) l) else 0
    ENNReal.ofReal (s ^ ((f.length : ℝ) - 2)) *
      (∑' z : Fin (vacuumPairs c + vacuumPairs c) → JetLeg × Pt,
        B.vacuumInitialLabelMass e d ⟨owner, h, z, fun _ _ => .regular⟩) ≤
      T * ENNReal.ofReal (((d.1 + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ d.1 *
        ∏ i, (Real.sqrt cΓ / b) ^ (c.degree i + 2)) * ∏ i, M i := by
  intro s f c hO hMass T A M
  let q := vacuumPairs c
  let m (i : Fin (d.1 + 1)) :=
    ∑ l, if jetKernelOneStepWordColorMask (c.color i) l then
      B.vacuumInitialLabelBudget κ s (subword f owner i) (c.degree i + 2) l else 0
  let fac := (f.length.factorial : ℝ)⁻¹ * ∏ i, ((subword f owner i).length.factorial : ℝ)
  let W := s ^ ((f.length : ℝ) - 2)
  let F (z : Fin (q + q) → JetLeg × Pt) :=
    ‖Item5CenteredUnmarkedAddress.coefficient c.mask (B.paired 0).value
      (fun w _ => (B.centeredProductionState 0).component (fun i : Fin 1 => B.history i.val)
        (B.source 0) w) (fun i => (Fin.cast c.vacuum i).elim0) (fun i => (Fin.cast c.vacuum i).elim0)
      (⟨owner, h, z, fun _ _ => .regular⟩ : d.Label e)‖
  have hF := B.vacuumLabel_zero_sum_le_of_endpointMass hz e d owner h hb hρ S hC hO hMass
  change Summable F ∧ _ ≤ fac * (((d.1 + 1).factorial : ℝ)⁻¹ *
    ‖jetKernelOneStepDatumNormalization c.family‖ * ((cΓ * s) ^ (q - d.1) * (c₁ / s) ^ d.1)) *
      ∏ i, m i at hF
  have hW : 0 ≤ W := Real.rpow_nonneg S.scale_pos.le _
  have hA (i : Fin (d.1 + 1)) (n : ℕ) (l : Fin n → JetLeg) :
      0 ≤ B.vacuumInitialLabelBudget κ s (subword f owner i) n l := by
    unfold vacuumInitialLabelBudget
    split
    · exact wickChildLabelBudget_nonneg _ _ _ _
    · exact ENNReal.toReal_nonneg
  let price (i : Fin (d.1 + 1)) :=
    sineBranchDegreeWeight b s (c.degree i + 2) * s ^ (subword f owner i).length
  have hprice (i : Fin (d.1 + 1)) : 0 ≤ price i := by
    have hs : 0 < s := S.scale_pos
    unfold price sineBranchDegreeWeight
    positivity
  have hM (i : Fin (d.1 + 1)) : M i = ENNReal.ofReal (price i * m i) := by
    unfold M m
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun l _ =>
      mul_nonneg (hprice i) (ite_nonneg (hA i _ l) le_rfl))]
    apply Finset.sum_congr rfl
    intro l _
    by_cases hl : jetKernelOneStepWordColorMask (c.color i) l
    · simp only [ite_eq_left hl, A, price, mul_assoc]
    · simp only [ite_eq_right hl, mul_zero, ENNReal.ofReal_zero]
  have hfi (z : Fin (q + q) → JetLeg × Pt) :
      B.vacuumInitialLabelMass e d ⟨owner, h, z, fun _ _ => .regular⟩ = ENNReal.ofReal (F z) := by
    simp only [vacuumInitialLabelMass, forall_const, ite_true, F, ofReal_norm]
    rfl
  have hE := item5_vacuumHistory_engineering c f owner (s := s) (c₁ := c₁) (cΓ := cΓ)
    hb S.scale_pos S.gram_pos (vacuumPairs_arity_le d)
  change W * ‖jetKernelOneStepDatumNormalization c.family‖ *
    ((cΓ * s) ^ (q - d.1) * (c₁ / s) ^ d.1) =
      (c₁ / cΓ) ^ d.1 * ∏ i, (Real.sqrt cΓ / b) ^ (c.degree i + 2) * price i at hE
  have hfac : 0 ≤ fac := by unfold fac; positivity
  have hcount : 0 ≤ ((d.1 + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ d.1 *
        ∏ i, (Real.sqrt cΓ / b) ^ (c.degree i + 2) := by
    have := S.line_pos
    have := S.gram_pos
    positivity
  have hnonneg (i : Fin (d.1 + 1)) : 0 ≤ price i * m i :=
    mul_nonneg (hprice i) (Finset.sum_nonneg fun l _ => ite_nonneg (hA i _ l) le_rfl)
  let bound := ((d.1 + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ d.1 *
    ∏ i, (Real.sqrt cΓ / b) ^ (c.degree i + 2)
  change ENNReal.ofReal W * (∑' z, _) ≤ ENNReal.ofReal fac * ENNReal.ofReal bound * ∏ i, M i
  simp_rw [hfi, hM]
  have hsum : ENNReal.ofReal (∑' z, F z) = ∑' z, ENNReal.ofReal (F z) :=
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hF.1
  rw [← hsum, ← ENNReal.ofReal_mul (p := W) hW]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hnonneg i),
    ← ENNReal.ofReal_mul (p := fac) (q := bound) hfac,
    ← ENNReal.ofReal_mul (p := fac * bound) (mul_nonneg hfac hcount)]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left hF.2 hW).trans_eq ?_
  let θ (i : Fin (d.1 + 1)) := (Real.sqrt cΓ / b) ^ (c.degree i + 2)
  change _ = fac * (((d.1 + 1).factorial : ℝ)⁻¹ * (c₁ / cΓ) ^ d.1 * ∏ i, θ i) *
    (∏ i, price i * m i)
  rw [Finset.prod_mul_distrib (f := price) (g := m)]
  calc
    _ = fac * ((d.1 + 1).factorial : ℝ)⁻¹ *
        (W * ‖jetKernelOneStepDatumNormalization c.family‖ *
          ((cΓ * s) ^ (q - d.1) * (c₁ / s) ^ d.1)) * ∏ i, m i := by ring
    _ = _ := by rw [hE, Finset.prod_mul_distrib (f := θ) (g := price)]; ring

/-- The sum over actual vacuum colours at a fixed sibling arity uses the
allocated complete-label activities, with their source factorial. -/
theorem vacuumInitial_countedArity_of_endpointMass {D : KernelChart}
    (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0) (e : PosWord) (r : ℕ)
    {κ b ρ c₁ cΓ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (B.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    (hdegree : 4 * (Real.sqrt cΓ / b) ≤ 1 / 2)
    {C : ENNReal} (hC : C < ⊤) :
    let s := infraredScale D.shell 0
    let f : SourceWord := e.1 :: e.2
    wickJoinedNormAt B.ordinary κ b s < ⊤ →
    item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b s ρ ≤ C →
    let T (owner : Fin f.length → Fin (r + 1)) :=
      ENNReal.ofReal ((f.length.factorial : ℝ)⁻¹ * ∏ i, ((subword f owner i).length.factorial : ℝ))
    ENNReal.ofReal (s ^ ((f.length : ℝ) - 2)) *
      (∑' c : SourceRGVacuumColorDatum (r + 1), ∑' a, B.vacuumInitialLabelMass e ⟨r, c⟩ a) ≤
      ∑ owner : Fin f.length → Fin (r + 1), T owner * ENNReal.ofReal ((c₁ / cΓ) ^ r * (1 / 2 : ℝ) ^ r) *
        ∏ i, wickSineLabelActivity b s (fun n l =>
          s ^ (subword f owner i).length * B.vacuumInitialLabelBudget κ s (subword f owner i) n l) := by
  intro s f hO hMass T
  let W := ENNReal.ofReal (s ^ ((f.length : ℝ) - 2))
  let θ := Real.sqrt cΓ / b
  let lam := c₁ / cΓ
  let A (owner : Fin f.length → Fin (r + 1)) (i : Fin (r + 1)) (n : ℕ) (l : Fin n → JetLeg) :=
    s ^ (subword f owner i).length * B.vacuumInitialLabelBudget κ s (subword f owner i) n l
  let M (c : SourceRGVacuumColorDatum (r + 1)) (owner : Fin f.length → Fin (r + 1)) (i : Fin (r + 1)) :=
    ∑ l, if jetKernelOneStepWordColorMask (c.color i) l then
      ENNReal.ofReal (sineBranchDegreeWeight b s (c.degree i + 2) * A owner i (c.degree i + 2) l) else 0
  let L (c : SourceRGVacuumColorDatum (r + 1)) (owner : Fin f.length → Fin (r + 1)) :=
    ∑' h : ChannelIx c.family, ∑' z : Fin (vacuumPairs c + vacuumPairs c) → JetLeg × Pt,
      B.vacuumInitialLabelMass e ⟨r, c⟩ ⟨owner, h, z, fun _ _ => .regular⟩
  have hL (c : SourceRGVacuumColorDatum (r + 1)) :
      (∑' a, B.vacuumInitialLabelMass e ⟨r, c⟩ a) = ∑ owner, L c owner := by
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply Finset.sum_congr rfl
    intro owner _
    rw [ENNReal.tsum_sigma']
    apply tsum_congr
    intro h
    rw [ENNReal.tsum_prod']
    exact tsum_congr (B.vacuumInitialLabelMass_sum_components e ⟨r, c⟩ owner h)
  let cost (c : SourceRGVacuumColorDatum (r + 1)) :=
    ENNReal.ofReal ((Nat.card (JetKernelOneStepWickHistories c.family.blackVertex c.family.whiteVertex) : ℝ) /
      ((r + 1).factorial : ℝ) * lam ^ r * ∏ i, θ ^ (c.degree i + 2))
  have hcard (c : SourceRGVacuumColorDatum (r + 1)) (owner : Fin f.length → Fin (r + 1)) :
      W * L c owner ≤ T owner * (cost c * ∏ i, M c owner i) := by
    let a := ((r + 1).factorial : ℝ)⁻¹ * lam ^ r * ∏ i, θ ^ (c.degree i + 2)
    have ha : 0 ≤ a := by
      have := S.line_pos
      have := S.gram_pos
      unfold a lam θ
      positivity
    unfold L
    rw [← ENNReal.tsum_mul_left, tsum_fintype]
    calc
      _ ≤ ∑ _h : ChannelIx c.family, T owner * ENNReal.ofReal a * ∏ i, M c owner i :=
        Finset.sum_le_sum fun h _ => B.vacuumInitial_countedHistory hz e ⟨r, c⟩ owner h hb hρ S hC hO hMass
      _ = _ := by
        have he : (Fintype.card (ChannelIx c.family) : ENNReal) * ENNReal.ofReal a = cost c := by
          unfold cost a
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          rw [Nat.card_eq_fintype_card]
          change _ = (Fintype.card (ChannelIx c.family) : ℝ) / _ * _ * _
          ring
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← he]
        ac_rfl
  have hain (o : Fin f.length → Fin (r + 1)) (i : Fin (r + 1)) (n : ℕ) (l : Fin n → JetLeg) :
      0 ≤ A o i n l := by
    apply mul_nonneg (pow_nonneg S.scale_pos.le _)
    unfold vacuumInitialLabelBudget
    split
    · exact wickChildLabelBudget_nonneg _ _ _ _
    · exact ENNReal.toReal_nonneg
  change W * (∑' c : SourceRGVacuumColorDatum (r + 1), ∑' a, B.vacuumInitialLabelMass e ⟨r, c⟩ a) ≤ _
  rw [← ENNReal.tsum_mul_left]
  simp_rw [hL, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_le_sum fun owner _ => ?_
  refine (ENNReal.tsum_le_tsum fun c => hcard c owner).trans ?_
  rw [ENNReal.tsum_mul_left]
  have hcount := item5_vacuumColor_count_le_of_labelActivities θ lam b s
    (div_nonneg (Real.sqrt_nonneg _) hb.le) (div_nonneg S.line_pos.le S.gram_pos.le)
    hdegree hb S.scale_pos (A owner) (hain owner)
  exact (mul_le_mul_right hcount (T owner)).trans_eq (mul_assoc ..).symm

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
