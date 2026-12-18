-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellChildShift
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceOneShellPlanarAnchorProfile

/-! # Child-shift mass with a single planar spatial weight -/

public section

namespace TiltedIsing.Impl.RG

open Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The shift-summed input in the coordinates of the ordinary history
mass. The divisor accounts for the weight which that mass supplies on
the fermion tuple. -/
@[expose] noncomputable def sourcedShiftInput (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (κ s : ℝ)
    (i : Fin (r + 1)) (β : Fin (a.words i).length → JetLeg)
    (x : Fin (a.words i).length → ℤ × ℤ) : ℂ :=
  sourcedShiftSummedKernel Γ a root e K κ s i β x /
    (Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (sourcedNoSources i) x))) : ℂ)

/-- Including the ordinary history mass's weight recovers exactly the
weighted absolute sum over the allowed child shifts. -/
theorem sourcedShiftInput_weighted_norm (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ) (κ s : ℝ)
    (i : Fin (r + 1)) (β : Fin (a.words i).length → JetLeg)
    (x : Fin (a.words i).length → ℤ × ℤ) :
    Real.exp (κ * Real.sqrt (s * planarTupleDiameter (Sum.elim (sourcedNoSources i) x))) *
      ‖sourcedShiftInput Γ a root e K κ s i β x‖ =
      ∑' γ : SourcedShiftSlot Γ root m i,
        Real.exp (κ * Real.sqrt (s * planarTupleDiameter
          (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖ := by
  unfold sourcedShiftInput sourcedShiftSummedKernel
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (tsum_nonneg (fun _ => by positivity))]
  field_simp [Real.exp_ne_zero]

/-- The shifted score spends the same spatial reserve as the unshifted
score, with only one planar weight for each child. -/
theorem sourcedChildShiftScore_le_single_weight (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ) (root : Fin (r + 1))
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → ℤ × ℤ)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    {ι : Type*} [Fintype ι] (eOut : ι → ℤ × ℤ)
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (κ c s lam : ℝ) (hκ : 0 ≤ κ) (hc : 0 ≤ c) (hs : 0 < s)
    (hroot : 0 < m root)
    (hsep : ∀ i (j₁ : Fin (m i)) (j₀ : Fin (m root)) (γ : Γ), γ ≠ 0 →
      lam ≤ ‖rgIntegerDisplacement (e i j₁ + γ.val - e root j₀)‖)
    (hKs : ∀ i (β : Fin (a.words i).length → JetLeg) (x : Fin (a.words i).length → ℤ × ℤ),
      Summable (fun γ : SourcedShiftSlot Γ root m i =>
      Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (e i) (fun j => x j - γ.val.val)))) * ‖K i β (fun j => x j - γ.val.val)‖))
    (v : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    Summable (fun η : (i : Fin (r + 1)) → SourcedShiftSlot Γ root m i =>
      ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (η i).val)) v)‖) ∧
    sourcedChildShiftScore Γ a h g root m K eOut κ s v ≤
      Real.exp (-(c * Real.sqrt (s * lam))) *
        sourcedLiftedHistoryMass a h g (sourcedShiftInput Γ a root e K (κ + c) s)
          sourcedNoSources (κ + c) s v := by
  let z : Fin (q + q + n) → ℤ × ℤ := fun j => (v j).2
  let child := fun i (j : Fin (a.words i).length) => z ((a.words i).get j)
  let lab := fun i (j : Fin (a.words i).length) => (v ((a.words i).get j)).1
  let Sl := fun i => SourcedShiftSlot Γ root m i
  let f : (i : Fin (r + 1)) → Sl i → ℝ := fun i γ =>
    Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
      (Sum.elim (e i) (fun j => child i j - γ.val.val)))) *
      ‖K i (lab i) (fun j => child i j - γ.val.val)‖
  have hf : ∀ i γ, 0 ≤ f i γ := fun i γ => by positivity
  let G : ((i : Fin (r + 1)) → Sl i) → ℝ := fun η => ∏ i, f i (η i)
  have hG : 0 ≤ G := fun η => Finset.prod_nonneg (fun i _ => hf i (η i))
  -- the product family is summable, with sum at most the product of sums
  have hpart : ∀ T : Finset ((i : Fin (r + 1)) → Sl i),
      ∑ η ∈ T, G η ≤ ∏ i, ∑' γ, f i γ := by
    intro T
    let t : (i : Fin (r + 1)) → Finset (Sl i) := fun i => T.image (fun η => η i)
    have hsub : T ⊆ Fintype.piFinset t := by
      intro η hη
      rw [Fintype.mem_piFinset]
      intro i
      exact Finset.mem_image_of_mem _ hη
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun η _ _ => hG η)).trans ?_
    rw [← Finset.prod_univ_sum]
    exact Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg (fun γ _ => hf i γ))
      (fun i _ => (hKs i (lab i) (child i)).sum_le_tsum _ (fun γ _ => hf i γ))
  have hGs : Summable G := summable_of_sum_le hG hpart
  have hGle : (∑' η, G η) ≤ ∏ i, ∑' γ, f i γ := Real.tsum_le_of_sum_le hG hpart
  -- the shifted input product
  have hF (η : (i : Fin (r + 1)) → Sl i) :
      ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (η i).val)) v)‖ =
        ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ := by
    unfold jetKernelOneStepInputProduct
    rw [norm_prod]
    apply Finset.prod_congr rfl
    intro i _
    congr 2
    funext j
    have ho : a.owner ((a.words i).get j) = i := a.support i _ (List.get_mem _ _)
    simp only [sourcedChildShift, ho, Pi.neg_apply, AddSubgroup.coe_neg, child, z,
      sub_eq_add_neg]
  -- the line weights
  let lw : ℝ := ∏ k : Fin h.1.val.toList.length, jetKernelOneStepLineWeight (κ + c) s
    (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k))) -
      z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k))))
  have hlw : 0 ≤ lw := Finset.prod_nonneg (fun _ _ => (Real.exp_pos _).le)
  let wq : ℝ := Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim (fun i => (eOut i : Q[Γ])) (fun i => ((v (Fin.natAdd (q + q) i)).2 : Q[Γ])))))
  let ec : ℝ := Real.exp (c * Real.sqrt (s * lam))
  have hec : 0 < ec := Real.exp_pos _
  let T : ((i : Fin (r + 1)) → Sl i) → ℝ := fun η =>
    if ∃ i, (η i).val ≠ 0 then
      ‖jetKernelOneStepInputProduct a K (sourcedChildShift Γ a (-(fun i => (η i).val)) v)‖
    else 0
  have hT0 : ∀ η, 0 ≤ T η := fun η => by
    dsimp only [T]
    split_ifs <;> positivity
  -- one shifted configuration
  have hTη (η : (i : Fin (r + 1)) → Sl i) : wq * T η * ec ≤ lw * G η := by
    dsimp only [T]
    split_ifs with hne
    · obtain ⟨i₀, hi₀⟩ := hne
      have hm : 0 < m i₀ := by
        rcases Nat.eq_zero_or_pos (m i₀) with h0 | h0
        · exact absurd ((η i₀).property (Or.inr h0)) hi₀
        · exact h0
      have hres := sourcedChildShift_weight_reserve Γ a h root z e (fun i => (η i).val.val)
        (fun i => (η i).val.property)
        (by
          have := (η root).property (Or.inl rfl)
          simp only [this, ZeroMemClass.coe_zero])
        eOut hOut i₀ ⟨0, hm⟩ ⟨0, hroot⟩ κ c s lam hκ hc hs.le
        (hsep i₀ ⟨0, hm⟩ ⟨0, hroot⟩ (η i₀).val hi₀)
      dsimp only at hres
      rw [hF η]
      have hK0 : 0 ≤ ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ :=
        Finset.prod_nonneg (fun _ _ => norm_nonneg _)
      calc wq * (∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖) * ec
          = (wq * ec) * ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ := by ring
        _ ≤ ((∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
              (Sum.elim (e i) (fun j => child i j - (η i).val.val))))) * lw) *
              ∏ i, ‖K i (lab i) (fun j => child i j - (η i).val.val)‖ :=
            mul_le_mul_of_nonneg_right hres hK0
        _ = lw * G η := by
            simp only [G, f, Finset.prod_mul_distrib]
            ring
    · simp only [mul_zero, zero_mul]
      exact mul_nonneg hlw (hG η)
  have hTle (η : (i : Fin (r + 1)) → Sl i) : T η ≤ (lw / (wq * ec)) * G η := by
    have hpos : 0 < wq * ec := mul_pos (Real.exp_pos _) hec
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith [hTη η]
  have hTs : Summable T := (hGs.mul_left _).of_nonneg_of_le hT0 hTle
  refine ⟨hGs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun η => ?_), ?_⟩
  · rw [hF]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro i _
    apply le_mul_of_one_le_left (norm_nonneg _)
    exact Real.one_le_exp (by positivity)
  -- assemble
  have hsumT : wq * (∑' η, T η) * ec ≤ lw * ∏ i, ∑' γ, f i γ := by
    have h1 : wq * (∑' η, T η) * ec = ∑' η, wq * T η * ec := by
      rw [← tsum_mul_left, ← tsum_mul_right]
    rw [h1]
    refine ((hTs.mul_left wq).mul_right ec).tsum_le_tsum hTη (hGs.mul_left lw) |>.trans ?_
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hGle hlw
  have hmass := sourcedLiftedHistoryMass_eq_root_area a h g
    (sourcedShiftInput Γ a root e K (κ + c) s) sourcedNoSources (κ + c) s hs v
  dsimp only at hmass
  rw [hmass]
  have hprod :
      (∏ i, Real.exp ((κ + c) * Real.sqrt (s * planarTupleDiameter
        (Sum.elim (sourcedNoSources i) (child i))))) *
      ‖jetKernelOneStepInputProduct a (sourcedShiftInput Γ a root e K (κ + c) s) v‖ =
      ∏ i, ∑' γ, f i γ := by
    unfold jetKernelOneStepInputProduct
    rw [norm_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun i _ =>
      sourcedShiftInput_weighted_norm Γ a root e K (κ + c) s i (lab i) (child i))
  let tr := ‖contractionCovarianceProduct
    (jetKernelOneStepCovariance g (fun j => v (Fin.castAdd n j))) h.2.val‖
  change _ ≤ _ * ((s ^ 2)⁻¹ *
    (‖jetKernelOneStepInputProduct a (sourcedShiftInput Γ a root e K (κ + c) s) v‖ *
      tr * ((∏ i, _) * lw)))
  have hscore : sourcedChildShiftScore Γ a h g root m K eOut κ s v =
      (s ^ 2)⁻¹ * tr * (wq * ∑' η, T η) := by
    unfold sourcedChildShiftScore
    ring
  rw [hscore, Real.exp_neg]
  have hmain : wq * (∑' η, T η) ≤ ec⁻¹ * (lw * ∏ i, ∑' γ, f i γ) := by
    rw [le_inv_mul_iff₀ hec]
    simpa only [mul_comm ec] using hsumT
  calc
    _ ≤ (s ^ 2)⁻¹ * tr * (ec⁻¹ * (lw * ∏ i, ∑' γ, f i γ)) :=
      mul_le_mul_of_nonneg_left hmain (mul_nonneg (by positivity) (norm_nonneg _))
    _ = _ := by rw [← hprod]; ring

end TiltedIsing.Impl.RG
