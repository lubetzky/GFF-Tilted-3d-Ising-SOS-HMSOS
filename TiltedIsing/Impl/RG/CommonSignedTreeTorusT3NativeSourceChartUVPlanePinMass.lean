-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlanePinReadout
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkStepBudget
import Mathlib.Analysis.SpecificLimits.Normed

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem orderedSourceSeed_degreeMass_le_of_fixedWordMass
    (U : SourceWord → Raw) {κ ρ s B L : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {m : ℕ} (e : Fin (m+1) → E) (n : ℕ) (a : Fin n → JetLeg) (hn : 2 ≤ n)
    (hMass :
      let W (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s (Subtype.val ∘ e) z *
        ‖U (List.ofFn (Subtype.val ∘ e)) z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)‖
      Summable W ∧ (∑' z, W z) ≤ B * L^(m+1)) :
    let b := ρ^n * s^((n : ℝ)/2-1) * s^jetWordOrder a / (n.factorial : ℝ)
    let row (p : Fin n → Pt) := ‖U (List.ofFn (Subtype.val ∘ e)) n a p * ∏ i, X (e i)‖
    Summable row ∧ (∑' p, row p) ≤ (B/b) * (‖X‖ * L)^(m+1) := by
  intro b row
  have hb : 0 < b := by dsimp only [b]; positivity
  let addr (p : Fin n → Pt) : SourceRGFixedMarkWord := ⟨⟨n,hn⟩, fun i => (a i,p i)⟩
  have hAddr : Function.Injective addr := by
    intro p q hp
    have hw := eq_of_heq (Sigma.mk.inj_iff.mp hp).2
    exact funext (fun i => congrArg Prod.snd (congrFun hw i))
  let W (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s (Subtype.val ∘ e) z *
    ‖U (List.ofFn (Subtype.val ∘ e)) z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)‖
  obtain ⟨hsW,hbW⟩ := hMass
  have hw : ∀ p, b ≤ sourceRGFixedMarkWordWeight κ ρ s (Subtype.val ∘ e) (addr p) := by
    intro p
    unfold sourceRGFixedMarkWordWeight
    dsimp only [addr,b]
    have hWeight : 1 ≤ sourceRGFixedMarkOutgoingWeight κ s p (Subtype.val ∘ e) :=
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
    gcongr
    exact le_mul_of_one_le_right (by positivity) hWeight
  have hWNonneg (z : SourceRGFixedMarkWord) : 0 ≤ W z := by
    unfold W sourceRGFixedMarkWordWeight sourceRGFixedMarkOutgoingWeight
    positivity
  let c := ‖X‖^(m+1) / b
  have hc : 0 ≤ c := div_nonneg (pow_nonneg (norm_nonneg _) _) hb.le
  have hle p : row p ≤ c * W (addr p) := by
    have hp : ‖∏ i, X (e i)‖ ≤ ‖X‖^(m+1) := by
      rw [norm_prod]
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (Finset.prod_le_prod₀ (s := Finset.univ) (fun (i : Fin (m+1)) _ => norm_nonneg (X (e i)))
          (fun i _ => norm_le_pi_norm X (e i)))
    dsimp only [row]
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left hp (norm_nonneg (U _ _ _ _))).trans ?_
    change _ ≤ ‖X‖^(m+1) / b *
      (sourceRGFixedMarkWordWeight κ ρ s (Subtype.val ∘ e) (addr p) *
        ‖U (List.ofFn (Subtype.val ∘ e)) n a p‖)
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    calc
      _ = ‖X‖^(m+1) * (b * ‖U (List.ofFn (Subtype.val ∘ e)) n a p‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hw p) (norm_nonneg _)) (pow_nonneg (norm_nonneg _) _)
  have hPull : Summable (fun p => W (addr p)) := hsW.comp_injective hAddr
  have hS : Summable (row) := (hPull.mul_left c).of_nonneg_of_le (fun _ => norm_nonneg _) hle
  refine ⟨hS,(hS.tsum_le_tsum hle (hPull.mul_left c)).trans ?_⟩
  rw [tsum_mul_left]
  calc
    _ ≤ c * ∑' z, W z :=
      mul_le_mul_of_nonneg_left (tsum_comp_le_tsum_of_inj hsW hWNonneg hAddr) hc
    _ ≤ c * (B * L^(m+1)) := mul_le_mul_of_nonneg_left hbW hc
    _ = _ := by dsimp only [c]; rw [mul_pow]; ring

private theorem summable_sigma_prod_of_pointMass {I : ℕ → Type*} {Y : Type*}
    [∀ m, Fintype (I m)] (row : (m : ℕ) → I m → Y → ℝ)
    (hn : ∀ m e p, 0 ≤ row m e p) (M : ℕ → ℝ)
    (hM : Summable (fun m => (Fintype.card (I m) : ℝ) * M m))
    (hWord : ∀ m e, Summable (row m e) ∧ (∑' p, row m e p) ≤ M m) :
    Summable (fun z : (Σ m, I m) × Y => row z.1.1 z.1.2 z.2) := by
  let J := Σ m, I m
  let f (i : J) (p : Y) := row i.1 i.2 p
  have hNonneg (i : J) : 0 ≤ ∑' p, f i p := tsum_nonneg (hn i.1 i.2)
  have hGrouped (m : ℕ) : (∑' e : I m, ∑' p, row m e p) ≤ (Fintype.card (I m) : ℝ) * M m := by
    rw [tsum_fintype]
    calc
      _ ≤ ∑ _e : I m, M m := Finset.sum_le_sum (fun e _ => (hWord m e).2)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hOuter : Summable (fun m => ∑' e : I m, ∑' p, row m e p) :=
    hM.of_nonneg_of_le (fun m => tsum_nonneg (fun e => hNonneg ⟨m,e⟩)) hGrouped
  have hg : Summable (fun i : J => ∑' p, f i p) :=
    (summable_sigma_of_nonneg hNonneg).mpr ⟨fun _ => Summable.of_finite, hOuter⟩
  exact (summable_prod_of_nonneg (fun z : J × Y => hn z.1.1 z.1.2 z.2)).mpr
    ⟨fun i => (hWord i.1 i.2).1, hg⟩

private theorem summable_card_sourceWords_of_geometric {E : Type*} [Fintype E]
    {C q : ℝ} (hq : 0 ≤ q) (hSmall : (Fintype.card E : ℝ) * q < 1) :
    Summable (fun m : ℕ => (Fintype.card (Fin (m+1) → E) : ℝ) * (C * q^(m+1))) := by
  let t := (Fintype.card E : ℝ) * q
  have ht : 0 ≤ t := mul_nonneg (Nat.cast_nonneg _) hq
  have hMaj : Summable (fun m : ℕ => C * t^(m+1)) := by
    simpa only [pow_succ, ← mul_assoc] using
      ((summable_geometric_of_lt_one ht hSmall).mul_right t).mul_left C
  refine hMaj.congr (fun m => ?_)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, t, mul_pow]
  ring

/-- A geometric fixed-source bound gives joint summability of the source
words and outgoing positions on the support-indexed source disc. -/
theorem orderedSourceSeed_weightedWords_summable_of_geometricMass
    (U : SourceWord → Raw) {κ ρ s B L : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ)
    (hs : 0 < s) (hL : 0 ≤ L)
    (hMass : ∀ {m : ℕ} (e : Fin (m+1) → CoefficientRgEdge),
      let row (z : SourceRGFixedMarkWord) := sourceRGFixedMarkWordWeight κ ρ s e z *
        ‖U (List.ofFn e) z.1.val (fun i => (z.2 i).1) (fun i => (z.2 i).2)‖
      Summable row ∧ (∑' z, row z) ≤ B * L^(m+1))
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (hSmall : (E.card : ℝ) * ‖X‖ * L < 1)
    (n : ℕ) (a : Fin n → JetLeg) (hn : 2 ≤ n) :
    let J := Σ m : ℕ, Fin (m+1) → E
    Summable (fun z : J × (Fin n → Pt) =>
      ‖U (List.ofFn (Subtype.val ∘ z.1.2)) n a z.2 * ∏ i, X (z.1.2 i)‖) := by
  intro J
  let b := ρ^n * s^((n : ℝ)/2-1) * s^jetWordOrder a / (n.factorial : ℝ)
  let row (m : ℕ) (e : Fin (m+1) → E) (p : Fin n → Pt) :=
    ‖U (List.ofFn (Subtype.val ∘ e)) n a p * ∏ i, X (e i)‖
  have hWord m (e : Fin (m+1) → E) : Summable (row m e) ∧
      (∑' p, row m e p) ≤ (B/b) * (‖X‖ * L)^(m+1) :=
    orderedSourceSeed_degreeMass_le_of_fixedWordMass U hκ hρ hs X e n a hn (hMass _)
  have hCard := summable_card_sourceWords_of_geometric (E := E) (C := B/b)
    (mul_nonneg (norm_nonneg X) hL)
    (by simpa only [Fintype.card_coe, mul_assoc] using hSmall)
  exact summable_sigma_prod_of_pointMass row (fun _ _ _ => norm_nonneg _) _ hCard hWord

end TiltedIsing.Impl.RG.Packet3
