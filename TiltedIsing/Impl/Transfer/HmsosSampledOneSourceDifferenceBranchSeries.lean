-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceCount
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceUncenteredRemainderSeries
import Mathlib.Tactic

/-! # Absolute branching difference series on the sampled source chart -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- The half-scale majorant of one ordered branch with one marked input. -/
@[expose] noncomputable def sourceRGRescaledBranchDifferenceWeight
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ ρ s cΓ : ℝ)
    (ζ : ℂ) {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (K : Fin (r + 1) → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) : ℝ :=
  let n := d.external
  let a := Real.sqrt (‖ζ⁻¹‖ / 2)
  4 * ((r + 1).factorial : ℝ)⁻¹ *
    (a * (ρ * Real.sqrt s)) ^ n *
    (sourceAnchoredAreaWeight κ s 0 x *
      sourceRGRescaledColorRowMass g s cΓ d K α x / (n.factorial : ℝ))

/-- Complete-degree branching blocks for the positive difference sum. -/
abbrev SourceRGRescaledBranchDifferenceFiber (z : HmsosSampledSourceBranchIndex) :=
  Σ d : SourceRGBilinearOutgoingSector z.2.2,
    (Fin d.datum.external → JetLeg) × (Fin d.datum.external → ℤ × ℤ)

/-- Nonnegative positive difference terms grouped in complete degrees. -/
@[expose] noncomputable def sourceRGRescaledCountedBranchTerm
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ ρ s cΓ : ℝ)
    (ζ : ℂ) (A B : SourceRGRawKernel) (z : HmsosSampledSourceBranchIndex)
    (u : SourceRGRescaledBranchDifferenceFiber z) : ℝ :=
  if ∀ i, 2 ≤ z.2.2 i ∧ Even (z.2.2 i) then
    sourceRGRescaledBranchDifferenceWeight g κ ρ s cΓ ζ
      (SourceRGBilinearOutgoingSector.datum (f := z.2.2) u.1)
      (Function.update (fun _ => B) z.2.1 A) u.2.1 u.2.2
  else 0

set_option backward.isDefEq.respectTransparency false in
private theorem sourceRGRescaledCountedBranchTerm_blockBound
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (A B : SourceRGRawKernel)
    (hB : ∀ n α x t, ‖B n α (fun j => x j + t)‖ = ‖B n α x‖)
    (r : ℕ) (root : Fin (r + 2)) (f : Fin (r + 2) → ℕ)
    (hf : ∀ i, 2 ≤ f i ∧ Even (f i)) :
    let m (marked : Prop) (n : ℕ) (K : SourceRGRawKernel) :=
      sourceRGChildMassTerm marked (0 : Fin (n + 2)) κ s 0 K
    let P (f : ℕ) := if 2 ≤ f then
      ((ρ * Real.sqrt s) ^ (f - 2 + 2) / ((f - 2 + 2).factorial : ℝ)) *
        ∑' y, m True (f - 2) A y else 0
    let N (f : ℕ) := if 2 ≤ f then
      ((ρ * Real.sqrt s) ^ (f - 2 + 2) / ((f - 2 + 2).factorial : ℝ)) *
        ∑' y, m False (f - 2) B y else 0
    (∀ n, Summable (m True n A) ∧ Summable (m False n B)) →
    let T := sourceRGRescaledCountedBranchTerm g κ ρ s cΓ ζ A B ⟨r, root, f⟩
    Summable T ∧
      (∑' x, T x) ≤ jetKernelOneStepCountedBranching f
        (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
          ∏ i, Function.update (fun _ : Fin (r + 2) => N) root P i (f i) := by
  intro m P N hm T
  let W := Function.update (fun _ : Fin (r + 2) => B) root A
  let d i := f i - 2
  have hW (i : Fin (r + 2)) (hi : i ≠ root) α x t :
      ‖W i (f i) α (fun j => x j + t)‖ = ‖W i (f i) α x‖ := by
    rw [show W i = B from Function.update_of_ne hi ..]
    exact hB _ _ _ _
  let F i := sourceRGChildMassTerm (i = root) (0 : Fin (d i + 2)) κ s 0 (W i)
  have hF i : Summable (F i) := by
    by_cases hi : i = root
    · subst i
      simpa only [F, W, Function.update_self, eq_self_iff_true] using (hm (d root)).1
    · simpa only [F, W, Function.update_of_ne hi, hi] using (hm (d i)).2
  have he i : ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
      (∑' y, F i y) =
        Function.update (fun _ : Fin (r + 2) => N) root P i (f i) := by
    by_cases hi : i = root
    · subst i
      simp only [F, W, Function.update_self, eq_self, P, (hf root).1, ite_true, d, m]
    · simp only [F, W, Function.update_of_ne hi, hi, N, (hf i).1, ite_true, d, m]
  have hb := sourceRGRescaledColorRowMass_branchBlock_le_of_completeDegreeMass
    G hρ f hf root W hW ζ hF
  have hprod :
      (∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, F i y) =
        ∏ i, Function.update (fun _ : Fin (r + 2) => N) root P i (f i) :=
    Finset.prod_congr rfl (fun i _ => he i)
  change _ ∧ _ ≤ jetKernelOneStepCountedBranching f
    (Real.sqrt (‖ζ⁻¹‖ / 2)) (Real.sqrt cΓ / ρ) (c₁ / cΓ) *
      (∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) * ∑' y, F i y) at hb
  rw [hprod] at hb
  have heT (u : SourceRGRescaledBranchDifferenceFiber ⟨r, root, f⟩) :
      T u = sourceRGRescaledBranchDifferenceWeight g κ ρ s cΓ ζ
        (SourceRGBilinearOutgoingSector.datum (f := f) u.1) W u.2.1 u.2.2 := if_pos hf
  exact ⟨hb.1.congr (fun u => (heT u).symm), (tsum_congr heT).le.trans hb.2⟩

private theorem sourceRGRescaledCountedBranchTerm_sum
    {a τ lam : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) {P N : ℕ → ℝ}
    (hP₀ : ∀ n, 0 ≤ P n) (hN₀ : ∀ n, 0 ≤ N n) (hP : Summable P) (hN : Summable N)
    (hreserve : a + 4 * τ ≤ 1) (hsmall : lam * (∑' n, N n) ≤ 1 / 2)
    {X : HmsosSampledSourceBranchIndex → Type*}
    (T : (z : HmsosSampledSourceBranchIndex) → X z → ℝ)
    (hT : ∀ z u, 0 ≤ T z u)
    (hL : ∀ z, Summable (T z) ∧ (∑' u, T z u) ≤
      jetKernelOneStepCountedBranching z.2.2 a τ lam *
        ∏ i, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P i (z.2.2 i)) :
    Summable (fun u : Σ z, X z => T u.1 u.2) ∧
      (∑' u : Σ z, X z, T u.1 u.2) ≤ 2 * (lam * (∑' n, N n)) * ∑' n, P n := by
  let L (z : HmsosSampledSourceBranchIndex) := ∑' u, T z u
  obtain ⟨hLs, hbound⟩ := sourceFlowBranchingSeries_of_counted_bound ha hτ hlam
    (show 0 ≤ (1 : ℝ) by norm_num) hreserve hN₀ hP₀ hN hP hsmall
    (fun r i f => (L ⟨r, i, f⟩ : ℂ)) (fun r i f => by
      rw [Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg (hT ⟨r, i, f⟩)), one_mul]
      exact (hL ⟨r, i, f⟩).2)
  have hnorm (z : HmsosSampledSourceBranchIndex) : ‖(L z : ℂ)‖ = L z :=
    Complex.norm_real _ |>.trans (Real.norm_of_nonneg (tsum_nonneg (hT z)))
  simp only [hnorm, one_mul] at hLs hbound
  have hs := (summable_sigma_of_nonneg (fun u : Σ z, X z => hT u.1 u.2)).mpr
    ⟨fun z => (hL z).1, hLs⟩
  refine ⟨hs, ?_⟩
  rw [hs.tsum_sigma' (fun z => (hL z).1)]
  exact hbound

set_option backward.isDefEq.respectTransparency false in
/-- The complete positive branching sum spends the pinned degree
budget in the ordinary slots and the unpinned degree budget in the
marked slot. It sums over every ordered branching arity
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledBranchDifferenceWeight_summable_of_degreeMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ ρ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    (ζ : ℂ) (A B : SourceRGRawKernel)
    (hB : ∀ n α x t, ‖B n α (fun j => x j + t)‖ = ‖B n α x‖) :
    let a := Real.sqrt (‖ζ⁻¹‖ / 2)
    let τ := Real.sqrt cΓ / ρ
    let lam := c₁ / cΓ
    let m (marked : Prop) (n : ℕ) (K : SourceRGRawKernel) :=
      sourceRGChildMassTerm marked (0 : Fin (n + 2)) κ s 0 K
    let P (f : ℕ) := if 2 ≤ f then
      ((ρ * Real.sqrt s) ^ (f - 2 + 2) / ((f - 2 + 2).factorial : ℝ)) *
        ∑' y, m True (f - 2) A y else 0
    let N (f : ℕ) := if 2 ≤ f then
      ((ρ * Real.sqrt s) ^ (f - 2 + 2) / ((f - 2 + 2).factorial : ℝ)) *
        ∑' y, m False (f - 2) B y else 0
    (∀ n, Summable (m True n A) ∧ Summable (m False n B)) →
    Summable P → Summable N → a + 4 * τ ≤ 1 → lam * (∑' n, N n) ≤ 1 / 2 →
    let T := sourceRGRescaledCountedBranchTerm g κ ρ s cΓ ζ A B
    Summable (fun u : Σ z, SourceRGRescaledBranchDifferenceFiber z => T u.1 u.2) ∧
      (∑' u : Σ z, SourceRGRescaledBranchDifferenceFiber z, T u.1 u.2) ≤
        2 * (lam * (∑' n, N n)) * ∑' n, P n := by
  classical
  intro a τ lam m P N hm hP hN hreserve hsmall T
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hτ : 0 ≤ τ := div_nonneg (Real.sqrt_nonneg _) hρ.le
  have hlam : 0 ≤ lam := div_nonneg G.line_pos.le G.gram_pos.le
  have hmass₀ (marked : Prop) (n : ℕ) (K : SourceRGRawKernel) (y) :
      0 ≤ m marked n K y := by
    unfold m sourceRGChildMassTerm jetPositionWeight
    split_ifs <;> positivity
  have hP₀ n : 0 ≤ P n := by
    unfold P
    split
    · exact mul_nonneg (by positivity) (tsum_nonneg (hmass₀ True _ A))
    · exact le_rfl
  have hN₀ n : 0 ≤ N n := by
    unfold N
    split
    · exact mul_nonneg (by positivity) (tsum_nonneg (hmass₀ False _ B))
    · exact le_rfl
  have hT (z : HmsosSampledSourceBranchIndex) (u : SourceRGRescaledBranchDifferenceFiber z) :
      0 ≤ T z u := by
    unfold T sourceRGRescaledCountedBranchTerm
    split
    · unfold sourceRGRescaledBranchDifferenceWeight sourceRGRescaledColorRowMass
        sourceRGAlternatingMarkedRowMass sourceAnchoredAreaWeight jetPositionWeight
        jetKernelOneStepKernelMajorant jetKernelOneStepWickMajorant
      positivity
    · exact le_rfl
  let L (z : HmsosSampledSourceBranchIndex) := ∑' u, T z u
  have hL (z : HmsosSampledSourceBranchIndex) :
      Summable (T z) ∧ L z ≤ jetKernelOneStepCountedBranching z.2.2 a τ lam *
        ∏ i, Function.update (fun _ : Fin (z.1 + 2) => N) z.2.1 P i (z.2.2 i) := by
    obtain ⟨r, root, f⟩ := z
    by_cases hf : ∀ i, 2 ≤ f i ∧ Even (f i)
    · exact sourceRGRescaledCountedBranchTerm_blockBound G hρ ζ A B hB r root f hf hm
    · have hf' (i : Fin (r + 2)) :
          0 ≤ Function.update (fun _ : Fin (r + 2) => N) root P i (f i) := by
        by_cases hi : i = root
        · subst i
          simpa only [Function.update_self] using hP₀ (f root)
        · simpa only [Function.update_of_ne hi] using hN₀ (f i)
      have ht (u : SourceRGRescaledBranchDifferenceFiber ⟨r, root, f⟩) :
          T ⟨r, root, f⟩ u = 0 := ite_eq_right hf
      have hc : 0 ≤ jetKernelOneStepCountedBranching f a τ lam := by
        unfold jetKernelOneStepCountedBranching a τ lam
        positivity [G.line_pos, G.gram_pos]
      refine ⟨summable_zero.congr (fun u => (ht u).symm), ?_⟩
      simp only [L, ht, tsum_zero]
      exact mul_nonneg hc (Finset.prod_nonneg fun i _ => hf' i)
  exact sourceRGRescaledCountedBranchTerm_sum ha hτ hlam hP₀ hN₀ hP hN hreserve hsmall
    T hT hL

/-- The canonical color, marked slot and output row of a branching
difference before regrouping by the complete degree vector. -/
abbrev SourceRGRescaledCanonicalBranchIndex :=
  Σ r : ℕ, Σ d : JetKernelOneStepColorDatum (r + 2),
    Fin (r + 2) × ((Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ))

/-- The active positive outgoing color terms have at least as many
contracted pairs as the edges of a branching tree. -/
abbrev SourceRGRescaledActiveBranchIndex :=
  {z : SourceRGRescaledCanonicalBranchIndex // z.1 + 1 ≤ z.2.1.pairs}

/-- Retain the original signed diagram labels when regrouping a
canonical marked term into its complete-degree fiber. -/
@[expose] noncomputable def sourceRGRescaledActiveBranchIndex_counted
    (z : SourceRGRescaledActiveBranchIndex) :
    Σ v : HmsosSampledSourceBranchIndex, SourceRGRescaledBranchDifferenceFiber v := by
  let r := z.val.1
  let d := z.val.2.1
  let root := z.val.2.2.1
  let f (i : Fin (r + 2)) := d.degree i + 2
  have hret : d.retained ∈ sourceRGBilinearOutgoingRetained d.degree :=
    d.mem_bilinearOutgoingRetained d.external_even d.nonconstant z.property
  let v : SourceRGBilinearOutgoingSector f :=
    ⟨⟨d.retained, hret⟩, d.selection, ⟨d.color, d.balanced, d.nonconstant, d.even⟩⟩
  exact ⟨⟨r, root, f⟩, v, z.val.2.2.2⟩

/-- Restore the canonical branching datum from the complete-degree
label. This keeps both outgoing rows and the index of the marked slot. -/
@[expose] noncomputable def sourceRGRescaledBranchIndex_canonical
    (z : Σ v : HmsosSampledSourceBranchIndex, SourceRGRescaledBranchDifferenceFiber v) :
    SourceRGRescaledCanonicalBranchIndex :=
  ⟨z.1.1, SourceRGBilinearOutgoingSector.datum (f := z.1.2.2) z.2.1, z.1.2.1, z.2.2⟩

private theorem sourceRGRescaledActiveBranchIndex_leftInverse
    (z : SourceRGRescaledActiveBranchIndex) :
    sourceRGRescaledBranchIndex_canonical (sourceRGRescaledActiveBranchIndex_counted z) = z.val := by
  rcases z with ⟨⟨r, d, l, α, x⟩, h⟩
  cases d
  rfl

/-- The complete-degree branching estimate supplies absolute convergence
on the active canonical rows with their marks and physical outgoing
positions unchanged (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledActiveBranchIndex_summable_of_countedMass
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (κ ρ s cΓ : ℝ)
    (ζ : ℂ) (A B : SourceRGRawKernel) :
    let T (z : Σ v : HmsosSampledSourceBranchIndex, SourceRGRescaledBranchDifferenceFiber v) :=
      if ∀ i, 2 ≤ z.1.2.2 i ∧ Even (z.1.2.2 i) then
        sourceRGRescaledBranchDifferenceWeight g κ ρ s cΓ ζ
          (SourceRGBilinearOutgoingSector.datum (f := z.1.2.2) z.2.1)
          (Function.update (fun _ => B) z.1.2.1 A) z.2.2.1 z.2.2.2
      else 0
    Summable T →
    Summable (fun z : SourceRGRescaledActiveBranchIndex =>
      sourceRGRescaledBranchDifferenceWeight g κ ρ s cΓ ζ z.val.2.1
        (Function.update (fun _ => B) z.val.2.2.1 A) z.val.2.2.2.1 z.val.2.2.2.2) := by
  intro T hT
  have hI : Function.Injective sourceRGRescaledActiveBranchIndex_counted := by
    intro x y h
    apply Subtype.ext
    simpa only [sourceRGRescaledActiveBranchIndex_leftInverse] using
      congrArg sourceRGRescaledBranchIndex_canonical h
  apply (hT.comp_injective hI).congr
  intro z
  have hv : ∀ i, 2 ≤ (sourceRGRescaledActiveBranchIndex_counted z).1.2.2 i ∧
      Even ((sourceRGRescaledActiveBranchIndex_counted z).1.2.2 i) := by
    intro i
    exact ⟨by change 2 ≤ z.val.2.1.degree i + 2; omega, z.val.2.1.even i⟩
  simp only [Function.comp_apply, T, ite_eq_left hv]
  let M (v : SourceRGRescaledCanonicalBranchIndex) :=
    sourceRGRescaledBranchDifferenceWeight g κ ρ s cΓ ζ v.2.1
      (Function.update (fun _ => B) v.2.2.1 A) v.2.2.2.1 v.2.2.2.2
  exact congrArg M (sourceRGRescaledActiveBranchIndex_leftInverse z)

end TiltedIsing.Impl.RG
