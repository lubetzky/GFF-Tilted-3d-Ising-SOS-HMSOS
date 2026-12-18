-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAlternatingWords
import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedOutputOrientation
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Signed regrouping of complete outgoing words -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

/-- A coefficient supported at its one ordered outgoing word. -/
@[expose] noncomputable def hmsosSampledShell_atAbsoluteWord
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (out : HmsosSampledShellAbsoluteWord Γ d) (c : ℂ)
    (q : HmsosSampledShellAbsoluteWord Γ d) : ℂ := by
  classical
  exact if out = q then c else 0

/-- Permuting the retained slots and including their sign preserves the
exterior readout of an individual complete word. This covers repeated
quotient sites and unequal output degrees (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_alternatingAtAbsoluteWord_perm
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (out : HmsosSampledShellAbsoluteWord Γ d)
    (π : Equiv.Perm (Fin (2 * (out.1.val + 1)))) (c : ℂ) :
    hmsosSampledShell_alternatingAbsoluteRow Γ
      (hmsosSampledShell_atAbsoluteWord Γ ⟨out.1, out.2 ∘ π⟩ ((π.sign : ℂ) * c)) =
    hmsosSampledShell_alternatingAbsoluteRow Γ (hmsosSampledShell_atAbsoluteWord Γ out c) := by
  classical
  obtain ⟨k, out⟩ := out
  funext ⟨l, q⟩
  unfold hmsosSampledShell_alternatingAbsoluteRow
  by_cases h : k = l
  · subst l
    let n := 2 * (k.val + 1)
    let row (x : Fin n → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :=
      if out = x then c else 0
    let row' (x : Fin n → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :=
      if out ∘ π = x then (π.sign : ℂ) * c else 0
    have hrow (x : Fin n → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
        hmsosSampledShell_atAbsoluteWord Γ ⟨k, out⟩ c ⟨k, x⟩ = row x := by
      by_cases hx : out = x <;> simp [hmsosSampledShell_atAbsoluteWord, row, hx]
    have hrow' (x : Fin n → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
        hmsosSampledShell_atAbsoluteWord Γ ⟨k, out ∘ π⟩ ((π.sign : ℂ) * c) ⟨k, x⟩ =
          row' x := by
      by_cases hx : out ∘ π = x <;> simp [hmsosSampledShell_atAbsoluteWord, row', hx]
    simp only [hrow, hrow']
    apply congrArg (((n.factorial : ℂ)⁻¹) * ·)
    rw [← Equiv.sum_comp (Equiv.mulRight π) (fun σ : Equiv.Perm (Fin n) =>
      (σ.sign : ℂ) * row' (q ∘ σ))]
    apply Finset.sum_congr rfl
    intro σ _
    have he : out ∘ π = q ∘ (σ * π : Equiv.Perm (Fin n)) ↔ out = q ∘ σ := by
      constructor
      · intro h
        funext i
        have hi := congrFun h (π.symm i)
        simpa only [Function.comp_apply, Equiv.Perm.mul_apply, Equiv.apply_symm_apply] using hi
      · intro h
        rw [h]
        rfl
    have hs : (π.sign : ℂ) * (π.sign : ℂ) = 1 := by
      rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
    change (((σ * π : Equiv.Perm (Fin n)).sign : ℂ) *
        row' (q ∘ (σ * π : Equiv.Perm (Fin n)))) = _
    by_cases hq : out = q ∘ σ
    · simp only [row, row', ite_eq_left hq, ite_eq_left (he.mpr hq), map_mul,
        Units.val_mul, Int.cast_mul, mul_assoc]
      rw [← mul_assoc ((π.sign : ℂ)), hs, one_mul]
    · simp only [row, row', ite_eq_right hq, ite_eq_right (fun h => hq (he.mp h)), mul_zero]
  · have hne (y : Fin (2 * (k.val + 1)) → JetLeg × ((ℤ × ℤ) ⧸ Γ))
        (z : Fin (2 * (l.val + 1)) → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
        (⟨k, y⟩ : HmsosSampledShellAbsoluteWord Γ d) ≠ ⟨l, z⟩ :=
      fun e => h (congrArg Sigma.fst e)
    simp only [hmsosSampledShell_atAbsoluteWord, hne, ite_false, mul_zero,
      Finset.sum_const_zero]

/-- Exterior averaging commutes with a jointly controlled sum of signed
word rows. The absolute hypotheses are at each outgoing word, including
its permutations (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_alternatingAbsoluteRow_tsum_wordRows
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} {I : Type*}
    (F : I → HmsosSampledShellAbsoluteWord Γ d → ℂ)
    (hF : ∀ q, Summable (fun i => ‖F i q‖)) (q : HmsosSampledShellAbsoluteWord Γ d) :
    hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' i, F i q) q =
      ∑' i, hmsosSampledShell_alternatingAbsoluteRow Γ (F i) q := by
  let n := 2 * (q.1.val + 1)
  let f (i : I) (σ : Equiv.Perm (Fin n)) := (σ.sign : ℂ) * F i ⟨q.1, q.2 ∘ σ⟩
  have hs (σ : Equiv.Perm (Fin n)) : Summable (fun i => f i σ) :=
    ((hF ⟨q.1, q.2 ∘ σ⟩).of_norm).mul_left _
  change (n.factorial : ℂ)⁻¹ * (∑ σ : Equiv.Perm (Fin n),
    (σ.sign : ℂ) * ∑' i, F i ⟨q.1, q.2 ∘ σ⟩) =
    ∑' i, (n.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin n), f i σ
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => hs σ)]
  exact congrArg ((n.factorial : ℂ)⁻¹ * ·) (Finset.sum_congr rfl (fun _ _ => tsum_mul_left.symm))

/-- An absolute majorant on the signed lift terms controls their sum in the
measured retained slots and identifies its exterior average order by order
with the same lift terms read in canonical slots. The hypotheses on the
coefficients contain the exact logarithmic and complete-input normalizations
before this reindexing (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_alignedOrders_of_signedWordFibres
    (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} {I : ℕ → Type*}
    (out : (r : ℕ) → I r → HmsosSampledShellAbsoluteWord Γ d)
    (π : (r : ℕ) → (i : I r) → Equiv.Perm (Fin (2 * ((out r i).1.val + 1))))
    (c : (r : ℕ) → I r → ℂ)
    (hSum : Summable (fun p : Sigma I => ‖c p.1 p.2‖)) :
    let canonical r q := ∑' i : I r, hmsosSampledShell_atAbsoluteWord Γ (out r i) (c r i) q
    let aligned r q := ∑' i : I r, hmsosSampledShell_atAbsoluteWord Γ
      ⟨(out r i).1, (out r i).2 ∘ π r i⟩ (((π r i).sign : ℂ) * c r i) q
    (∀ q, Summable (fun r => ‖aligned r q‖)) ∧
      ∀ r, hmsosSampledShell_alternatingAbsoluteRow Γ (aligned r) =
        hmsosSampledShell_alternatingAbsoluteRow Γ (canonical r) := by
  classical
  intro canonical aligned
  let F r (i : I r) := hmsosSampledShell_atAbsoluteWord Γ (out r i) (c r i)
  let A r (i : I r) := hmsosSampledShell_atAbsoluteWord Γ
    ⟨(out r i).1, (out r i).2 ∘ π r i⟩ (((π r i).sign : ℂ) * c r i)
  have hCanonical (r : ℕ) (i : I r) (q : HmsosSampledShellAbsoluteWord Γ d) :
      ‖F r i q‖ ≤ ‖c r i‖ := by
    dsimp only [F, hmsosSampledShell_atAbsoluteWord]
    split_ifs with h
    · exact le_rfl
    · rw [norm_zero]
      exact norm_nonneg _
  have hAligned (r : ℕ) (i : I r) (q : HmsosSampledShellAbsoluteWord Γ d) :
      ‖A r i q‖ ≤ ‖c r i‖ := by
    dsimp only [A, hmsosSampledShell_atAbsoluteWord]
    split_ifs with h
    · rw [norm_mul, firstTree_unitSign_norm, one_mul]
    · rw [norm_zero]
      exact norm_nonneg _
  obtain ⟨hRows, hOrders⟩ := (summable_sigma_of_nonneg
    (fun p : Sigma I => norm_nonneg (c p.1 p.2))).mp hSum
  have hA (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :
      Summable (fun i => ‖A r i q‖) :=
    (hRows r).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hAligned r i q)
  have hF (r : ℕ) (q : HmsosSampledShellAbsoluteWord Γ d) :
      Summable (fun i => ‖F r i q‖) :=
    (hRows r).of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hCanonical r i q)
  refine ⟨fun q => hOrders.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => ?_), fun r => ?_⟩
  · exact (norm_tsum_le_tsum_norm (hA r q)).trans
      ((hA r q).tsum_le_tsum (fun i => hAligned r i q) (hRows r))
  · funext q
    change hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' i, A r i q) q =
      hmsosSampledShell_alternatingAbsoluteRow Γ (fun q => ∑' i, F r i q) q
    rw [hmsosSampledShell_alternatingAbsoluteRow_tsum_wordRows Γ (A r) (hA r),
      hmsosSampledShell_alternatingAbsoluteRow_tsum_wordRows Γ (F r) (hF r)]
    exact tsum_congr (fun i => congrFun
      (hmsosSampledShell_alternatingAtAbsoluteWord_perm Γ (out r i) (π r i) (c r i)) q)

end TiltedIsing.Impl.Transfer

end
