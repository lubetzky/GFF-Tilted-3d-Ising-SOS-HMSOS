-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedAlignedFibres
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedCanonicalCoefficient

/-! # Match one actual measured selection to its canonical retained word -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The numbered finite degrees are precisely the even positive
canonical incoming degrees at most twice the grid size. The
canonical index is the complete degree minus two. -/
@[expose] def hmsosSampledShell_completeDegreeEquiv (d : ℕ) :
    Fin d ≃ {f : ℕ // Even (f + 2) ∧ f + 2 ≤ 2 * d} where
  toFun k := ⟨2 * k.val, ⟨k.val + 1, by omega⟩, by omega⟩
  invFun f := ⟨f.val / 2, by have h := f.property.2; omega⟩
  left_inv k := Fin.ext (by change 2 * k.val / 2 = k.val; omega)
  right_inv f := by
    apply Subtype.ext
    change 2 * (f.val / 2) = f.val
    obtain ⟨a, ha⟩ := f.property.1
    omega

/-- The actual measured choice and its canonical Wick choice give the
same exterior row. The coefficient uses the common input product and
field multiplier, and the retained permutation is transported to the
numbered output degree (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_completeSelection_alternatingRows_eq
    (Γ : AddSubgroup (ℤ × ℤ)) {d r m : ℕ} {f e : Fin (r + 1) → ℕ}
    (y : (i : Fin (r + 1)) → Fin (f i) → JetLeg × Q[Γ])
    (black : JetLeg × Q[Γ] → Bool) (S : JetKernelOneStepSelections f e)
    (hEven : ∀ i, Even (f i)) (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetKernelOneStepInputSlots f → Fin m) (k : Fin d) (a : ℂ) :
    let words := fun i => List.ofFn (y i)
    let measured := hmsosSampledShell_completeInputSlotEquiv f y
    let canonical := jetKernelOneStepInputEnum f
    let fast := hmsosSampledShell_completeFastSelection f y (fun i => (S i).val)
    let M := firstTreeChoiceRole (black ∘ firstTreeInputSlotLabel words) fast
    let P := jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (black (y i j)))
    let fM := firstTreeRoleCount M .external
    let fP := firstTreeRoleCount P .external
    ∀ (hM : firstTreeRoleCount M .fastWhite = firstTreeRoleCount M .fastBlack)
      (hP : firstTreeRoleCount P .fastWhite = firstTreeRoleCount P .fastBlack)
      (hm : fM = 2 * (k.val + 1)),
    let mCoef := hmsosSampledShell_choiceCoefficient C (firstTreeInputWordFamily words) M hM
      (b ∘ measured.symm) (w ∘ measured.symm)
    let pCoef := hmsosSampledShell_choiceCoefficient C (jetKernelOneStepInputFamily f) P hP
      (b ∘ canonical.symm) (w ∘ canonical.symm)
    let label (u : JetKernelOneStepInputSlots f) := y u.1 u.2
    let mWord (u : Fin (2 * (k.val + 1))) :=
      label (measured.symm (firstTreeRoleExternalSlot M hM (Fin.cast hm.symm u)))
    ∃ hp : fP = 2 * (k.val + 1),
      let pWord (u : Fin (2 * (k.val + 1))) :=
        label (canonical.symm (firstTreeRoleExternalSlot P hP (Fin.cast hp.symm u)))
      hmsosSampledShell_alternatingAbsoluteRow Γ
        (hmsosSampledShell_atAbsoluteWord Γ ⟨k, mWord⟩ (a * mCoef)) =
      hmsosSampledShell_alternatingAbsoluteRow Γ
        (hmsosSampledShell_atAbsoluteWord Γ ⟨k, pWord⟩ (a * pCoef)) := by
  intro words measured canonical fast M P fM fP hM hP hm mCoef pCoef label mWord
  obtain ⟨hf, π, hslots, hcoef⟩ :=
    hmsosSampledShell_completeSelection_coefficient_eq y black S hEven C b w hM hP
  let hp := hf.symm.trans hm
  let σ := (finCongr hm).permCongr π
  have hword : (fun u : Fin (2 * (k.val + 1)) =>
      label (canonical.symm (firstTreeRoleExternalSlot P hP (Fin.cast hp.symm u)))) =
      mWord ∘ σ := by
    funext u
    have he := congrArg label (hslots (Fin.cast hm.symm u))
    exact he
  have hsign : (σ.sign : ℂ) = (π.sign : ℂ) := by
    rw [show σ = (finCongr hm).permCongr π from rfl, Equiv.Perm.sign_permCongr]
  have hsq : (π.sign : ℂ) * (π.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or π.sign with h | h <;> simp [h]
  have hcoeff : (σ.sign : ℂ) * (a * mCoef) = a * pCoef := by
    rw [hsign, show mCoef = (π.sign : ℂ) * pCoef from hcoef]
    calc
      _ = a * (((π.sign : ℂ) * (π.sign : ℂ)) * pCoef) := by ac_rfl
      _ = _ := by rw [hsq, one_mul]
  refine ⟨hp, ?_⟩
  dsimp only
  rw [hword, ← hcoeff]
  exact (hmsosSampledShell_alternatingAtAbsoluteWord_perm Γ ⟨k, mWord⟩ σ (a * mCoef)).symm

/-- Summing a finite prefix of the weighted outgoing row of signed
channels costs at most their joint absolute mass. Each channel pays
only the weight of its actual retained word. This applies to either
image class, with its own choice of channel index (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_wordRows_partialMass_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {d : ℕ} {I : ℕ → Type*}
    (out : (r : ℕ) → I r → HmsosSampledShellAbsoluteWord Γ d)
    (c : (r : ℕ) → I r → ℂ)
    (W : HmsosSampledShellAbsoluteWord Γ d → ℝ) (hW : ∀ q, 0 ≤ W q)
    (hRows : ∀ r, Summable (fun i => ‖c r i‖))
    (hMass : Summable (fun p : Sigma I => W (out p.1 p.2) * ‖c p.1 p.2‖)) (R : ℕ) :
    (∑ r ∈ Finset.range R, ∑ q, W q *
      ‖∑' i, hmsosSampledShell_atAbsoluteWord Γ (out r i) (c r i) q‖) ≤
      ∑' p : Sigma I, W (out p.1 p.2) * ‖c p.1 p.2‖ := by
  classical
  let F r (i : I r) (q : HmsosSampledShellAbsoluteWord Γ d) :=
    hmsosSampledShell_atAbsoluteWord Γ (out r i) (c r i) q
  let mass r (i : I r) := W (out r i) * ‖c r i‖
  have hmass (p : Sigma I) : 0 ≤ mass p.1 p.2 := mul_nonneg (hW _) (norm_nonneg _)
  have hOrder (r : ℕ) :
      (∑ q, W q * ‖∑' i, F r i q‖) ≤ ∑' i, mass r i := by
    have hF (q : HmsosSampledShellAbsoluteWord Γ d) : Summable (fun i => ‖F r i q‖) := by
      apply (hRows r).of_nonneg_of_le (fun _ => norm_nonneg _)
      intro i
      unfold F hmsosSampledShell_atAbsoluteWord
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
    have hOne (i : I r) : (∑ q, W q * ‖F r i q‖) = mass r i := by
      rw [Finset.sum_eq_single (out r i)]
      · simp only [F, mass, hmsosSampledShell_atAbsoluteWord, ite_true]
      · intro q _ hne
        simp only [F, hmsosSampledShell_atAbsoluteWord, ite_eq_right (Ne.symm hne), norm_zero, mul_zero]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    calc
      _ ≤ ∑ q, W q * ∑' i, ‖F r i q‖ :=
        Finset.sum_le_sum (fun q _ => mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (hF q)) (hW q))
      _ = ∑' i, ∑ q, W q * ‖F r i q‖ := by
        simp_rw [← tsum_mul_left]
        exact (Summable.tsum_finsetSum (fun q _ => (hF q).mul_left (W q))).symm
      _ = _ := tsum_congr hOne
  have hOrders := ((summable_sigma_of_nonneg hmass).mp hMass).2
  refine (Finset.sum_le_sum (fun r _ => hOrder r)).trans ?_
  rw [hMass.tsum_sigma]
  exact hOrders.sum_le_tsum _ (fun r _ => tsum_nonneg (fun i => hmass ⟨r, i⟩))

end TiltedIsing.Impl.Transfer

end
