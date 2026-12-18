-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedPreparedFourierTest
import Mathlib.Tactic

/-! # Signed incoming-slot transport of a prepared Fourier test -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory

private theorem branchAlternatization_domDomCongr_apply {n : ℕ}
    (R : MultilinearMap ℂ (fun _ : Fin n => PlaneField) ℂ) (σ : Equiv.Perm (Fin n))
    (V : Fin n → PlaneField) :
    (R.domDomCongr σ).alternatization V = Equiv.Perm.sign σ • R.alternatization V := by
  classical
  rw [MultilinearMap.alternatization_apply, MultilinearMap.alternatization_apply, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  simp only [Equiv.coe_mulRight, MultilinearMap.domDomCongr_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.sign_mul, smul_smul, mul_left_comm (Equiv.Perm.sign σ), Int.units_mul_self,
    mul_one]

private theorem branchResponse_alternatization_domDomCongr {d : ℕ}
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ)
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) (P : TreeWords) :
    P.response d (R.domDomCongr σ).alternatization.toMultilinearMap =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * P.response d R.alternatization.toMultilinearMap := by
  induction P with
  | nil => simp [TreeWords.response]
  | cons M P ih =>
    obtain ⟨d', M⟩ := M
    simp only [TreeWords.response, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, mul_add (((Equiv.Perm.sign σ : ℤ) : ℂ))]
    by_cases h : d' = d
    · subst d'
      simp only [dite_true, AlternatingMap.coe_multilinearMap,
        branchAlternatization_domDomCongr_apply, Units.smul_def, zsmul_eq_mul]
      ring
    · simp [h]

/-- A routed Fourier density may number the chosen crossing leg first.
After restoring the original incoming slot order, the tested prepared
series still has the same signed sum for the two child families. -/
theorem printedPreparedBranch_permutedFourierResponse_hasSum_of_conserving
    {ι : Type} [Countable ι] {X : Type*} [MeasurableSpace X] (μ : Measure X) {w : ι → ℝ}
    {P Q : Position → ι → TreeWords} {N J : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (D : TiltedIsing.Impl.RG.InfraredShellData) (z : ℝ)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (J + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (K : X → FreeMomenta (2 * d + 1))
    (hK : Measurable K) (g : X → ℂ) (hg : Integrable g μ)
    (hSupport : ∀ x, g x ≠ 0 → ∀ i, torusConservingMomenta c (K x) i ∈ allowedModes (J + 1))
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    let K' := torusConservingMomenta c ∘ K
    let R := printedBranchFourierResponse μ c K' ((printedBranchConservingTuple_measurable c).comp hK) g hg
    let A := (R.domDomCongr σ).alternatization.toMultilinearMap
    ∃ v : ℂ,
      HasSum (fun i => TreeWords.response ((P 0 i).flatMap (prepareWord z)) d A) v ∧
      HasSum (fun i => TreeWords.response ((Q 0 i).flatMap (prepareWord z)) d A) v := by
  intro K' R A
  obtain ⟨v, h₁, h₂⟩ := printedPreparedBranch_fourierResponse_hasSum_of_conserving μ
    hP hQ hw D z hEq d c K hK g hg hSupport
  exact ⟨_, (h₁.mul_left ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr_fun
    (fun i => branchResponse_alternatization_domDomCongr R σ _),
    (h₂.mul_left ((Equiv.Perm.sign σ : ℤ) : ℂ)).congr_fun
    (fun i => branchResponse_alternatization_domDomCongr R σ _)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
