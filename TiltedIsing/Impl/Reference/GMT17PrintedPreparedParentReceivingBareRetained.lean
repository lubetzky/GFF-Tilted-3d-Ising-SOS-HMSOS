-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareOrderedSum
import TiltedIsing.Impl.RG.JetKernelTreeOccurrenceReindex
import Mathlib.Tactic

/-! # Cancellation of the retained permutation sign in the bare unary test -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem bareOrderedRetained_reindex {m N : ℕ} (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) {R : ℝ} (φ : JetLowFamily R N)
    (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :
    let σ := jetKernelTreeRetainedPermutation m π
    (if PrintedPreparedBareOrdered (v ∘ σ) then
      printedPreparedBareOrderedRow D a e φ π (v ∘ σ) else 0) =
      (Equiv.Perm.sign π : ℂ) *
        (if PrintedPreparedBareOrdered v then
          printedPreparedBareOrderedRow D a e φ (1 : Equiv.Perm (Fin N)) v else 0) := by
  classical
  intro σ
  let B := printedPreparedBareTerm a e
  have hB := B.antisymmetric (m + m + N) (fun i => (v i).1) (fun i => (v i).2) σ
  change B.value (m + m + N) (fun j => (v (σ j)).1) (fun j => (v (σ j)).2) =
      (Equiv.Perm.sign σ : ℂ) * B.value (m + m + N) (fun j => (v j).1) (fun j => (v j).2) at hB
  have hI (i : Fin (m + m)) : σ (Fin.castAdd N i) = Fin.castAdd N i :=
    jetKernelTreeRetainedPermutation_integrated m π i
  have hE (i : Fin N) : σ (Fin.natAdd (m + m) i) = Fin.natAdd (m + m) (π i) :=
    jetKernelTreeRetainedPermutation_external m π i
  have hSign : Equiv.Perm.sign σ = Equiv.Perm.sign π := jetKernelTreeRetainedPermutation_sign m π
  have hP :
      (∏ j : Fin N, φ.jetValue (π j)
        (v (Fin.natAdd (m + m) (π j))).1 (v (Fin.natAdd (m + m) (π j))).2) =
      ∏ j : Fin N, φ.jetValue j
        (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2 :=
    Equiv.prod_comp π (fun j => φ.jetValue j
      (v (Fin.natAdd (m + m) j)).1 (v (Fin.natAdd (m + m) j)).2)
  unfold PrintedPreparedBareOrdered printedPreparedBareOrderedRow
  simp only [Function.comp_apply, hI, hE, Equiv.Perm.one_apply, hP]
  change (if _ then B.value (m + m + N) _ _ * _ * _ else 0) = _
  rw [hB, hSign]
  split_ifs <;> ring

/-- The packet permutation may be moved through the signed determinant
test while fixing each fast occurrence. Each retained ordering then
contributes the same signed sum. -/
theorem printedPreparedBare_sum_retainedPermutations {m N : ℕ} (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) {R : ℝ} (φ : JetLowFamily R N) :
    let F (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :=
      if PrintedPreparedBareOrdered v then printedPreparedBareOrderedRow D a e φ π v else 0
    (∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, F π v) =
      (N.factorial : ℂ) * ∑' v, F 1 v := by
  classical
  intro F
  have h (π : Equiv.Perm (Fin N)) :
      (Equiv.Perm.sign π : ℂ) * ∑' v, F π v = ∑' v, F 1 v := by
    let σ := jetKernelTreeRetainedPermutation m π
    let E := Equiv.arrowCongr σ.symm (Equiv.refl (JetLeg × Position))
    have hE (v) : E v = v ∘ σ := by
      funext j
      simp [E, Equiv.arrowCongr_apply]
    rw [← E.tsum_eq (F π)]
    simp_rw [hE]
    have hpoint (v : Fin (m + m + N) → JetLeg × Position) :
        F π (v ∘ σ) = (Equiv.Perm.sign π : ℂ) * F 1 v :=
      bareOrderedRetained_reindex D a e φ π v
    simp only [hpoint, tsum_mul_left, ← mul_assoc]
    rcases Int.isUnit_iff.mp (Equiv.Perm.sign π).isUnit with he | he <;> simp [he]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]

/-- For a receiving sector above the local subtractions, the retained
permutations leave one ordered packet and cancel exactly one retained
factorial. The incoming field rescaling acts on the entire row. -/
theorem printedPreparedShellOneBareFibre_hasSum_singlePacketHigh (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a z : ℝ), |a| < r →
      ∀ (e : BareEndpoint) (d : ℕ), d < e.degree → 2 ≤ d → ∀ (q : Probe 1 (2 * (d + 1))),
      let S := printedPreparedShellOneSeed D a z
      let τ : ShellTree 0 := ⟨0, fun _ => e⟩
      let φ := preparedParentCellProbe D q
      let m := e.degree - d
      let N := 2 * d + 2
      let F (v : Fin (m + m + N) → JetLeg × Position) :=
        if PrintedPreparedBareOrdered v then printedPreparedBareOrderedRow D a e φ 1 v else 0
      HasSum (fun i : {i : S.Ix // printedPreparedShellOneTree D a z i = τ} =>
        (S.term i.val).lowForm (2 * d) φ)
        (rescaleEven z d * (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
          ∑' v, F v) := by
  obtain ⟨r, hr, H⟩ := printedPreparedShellOneBareFibre_hasSum_orderedHigh D
  refine ⟨r, hr, ?_⟩
  intro a z ha e d hd hHigh q S τ φ m N F
  let G (π : Equiv.Perm (Fin N)) (v : Fin (m + m + N) → JetLeg × Position) :=
    if PrintedPreparedBareOrdered v then printedPreparedBareOrderedRow D a e φ π v else 0
  have h := H a z ha e d hd hHigh q
  change HasSum _ (rescaleEven z d * (pairNormalization m / ((N.factorial : ℂ)^2 * (m.factorial : ℂ)^2) *
    ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, G π v)) at h
  have hPerm : (∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) * ∑' v, G π v) =
      (N.factorial : ℂ) * ∑' v, F v :=
    printedPreparedBare_sum_retainedPermutations (m := m) D a e φ
  rw [hPerm] at h
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  have hm : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  have he : rescaleEven z d * (pairNormalization m / ((N.factorial : ℂ)^2 * (m.factorial : ℂ)^2) *
      ((N.factorial : ℂ) * ∑' v, F v)) =
        rescaleEven z d * (pairNormalization m / ((N.factorial : ℂ) * (m.factorial : ℂ)^2)) *
          ∑' v, F v := by
    field_simp
  rw [← he]
  exact h

end TiltedIsing.Impl.Reference.GMT17Printed
