-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairSupport
import Mathlib.Tactic

/-! # Pinned support through a raw unary contour contraction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem finite_fixedSlot_of_occurrences {m N c : ℕ}
    (hn : m + m + N = c)
    (B : (Fin c → JetLeg) → (Fin c → Position) → ℂ)
    (V : (Fin N → JetLeg) → (Fin N → Position) → ℂ)
    (hB : ∀ (j : Fin c) (x₀ : Position), {v : Fin c → JetLeg × Position |
      (v j).2 = x₀ ∧ B (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite)
    (hV : ∀ α x, V α x ≠ 0 → ∃ (π : Equiv.Perm (Fin N)) (z : Fin (m + m) → JetLeg × Position),
      let u (j : Fin c) := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π) (Fin.cast hn.symm j)
      B (fun j => (u j).1) (fun j => (u j).2) ≠ 0)
    (j₀ : Fin N) (x₀ : Position) :
    {v : Fin N → JetLeg × Position |
      (v j₀).2 = x₀ ∧ V (fun j => (v j).1) (fun j => (v j).2) ≠ 0}.Finite := by
  classical
  let j (π : Equiv.Perm (Fin N)) := Fin.cast hn (Fin.natAdd (m + m) (π.symm j₀))
  let U (π : Equiv.Perm (Fin N)) :=
    {v : Fin c → JetLeg × Position |
      (v (j π)).2 = x₀ ∧ B (fun l => (v l).1) (fun l => (v l).2) ≠ 0}
  let R (π : Equiv.Perm (Fin N)) (u : Fin c → JetLeg × Position) : Fin N → JetLeg × Position :=
    fun j => u (Fin.cast hn (Fin.natAdd (m + m) (π.symm j)))
  refine ((Set.finite_univ (α := Equiv.Perm (Fin N))).biUnion
    (fun π _ => (hB (j π) x₀).image (R π))).subset ?_
  intro v hv
  let α (j : Fin N) := (v j).1
  let x (j : Fin N) := (v j).2
  obtain ⟨π, z, hz⟩ := hV α x hv.2
  let u (j : Fin c) := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π) (Fin.cast hn.symm j)
  have hu (l : Fin N) : R π u l = v l := by
    simp only [R, u, jetKernelOneStepOccurrences, Fin.cast_cast, Fin.cast_eq_self,
      Fin.append_right, Function.comp_apply, Equiv.apply_symm_apply, α, x]
  exact Set.mem_iUnion₂.mpr ⟨π, Set.mem_univ π, u,
    ⟨(congrArg Prod.snd (hu j₀)).trans hv.1, hz⟩, funext hu⟩

private theorem unary_nonzero_occurrences
    (g : JetKernelOneStepPairingData chartCellFermi) (i : JetKernelOneStepCanonicalSelfIndex)
    (B : JetKernel chartCellFermi) (α : Fin i.datum.external → JetLeg)
    (x : Fin i.datum.external → Position) :
    let m := i.datum.pairs
    let N := i.datum.external
    let f := m + m + N
    (JetKernel.oneStepCanonicalSelf g i B).value N α x ≠ 0 →
      ∃ (π : Equiv.Perm (Fin N)) (z : Fin (m + m) → JetLeg × Position),
        let v := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
        B.value f (fun j => (v j).1) (fun j => (v j).2) ≠ 0 := by
  classical
  intro m N f hne
  by_contra! hzero
  apply hne
  refine (printedPreparedUnary_value_eq_maskedDet g i B α x).trans ?_
  have hz (π : Equiv.Perm (Fin N)) (z : Fin (m + m) → JetLeg × Position) :
      let v := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)
      B.value f (fun j => (v j).1) (fun j => (v j).2) = 0 :=
    not_not.mp (hzero π z)
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro π _
  apply mul_eq_zero_of_right
  refine (tsum_congr fun z => ?_).trans tsum_zero
  have hh := hz π z
  dsimp only at hh ⊢
  split_ifs
  · rw [hh, zero_mul]
  · rfl

/-- Pinning one retained slot leaves finitely many nonzero coefficients
after a raw unary contraction, provided the input has the same property
in its incoming degree. -/
theorem printedPreparedUnary_finite_fixedSlot
    (g : JetKernelOneStepPairingData chartCellFermi) (i : JetKernelOneStepCanonicalSelfIndex)
    (B : JetKernel chartCellFermi)
    (hB : ∀ (j : Fin (i.datum.pairs + i.datum.pairs + i.datum.external)) (x₀ : Position),
      {v : Fin (i.datum.pairs + i.datum.pairs + i.datum.external) → JetLeg × Position |
        (v j).2 = x₀ ∧ B.value _ (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite)
    (j₀ : Fin i.datum.external) (x₀ : Position) :
    {v : Fin i.datum.external → JetLeg × Position |
      (v j₀).2 = x₀ ∧ (JetKernel.oneStepCanonicalSelf g i B).value _
        (fun j => (v j).1) (fun j => (v j).2) ≠ 0}.Finite := by
  let m := i.datum.pairs
  let N := i.datum.external
  let c := m + m + N
  let V := JetKernel.oneStepCanonicalSelf g i B
  have hV (α : Fin N → JetLeg) (x : Fin N → Position) (hne : V.value N α x ≠ 0) :
      ∃ (π : Equiv.Perm (Fin N)) (z : Fin (m + m) → JetLeg × Position),
        let u (j : Fin c) := jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π) (j)
        B.value c (fun j => (u j).1) (fun j => (u j).2) ≠ 0 := by
    obtain ⟨π, z, hz⟩ := unary_nonzero_occurrences g i B α x hne
    exact ⟨π, z, hz⟩
  exact finite_fixedSlot_of_occurrences (m := m) (N := N) (c := c) rfl
    (B.value c) (V.value N) hB hV j₀ x₀

private theorem printedPreparedBareTerm_finite_fixedSlot_at
    (a : ℝ) (e : BareEndpoint) (c : ℕ) (hc : c = 2 * (e.degree + 1)) :
    ∀ (j : Fin c) (x₀ : Position),
      {v : Fin c → JetLeg × Position |
        (v j).2 = x₀ ∧ (printedPreparedBareTerm a e).value c
          (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite := by
  subst c
  exact printedPreparedBareTerm_finite_fixedSlot a e

/-- The raw unary top contour term has finite support with any retained
slot pinned, at its incoming bare valence. -/
theorem printedPreparedBareTopTerm_finite_fixedSlot
    (g : JetKernelOneStepPairingData chartCellFermi) (a : ℝ) (e : BareEndpoint)
    (i : JetKernelOneStepCanonicalSelfIndex)
    (hn : i.datum.pairs + i.datum.pairs + i.datum.external = 2 * (e.degree + 1))
    (j₀ : Fin i.datum.external) (x₀ : Position) :
    {v : Fin i.datum.external → JetLeg × Position |
      (v j₀).2 = x₀ ∧ (JetKernel.oneStepCanonicalSelf g i (printedPreparedBareTerm a e)).value _
        (fun j => (v j).1) (fun j => (v j).2) ≠ 0}.Finite :=
  printedPreparedUnary_finite_fixedSlot g i (printedPreparedBareTerm a e)
    (printedPreparedBareTerm_finite_fixedSlot_at a e _ hn) j₀ x₀

end TiltedIsing.Impl.Reference.GMT17Printed
