-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBRecurrenceUnary
public import TiltedIsing.Impl.RG.RouteBRecurrenceSplit
public import TiltedIsing.Impl.RG.RouteBFieldGrouped

/-! # The strictly inherited portion of the marked successor -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

private theorem sum_erase_last_switch (j : ℕ) (f : Option (Fin (j + 2)) → ENNReal) :
    (∑ u ∈ Finset.univ.erase (some (Fin.last (j + 1))), f u) =
      ∑ u : Option (Fin (j + 1)), f (u.map Fin.castSucc) := by
  let e : Option (Fin (j + 1)) ↪ Option (Fin (j + 2)) :=
    ⟨Option.map Fin.castSucc, by
      intro a b h
      cases a <;> cases b
      · rfl
      · cases h
      · cases h
      · exact congrArg some (Fin.castSucc_injective _ (Option.some.inj h))⟩
  have hmem (u : Option (Fin (j + 2))) :
      u ∈ Finset.univ.map e ↔ u ∈ Finset.univ.erase (some (Fin.last (j + 1))) := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    cases u with
    | none => exact iff_of_true ⟨none, rfl⟩ (by simp)
    | some v =>
      refine Fin.lastCases ?_ (fun t => ?_) v
      · constructor
        · rintro ⟨(_ | w), hw⟩
          · cases hw
          · exact (Fin.castSucc_ne_last w (Option.some.inj hw)).elim
        · simp
      · exact iff_of_true ⟨some t, rfl⟩ (by simp)
  rw [← Finset.ext hmem, Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem sum_erase_last_switch_add (j : ℕ) (f : Option (Fin (j + 2)) → ENNReal)
    (g h : Option (Fin (j + 1)) → ENNReal)
    (heq : ∀ u, f (u.map Fin.castSucc) = g u + h u) :
    (∑ u ∈ Finset.univ.erase (some (Fin.last (j + 1))), f u) =
      (∑ u, g u) + ∑ u, h u := by
  calc
    _ = ∑ u : Option (Fin (j + 1)), f (u.map Fin.castSucc) := sum_erase_last_switch j f
    _ = ∑ u, (g u + h u) := Finset.sum_congr rfl fun u _ => heq u
    _ = _ := Finset.sum_add_distrib

/-- The tested arity selection at an inherited chronological switch. -/
@[expose] noncomputable def packet9RouteBInheritedWickMassAt {G : KernelChart} {m : ℕ}
    (Y P : Item5PrescribedExpansion G) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (F : Item5Cutoff) (κ b τ : ℝ) (j : ℕ) (a : Bool) (u : Option (Fin (j + 1))) : ENNReal :=
  let X := P.toPrimitive
  let Z := Y.toPrimitive
  let L := u.elim X (fun t => X.replaceBefore Z t.val)
  let R := X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))
  packet9TestedPositiveCoverMass (packet9RemainderCutoffKernel G F τ (fun _ => True)
    (L.sourceWickAddresses R (j + 1) a)) A κ b (infraredScale G.shell (j + 2))

/-- The tested unary or branching Wick rows before the last switch
of the successor. Both selections keep the same cutoff and ordered tests. -/
@[expose] noncomputable def packet9RouteBInheritedWickMass {G : KernelChart} {m : ℕ}
    (Y P : Item5PrescribedExpansion G) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (F : Item5Cutoff) (κ b τ : ℝ) (j : ℕ) (unary : Bool) : ENNReal :=
  ∑ u, packet9RouteBInheritedWickMassAt Y P A F κ b τ j unary u

private theorem chronologicalWick_eq_inheritedArities {G : KernelChart} {m : ℕ}
    (Y P : Item5PrescribedExpansion G) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (F : Item5Cutoff) (κ b τ : ℝ) (j : ℕ) (u : Option (Fin (j + 1))) :
    packet9RouteBChronologicalWickMass Y P A F κ b τ (j + 1) (u.map Fin.castSucc) =
      packet9RouteBInheritedWickMassAt Y P A F κ b τ j true u +
      packet9RouteBInheritedWickMassAt Y P A F κ b τ j false u := by
  let X := P.toPrimitive
  let Z := Y.toPrimitive
  have h := packet9_testedMarkedWick_eq_unary_add_branch
    (u.elim X (fun t => X.replaceBefore Z t.val))
    (X.replaceBefore Z (u.elim 0 (fun t => t.val + 1))) (j + 1) F A κ b τ
  cases u <;> simpa only [packet9RouteBChronologicalWickMass, packet9RouteBInheritedWickMassAt, X, Z,
    Option.map_none, Option.map_some, Option.elim_none, Option.elim_some, Fin.val_castSucc] using h

/-- The higher-order marked old mass is exactly the two inherited Wick
selections. The last switch contributes to the fresh channel. -/
theorem packet9_markedSuccessorOldMass_eq_inheritedWick {G : KernelChart} {m : ℕ}
    (Y P : Item5PrescribedExpansion G) (hm : m ≠ 0) (A : Fin (m + 1) → CoefficientRgEdge → ℂ)
    (F : Item5Cutoff) (κ b τ : ℝ) (j : ℕ) :
    packet9RouteBSuccessorOldMass Y P A F κ b τ (j + 1) none =
      packet9RouteBInheritedWickMass Y P A F κ b τ j true +
      packet9RouteBInheritedWickMass Y P A F κ b τ j false := by
  let f := packet9RouteBChronologicalWickMass Y P A F κ b τ (j + 1)
  let g := packet9RouteBInheritedWickMassAt Y P A F κ b τ j
  have he := sum_erase_last_switch_add j f (g true) (g false)
    (chronologicalWick_eq_inheritedArities Y P A F κ b τ j)
  unfold packet9RouteBSuccessorOldMass
  rw [ite_eq_right hm]
  exact he

/-- The inherited old mass charges the unary coefficient once against
the chronological incoming mass, leaving the strictly inherited branches. -/
theorem packet9_markedSuccessorOldMass_le_unary_add_branches
    {G : KernelChart} {m : ℕ} (Y P : Item5PrescribedExpansion G) (hm : m ≠ 0)
    (hY : SourceLaw Y.toPrimitive.initial) (hP : SourceLaw P.toPrimitive.initial)
    (A : Fin (m + 1) → CoefficientRgEdge → ℂ) (F : Item5Cutoff) (j : ℕ)
    {κ b τ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hb : 0 < b)
    (S : JetKernelTreeShellControl (P.oldPair (j + 1)) κ (infraredScale G.shell (j + 1)) c₁ cΓ)
    (hζ : 1 + (P.history (j + 1)).2 ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖1 + (P.history (j + 1)).2‖) + Real.sqrt cΓ / b ≤ 4 / 5) :
    packet9RouteBSuccessorOldMass Y P A F κ b τ (j + 1) none ≤
      ENNReal.ofReal (jetKernelOneStepSelfConstant * cΓ / b ^ 2) *
        packet9RouteBTailIncomingMass Y P A F κ b τ (j + 1) none +
      packet9RouteBInheritedWickMass Y P A F κ b τ j false := by
  rw [packet9_markedSuccessorOldMass_eq_inheritedWick Y P hm A F κ b τ j]
  refine add_le_add ?_ le_rfl
  simpa only [packet9RouteBInheritedWickMass, packet9RouteBInheritedWickMassAt] using
    packet9_testedInheritedUnary_sum_le Y P hY hP A F j (τ := τ) hκ hb S hζ hreserve

end TiltedIsing.Impl.RG.Weak51
end
