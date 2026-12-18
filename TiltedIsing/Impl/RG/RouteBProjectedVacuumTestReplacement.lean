-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYVacuumShell
public import TiltedIsing.Impl.RG.RouteBProjectedMixedOccurrenceMass
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOutgoingTests

/-! # Replacing all marked slots of a signed vacuum allocation -/

public section

namespace TiltedIsing.Impl.RG

/-- The connected vacuum contribution is preserved when each marked
child is replaced using the adapted equality at its own allocated degree.
The original masks and the common ordinary children are retained. -/
theorem sourceRGVacuumContraction_eq_of_markedChildren
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {r : ℕ} (d : SourceRGVacuumColorDatum (r + 1))
    (K L : Fin (r + 1) → SourceRGRawKernel) (marked : Finset (Fin (r + 1)))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (hOrd : ∀ i, i ∉ marked → ∃ V : JetKernel D.shell.p,
      V.FiniteAt κ ρ (infraredScale D.shell j) ∧ K i = V.value ∧ L i = K i)
    (hTest : ∀ i, i ∈ marked →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (d.family.words i).length (K i) (L i)) :
    sourceRGVacuumContraction (sourceRGPairing D shells j) (r + 1) d K =
      sourceRGVacuumContraction (sourceRGPairing D shells j) (r + 1) d L := by
  classical
  let g := sourceRGPairing D shells j
  let q := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .fastBlack
  let n := firstTreeRoleCount (jetKernelOneStepInputRole d.selection
    (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external
  let a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n) := d.family
  have hLen (i : Fin (r + 1)) : 2 ≤ (a.words i).length := by
    change 2 ≤ (d.family.words i).length
    rw [d.length]
    omega
  have hEven (i : Fin (r + 1)) : Even (a.words i).length := by
    change Even (d.family.words i).length
    rw [d.length]
    exact d.even i
  let mix (S : Finset (Fin (r + 1))) (i : Fin (r + 1)) := if i ∈ S then L i else K i
  have hStep (S : Finset (Fin (r + 1))) (hS : S ⊆ marked) (i : Fin (r + 1))
      (hi : i ∈ marked) (hiS : i ∉ S) :
      sourceRGVacuumContraction g (r + 1) d (mix S) =
        sourceRGVacuumContraction g (r + 1) d (mix (insert i S)) := by
    have hKeep : Function.update (mix S) i (K i) = mix S := by
      funext l
      by_cases h : l = i
      · subst l
        simp only [Function.update_self, mix, if_neg hiS]
      · exact Function.update_of_ne h _ _
    have hChange : Function.update (mix S) i (L i) = mix (insert i S) := by
      funext l
      by_cases h : l = i
      · subst l
        simp only [Function.update_self, mix, Finset.mem_insert_self, ite_true]
      · simp only [Function.update_of_ne h, mix, Finset.mem_insert, h, false_or]
    have hO (l : Fin (r + 1)) (hl : l ∉ marked) : ∃ V : JetKernel D.shell.p,
        V.FiniteAt κ ρ (infraredScale D.shell j) ∧ mix S l = V.value := by
      obtain ⟨V,hV,hK,_⟩ := hOrd l hl
      exact ⟨V,hV,(if_neg (fun h => hl (hS h))).trans hK⟩
    have hM (l : Fin (r + 1)) (hl : l ∈ marked) (_ : l ≠ i) :
        Summable (fun y : Fin (a.words l).length → JetLeg × (ℤ × ℤ) =>
          ‖mix S l (a.words l).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖) := by
      have h := (hTest l hl).adaptedPositionMass D j (d.family.words l).length
      by_cases hl' : l ∈ S
      · simpa only [mix, if_pos hl'] using h.2
      · simpa only [mix, if_neg hl'] using h.1
    rw [← hKeep, ← hChange]
    unfold sourceRGVacuumContraction
    refine sourceRGRawVacuumOccurrence_eq_of_adapted_tests D shells j H
      (q := q) (n := n) d.vacuum a (Nat.succ_pos r) hEven i i d.mask (mix S) (K i) (L i) ?_ ?_
    · intro φ hφ _
      exact sourceRGRawPairing_colorMask_eq_of_unmasked D j _ _ _
        (fun ψ hψ => (hTest i hi ψ hψ).2.2)
        (fun labels => ∀ l, ((labels l).val % 2 = 0 ↔ d.color i (Fin.cast (d.length i) l) = true))
        φ hφ
    · intro V hV C hC
      obtain ⟨_, ⟨G⟩⟩ := H.1
      apply sourceRGRawCompleteMajorant_of_markedPositionMass G hs hρ a hLen d.mask
        (Function.update (mix S) i V) marked i hi _ _ C hC
      · intro t ht
        have hti : t ≠ i := fun eq => ht (eq.symm ▸ hi)
        simpa only [Function.update_of_ne hti] using hO t ht
      · intro t ht
        by_cases hti : t = i
        · subst t
          have hBoth := (hTest i hi).adaptedPositionMass D j (d.family.words i).length
          rcases Set.mem_insert_iff.mp hV with rfl | h
          · simpa only [Function.update_self] using hBoth.1
          · obtain rfl := Set.mem_singleton_iff.mp h
            simpa only [Function.update_self] using hBoth.2
        · simpa only [Function.update_of_ne hti] using hM t ht hti
  have hAll (S : Finset (Fin (r + 1))) : S ⊆ marked →
      sourceRGVacuumContraction g (r + 1) d K = sourceRGVacuumContraction g (r + 1) d (mix S) := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hEmpty : mix ∅ = K := by funext i; simp [mix]
      rw [hEmpty]
    | insert i S hiS ih =>
      intro hS
      exact (ih ((Finset.subset_insert i S).trans hS)).trans
        (hStep S ((Finset.subset_insert i S).trans hS) i (hS (Finset.mem_insert_self i S)) hiS)
  have hFull : mix marked = L := by
    funext i
    by_cases hi : i ∈ marked
    · exact if_pos hi
    · obtain ⟨_, _, _, h⟩ := hOrd i hi
      exact (if_neg hi).trans h.symm
  exact (hAll marked (Finset.Subset.refl _)).trans
    (congrArg (sourceRGVacuumContraction g (r + 1) d) hFull)

end TiltedIsing.Impl.RG
