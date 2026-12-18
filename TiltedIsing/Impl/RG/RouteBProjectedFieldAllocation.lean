-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBProjectedMarkedFieldReplacement
import TiltedIsing.Impl.RG.MarkedBudgetNativeRunYOutgoingTests

/-! # Replacing the marked children of a complete field allocation -/

public section

namespace TiltedIsing.Impl.RG

/-- Replace every marked child of one signed field allocation at the same
receiving test. The ordinary children agree pointwise. The marked tests
supply position summability for the intermediate mixed allocations. -/
theorem sourceRGRawFieldOccurrence_tested_eq_of_markedChildren
    (D : AdaptedInfraredCutoffData) (shells : SourceRGNormalizedShells) (j : ℕ)
    {κ ρ c₁ cΓ : ℝ} (H : SourceRGShellBounds D j κ c₁ cΓ (shells j))
    {r q n : ℕ} (hn : 2 ≤ n) (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (hlen : ∀ t, 2 ≤ (a.words t).length) (heven : ∀ t, Even (a.words t).length)
    (ok : (t : Fin (r + 1)) → (Fin (a.words t).length → Fin 4) → Prop)
    (K L : Fin (r + 1) → SourceRGRawKernel) (marked : Finset (Fin (r + 1)))
    (hs : infraredScale D.shell j ≤ 1) (hρ : 0 < ρ)
    (hOrd : ∀ t, t ∉ marked → ∃ V : JetKernel D.shell.p,
      V.FiniteAt κ ρ (infraredScale D.shell j) ∧ K t = V.value ∧ L t = K t)
    (hTest : ∀ t, t ∈ marked →
      RouteBTestedEq Real.pi (jetAdaptedLowRegion D j) (a.words t).length (K t) (L t))
    (φ : JetLowFamily Real.pi n)
    (hφ : ∀ t α, ∀ᵐ p ∂(φ t α).spectralMeasure, p ∈ jetAdaptedLowRegion D (j + 1)) :
    let g := sourceRGPairing D shells j
    let mask t (legs : Fin (a.words t).length → JetLeg) := ok t (fun l => (legs l).1)
    let read (U : Fin (r + 1) → SourceRGRawKernel) :=
      ∑ α : Fin n → JetLeg, ∑' x,
        jetKernelOneStepAlternatingContraction a g.value (sourceRGRawMaskedInput a mask U) α x *
          ∏ t, φ.jetValue t (α t) (x t)
    read K = read L := by
  classical
  intro g mask read
  let mix (S : Finset (Fin (r + 1))) (i : Fin (r + 1)) : SourceRGRawKernel :=
    if i ∈ S then L i else K i
  have hStep (S : Finset (Fin (r + 1))) (hS : S ⊆ marked) (i : Fin (r + 1))
      (hi : i ∈ marked) (hiS : i ∉ S) : read (mix S) = read (mix (insert i S)) := by
    have hUnchanged : Function.update (mix S) i (K i) = mix S := by
      funext l
      by_cases h : l = i
      · subst l
        simp only [Function.update_self, mix, if_neg hiS]
      · exact Function.update_of_ne h _ _
    have hChanged : Function.update (mix S) i (L i) = mix (insert i S) := by
      funext l
      by_cases h : l = i
      · subst l
        simp only [Function.update_self, mix, Finset.mem_insert_self, ite_true]
      · simp only [Function.update_of_ne h, mix, Finset.mem_insert, h, false_or]
    have hOrd' (t : Fin (r + 1)) (ht : t ∉ marked) : ∃ V : JetKernel D.shell.p,
        V.FiniteAt κ ρ (infraredScale D.shell j) ∧ mix S t = V.value := by
      obtain ⟨V, hV, hK, _⟩ := hOrd t ht
      exact ⟨V, hV, (if_neg (fun ht' => ht (hS ht'))).trans hK⟩
    have hMarked' (t : Fin (r + 1)) (ht : t ∈ marked) (_ : t ≠ i) :
        Summable (fun y : Fin (a.words t).length → JetLeg × (ℤ × ℤ) =>
          ‖mix S t (a.words t).length (Prod.fst ∘ y) (Prod.snd ∘ y)‖) := by
      have h := (hTest t ht).adaptedPositionMass D j (a.words t).length
      by_cases hts : t ∈ S
      · simpa only [mix, if_pos hts] using h.2
      · simpa only [mix, if_neg hts] using h.1
    rw [← hUnchanged, ← hChanged]
    apply sourceRGRawFieldOccurrence_tested_eq_of_markedPositionMass D shells j H hn a
      hlen heven i i mask (mix S) (K i) (L i) marked hi hi hs hρ hOrd' hMarked' (hTest i hi) φ hφ
    intro ψ hψ _
    exact sourceRGRawPairing_colorMask_eq_of_unmasked D j _ _ _
      (fun ψ hψ => (hTest i hi ψ hψ).2.2) (ok i) ψ hψ
  have hAll (S : Finset (Fin (r + 1))) : S ⊆ marked → read K = read (mix S) := by
    induction S using Finset.induction_on with
    | empty =>
      intro _
      have hEmpty : mix ∅ = K := by funext i; simp [mix]
      rw [hEmpty]
    | insert i S hiS ih =>
      intro hS
      have hs' : S ⊆ marked := (Finset.subset_insert i S).trans hS
      exact (ih hs').trans (hStep S hs' i (hS (Finset.mem_insert_self i S)) hiS)
  have hFull : mix marked = L := by
    funext i
    by_cases hi : i ∈ marked
    · exact if_pos hi
    · obtain ⟨_, _, _, hEq⟩ := hOrd i hi
      exact (if_neg hi).trans hEq.symm
  exact (hAll marked (Finset.Subset.refl _)).trans (congrArg read hFull)

end TiltedIsing.Impl.RG
