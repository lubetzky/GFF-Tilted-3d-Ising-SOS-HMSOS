-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopChargedSelection
public import TiltedIsing.Impl.RG.CorrectGramNode
import TiltedIsing.Impl.Reference.GMT17NativeChargedGram
import all TiltedIsing.Impl.Reference.GMT17NativeFixedWordLimit
import Mathlib.Tactic

/-! # Uniform Gram control through fixed lifted top-shell selections

The finite charged line has a period-independent Gram bound. Pulling
it back to a fixed occurrence family preserves that bound, including
the antiperiodic seam factors. The signed selected Pfaffian is a
finite polynomial and passes to the plane at each such family.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Filter TiltedIsing.Impl.RG
open scoped Topology InnerProductSpace ComplexConjugate

/-- Gram control for half the lifted top-shell line, uniform in the
period and in every choice of physical labels. -/
theorem finiteTopCovariance_lifted_gram :
    ∃ γ : ℝ, 0 ≤ γ ∧ ∀ n : ℕ, ∃ u v : Leg → CorrectGramSpace,
      (∀ a b, finiteCovariance n 0 0 a b / 2 = ⟪u a, v b⟫_ℂ) ∧
      (∀ a, ‖u a‖ ≤ γ) ∧ (∀ b, ‖v b‖ ≤ γ) := by
  obtain ⟨γ, hγ, hgram⟩ := nativeChargedCovariance_gram 0 (ρ := 0) zero_lt_one
  refine ⟨γ, hγ, fun n => ?_⟩
  obtain ⟨u, v, hg, hu, hv⟩ := hgram n 0 (by simp)
  let f (a : Leg) := nativeFastSiteEquiv n (reduceSite n a.1, a.2)
  have hn (x : Position) : ‖seamSign n x‖ = 1 := by unfold seamSign; split <;> simp
  have hc (x : Position) : conj (seamSign n x) = seamSign n x := by
    unfold seamSign
    split <;> simp
  refine ⟨fun a => seamSign n a.1 • u (f a), fun b => seamSign n b.1 • v (f b),
    ?_, fun a => ?_, fun b => ?_⟩
  · intro a b
    rw [inner_smul_left, inner_smul_right, hc, ← hg, show f a =
      nativeFastSiteEquiv n (reduceSite n a.1, a.2) from rfl,
      show f b = nativeFastSiteEquiv n (reduceSite n b.1, b.2) from rfl,
      nativeChargedCovariance_site]
    rw [← finiteCovariance_restore_lifts n 0 0 a b]
    ring
  · rw [norm_smul, hn, one_mul]
    exact hu (f a)
  · rw [norm_smul, hn, one_mul]
    exact hv (f b)

/-- Pointwise convergence of the entries on a fixed list implies
convergence of its Pfaffian, with the entries kept inside the signed sum. -/
theorem planePfaffian_tendsto {F : Type*} {α : Type*} {f : Filter F}
    {C : F → α → α → ℂ} {D : α → α → ℂ} (fuel : ℕ) (l : List α)
    (h : ∀ a ∈ l, ∀ b ∈ l, Tendsto (fun t => C t a b) f (𝓝 (D a b))) :
    Tendsto (fun t => planePfaffian (C t) fuel l) f (𝓝 (planePfaffian D fuel l)) := by
  induction fuel generalizing l with
  | zero =>
    cases l <;> simp only [planePfaffian] <;> exact tendsto_const_nhds
  | succ fuel ih =>
    cases l with
    | nil => exact tendsto_const_nhds
    | cons a l =>
      simp only [planePfaffian]
      apply tendsto_finset_sum
      intro i _
      refine ((h a (List.mem_cons_self ..) (l.get i)
        (List.mem_cons_of_mem _ (List.get_mem _ _))).const_mul _).mul (ih _ ?_)
      intro b hb c hc
      exact h b (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hb))
        c (List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hc))

/-- The whole connected Pfaffian at a fixed top datum is the period
limit of its regulated counterpart, with identical slots and signs. -/
theorem planeConnectedPfaffian_top_tendsto {s m : ℕ}
    (D : PlaneWickDatum s m) (w : Fin (2 * (m + 1)) → Leg) :
    Tendsto (fun n : ℕ => planeConnectedPfaffian (finiteCovariance n 0 0) D w) atTop
      (𝓝 (planeConnectedPfaffian (planeCovariance 0 0) D w)) := by
  classical
  simp only [planeConnectedPfaffian]
  apply tendsto_finset_sum
  intro P _
  apply Tendsto.const_mul
  apply planePfaffian_tendsto
  intro b _ c _
  by_cases h : P.part b.1 = P.part c.1
  · simp only [ite_eq_left h]
    exact finiteCovariance_tendsto_plane 0 (by simp) _ _
  · simp only [ite_eq_right h]
    exact tendsto_const_nhds

end TiltedIsing.Impl.Reference.GMT17Native
