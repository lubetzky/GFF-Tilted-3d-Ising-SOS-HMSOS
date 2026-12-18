-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedCarryJets
import all TiltedIsing.Impl.Reference.GMT17PrintedBare
public import TiltedIsing.Impl.Reference.GMT17PrintedTopSplit
import Mathlib.Tactic

/-! # The first shell's complete bare carry on slow fields -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native MeasureTheory
open scoped BigOperators

/-- The additive all-slow part of a tree at the top in (6.52), p. 54.
Only a unary insertion can have a nonzero connected expectation with
no fast occurrence. -/
noncomputable def topCarryValue (a : ℝ) (d : ℕ) (q : Probe 1 (2 * (d + 1)))
    (τ : GN 0 d) : ℂ :=
  if τ.1 = 0 then torusPairing q (((τ.2 0).words a 0).symbol d q.color) else 0

theorem topCarryValue_bareEndpoint (a : ℝ) (d : ℕ) (q : Probe 1 (2 * (d + 1)))
    (e : BareEndpoint) :
    topCarryValue a d q (GN.bareEndpoint d e) = torusPairing q ((e.words a 0).symbol d q.color) := by
  simp [topCarryValue, GN.bareEndpoint]

private theorem topCarryValue_eq_zero_of_not_endpoint {a d q τ}
    (h : ∀ e : BareEndpoint, e.degree = d → τ ≠ GN.bareEndpoint d e) :
    topCarryValue a d q τ = 0 := by
  obtain ⟨k, children⟩ := τ
  cases k with
  | succ k => simp [topCarryValue]
  | zero =>
    have he : (⟨0, children⟩ : GN 0 d) = GN.bareEndpoint d (children 0) := by
      have hc : children = fun _ => children 0 := by
        funext i
        have hi : i = 0 := by
          apply Fin.ext
          have hi' := i.isLt
          omega
        rw [hi]
      exact Sigma.ext rfl (heq_of_eq hc)
    have hne : d ≠ (children 0).degree := fun hd => h (children 0) hd.symm he
    have hf : ((children 0).words a 0).symbol d q.color = fun _ => 0 :=
      funext (fun k => BareEndpoint.words_symbol_other_degree a _ hne _ k)
    rw [he, topCarryValue_bareEndpoint, hf]
    simp [torusPairing]

private theorem bareEndpoint_injective (d : ℕ) : Function.Injective (GN.bareEndpoint d) := by
  intro a b h
  exact congrArg (fun τ : GN 0 d => τ.2 0) h

private theorem torusPairing_add_of_continuous {j n : ℕ} (q : Probe j (n + 1))
    {F G : (Fin (n + 1) → Momentum) → ℂ} (hF : Continuous F) (hG : Continuous G) :
    torusPairing q (fun k => F k + G k) = torusPairing q F + torusPairing q G := by
  simp only [torusPairing, add_mul]
  rw [integral_add (integrable_torusTest_of_continuous q hF) (integrable_torusTest_of_continuous q hG),
    mul_add]

/-- Summing the unary all-slow bare endpoints gives the initialized
bare contour action restricted to the first outgoing slow fields.
This keeps the top carry in (6.52), p. 54, with its physical signed
weights from (2.43)–(2.44), p. 18. -/
theorem topCarryValue_hasSum (a : ℝ) (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    HasSum (topCarryValue a d q) (torusPairing q (bareSymbol a d q.color)) := by
  classical
  match d with
  | 0 =>
    have he : topCarryValue a 0 q = fun _ => 0 := by
      funext τ
      apply topCarryValue_eq_zero_of_not_endpoint
      intro e h
      cases e <;> simp [BareEndpoint.degree] at h
    have hz : torusPairing q (bareSymbol a 0 q.color) = 0 := by
      simp [torusPairing, bareSymbol]
    rw [he, hz]
    exact hasSum_zero
  | 1 =>
    let τ₀ := GN.bareEndpoint 1 .plaquette
    have hf : topCarryValue a 1 q τ₀ = torusPairing q (bareSymbol a 1 q.color) := by
      rw [topCarryValue_bareEndpoint]
      congr 1
      funext k
      exact BareEndpoint.words_symbol a .plaquette _ _
    rw [← hf]
    apply hasSum_single τ₀
    intro τ h
    apply topCarryValue_eq_zero_of_not_endpoint
    intro e he
    cases e with
    | plaquette => exact h
    | contour b k => simp [BareEndpoint.degree] at he
  | d + 2 =>
    let τ (b : Bool) := GN.bareEndpoint (d + 2) (.contour b d)
    have hne : τ false ≠ τ true := by
      intro he
      cases (bareEndpoint_injective _ he)
    have hs : HasSum (topCarryValue a (d + 2) q)
        (∑ v ∈ ({τ false, τ true} : Finset (GN 0 (d + 2))), topCarryValue a (d + 2) q v) := by
      apply hasSum_sum_of_ne_finset_zero
      intro v hv
      apply topCarryValue_eq_zero_of_not_endpoint
      intro e he h
      apply hv
      cases e with
      | plaquette => simp [BareEndpoint.degree] at he
      | contour b k =>
        have hk : k = d := by simpa [BareEndpoint.degree] using he
        subst k
        cases b <;> simp [τ, h]
    have hc (b : Bool) : topCarryValue a (d + 2) q (τ b) =
        torusPairing q ((BareEndpoint.contour b d).activity a •
          contourSymbol (contourOffset b (d + 3)) q.color) := by
      rw [topCarryValue_bareEndpoint]
      congr 1
      funext k
      exact BareEndpoint.words_symbol a (.contour b d) _ _
    rw [Finset.sum_pair hne, hc false, hc true] at hs
    have hcont (b : Bool) : Continuous ((BareEndpoint.contour b d).activity a •
        contourSymbol (contourOffset b (d + 3)) q.color) :=
      continuous_const.smul (continuous_contourSymbol _ _)
    rw [← torusPairing_add_of_continuous q (hcont false) (hcont true)] at hs
    convert hs using 2
    funext k
    simp [bareSymbol, BareEndpoint.activity, BareEndpoint.sites, add_comm] <;> rfl

/-- The first successor with its all-slow bare carry subtracted is
the signed whole-tree sum with the carry of each tree removed. -/
theorem Step.top_fast_hasSum {a s U} (h : Step a 0 s U)
    (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    ∃ t : GN 0 d → ℂ, (∀ τ, TreeValue a 0 s d τ q (t τ)) ∧
      HasSum (fun τ => t τ - topCarryValue a d q τ)
        (U d q - torusPairing q (bareSymbol a d q.color)) := by
  obtain ⟨t, hT, ht⟩ := h d q
  exact ⟨t, hT, ht.sub (topCarryValue_hasSum a d q)⟩

/-- The bare carry in (6.50) and (6.52), p. 54, has the same jets
when evaluated on any of the outgoing slow spaces. -/
theorem bareCarry_jets (a : ℝ) (j : ℕ) :
    Jets j (fun d q => torusPairing q (bareSymbol a d q.color)) (bareCoordinate a) 0 := by
  let F := bareSymbol a 1 id
  have hF : Continuous F := continuous_const.mul (continuous_contourSymbol _ _)
  have hq : HasConservingGerm (fun (q : Probe j 4) => torusPairing q (bareSymbol a 1 q.color))
      id (F ∘ conservingMomenta) :=
    hasConservingGerm_torusPairing_of_color (m := (1, 1)) sum_fermiPoint_quartic hF
      (fun q hc => by unfold F; rw [hc]; rfl)
  have h0 : HasConservingGerm
      (fun (q : Probe j 2) => torusPairing q (bareSymbol a 0 q.color)) (fun _ => 0) (fun _ => 0) := by
    refine ⟨1, one_pos, continuousOn_const, fun q _ _ => ?_⟩
    simp [bareSymbol, torusPairing, conservingPairing]
  refine ⟨F ∘ conservingMomenta, fun _ => 0, hq, h0, ?_, ?_⟩
  · simpa only [Function.comp_apply, conservingMomenta_zero] using bare_quartic_value a
  · simpa using (hasDerivAt_const (0 : ℝ) (0 : ℂ))

/-- The first-shell fast sum has the full kinetic jet and the outgoing
quartic with the bare carry subtracted. It has the same whole-tree
summands as (6.57), p. 58, with the per-tree all-slow pieces removed. -/
theorem Step.top_fast_jets {a s U ell z} (h : Step a 0 s U) (hj : Jets 1 U ell z) :
    Jets 1 (fun d q => U d q - torusPairing q (bareSymbol a d q.color))
      (ell - bareCoordinate a) z ∧
    ∀ d q, ∃ t : GN 0 d → ℂ, (∀ τ, TreeValue a 0 s d τ q (t τ)) ∧
      HasSum (fun τ => t τ - topCarryValue a d q τ)
        (U d q - torusPairing q (bareSymbol a d q.color)) := by
  refine ⟨?_, h.top_fast_hasSum⟩
  simpa only [sub_zero] using hj.sub (bareCarry_jets a 1)

end TiltedIsing.Impl.Reference.GMT17Printed
