-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartWordReadout
import Mathlib.Tactic

/-! # Signed chart readout at the two allowed flavours in each slot -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sum_extended_word {I J A : Type*} [Fintype I] [Fintype J] [AddCommMonoid A]
    (L : I ↪ J) (f : J → A) (h : ∀ j, (¬ ∃ i, L i = j) → f j = 0) :
    (∑ j, f j) = ∑ i, f (L i) := by
  rw [← Finset.sum_map]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro j _ hj
  apply h
  simpa only [Finset.mem_map, Finset.mem_univ, true_and] using hj

/-- Pack a signed flavour word into the degree chart at zero jets. The
degree price is the full receiving price with its shell area factor. -/
theorem sourcedJetChartOfDegree_slottedWord_readout_and_norm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {m d n cap : ℕ}
    (e : Fin m → Q[Γ]) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (hn : n < cap) (ψ : JetLeg → Q[Γ] → GeneratorSpace d)
    (label : Fin (n+2) → Fin 2 ↪ Fin 4)
    (F : (Fin (n+2) → Fin 2) → (Fin (n+2) → Q[Γ]) → ℂ) :
    let L (w : Fin (n+2) → Fin 2) : Fin (n+2) → JetLeg :=
      fun i => (label i (w i), JetMultiIndex.zero)
    let R a x := ((n+2).factorial : ℂ) * Function.extend L (fun w => F w x) (fun _ => 0) a
    let chart := sourcedJetChartOfDegree Γ e 2 κ ρ s hρ hs n R
    sourcedJetChartPolynomial Γ e κ ρ s cap ψ chart =
      (∑ w, ∑ x, F w x • ExteriorAlgebra.ιMulti ℂ (n+2) (fun i => ψ (L w i) (x i))) ∧
    ‖chart‖ = (∑ w, ∑ x, (ρ * Real.sqrt s)^(n+2) / s^2 *
      (Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ (Sum.elim e x))) * ‖F w x‖)) := by
  intro L R chart
  have hL : Function.Injective L := by
    intro w v h
    funext i
    exact (label i).injective (congrArg Prod.fst (congrFun h i))
  let emb : (Fin (n+2) → Fin 2) ↪ (Fin (n+2) → JetLeg) := ⟨L, hL⟩
  let f a x := Function.extend L (fun w => F w x) (fun _ => 0) a
  have hzero a (ha : ¬ ∃ w, emb w = a) (x : Fin (n+2) → Q[Γ]) : f a x = 0 :=
    Function.extend_apply' _ _ _ ha
  have hvalue (w : Fin (n+2) → Fin 2) (x : Fin (n+2) → Q[Γ]) : f (emb w) x = F w x :=
    hL.extend_apply _ _ _
  obtain ⟨hp, hm⟩ := sourcedJetChartOfDegree_rawWord_readout_and_norm Γ e κ ρ s hρ hs hn ψ f
  constructor
  · refine hp.trans ?_
    rw [sum_extended_word emb _ (fun a ha => by simp [hzero a ha])]
    apply Finset.sum_congr rfl
    intro w _
    simp only [hvalue]
    rfl
  · refine hm.trans ?_
    rw [sum_extended_word emb _ (fun a ha => by simp [hzero a ha])]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    have horder : jetWordOrder (emb w) = 0 := by
      simp [emb, L, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
    have hpow : ρ ^ (n+2) * s ^ ((n+2 : ℝ) / 2 - 2) =
        (ρ * Real.sqrt s)^(n+2) / s^2 := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hs.le,
        Real.rpow_sub hs, Real.rpow_ofNat, mul_div_assoc]
      congr 3
      push_cast
      ring
    rw [hvalue, horder, pow_zero, one_mul, hpow, mul_assoc]

end TiltedIsing.Impl.RG.Packet3
