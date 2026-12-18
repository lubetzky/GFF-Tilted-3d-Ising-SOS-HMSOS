-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5ExhaustionEnvelope

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Absolute summability for one fixed source word in the production input -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- A finite positive envelope gives absolute spatial summability for
each fixed ordered source word and field degree. The fixed-degree
prefactor need only be positive for this production convergence step. -/
theorem item5_fixedSource_summable_of_envelope {m n : ℕ}
    (K : SourceWord → Raw) (e : Fin (m + 1) → CoefficientRgEdge)
    (κ b s t : ℝ) (hκ : 0 ≤ κ) (hb : 0 < b) (ht : 0 < t)
    {cap : ENNReal} (hcap : cap < ⊤)
    (hEnv : Env (fun u (r : Item5RelativeSourceSlot m) =>
      let p := r.atAnchor u
      r.weight κ b s t u * ‖K p.word p.degree p.legs p.positions‖ₑ) cap) :
    Summable (fun z : Fin (n + 2) → JetLeg × Pt =>
      ‖K (List.ofFn e) (n + 2) (Prod.fst ∘ z) (Prod.snd ∘ z)‖) := by
  obtain ⟨B, hB, hsum⟩ := hEnv
  let u := anchor (e 0)
  let pin : Item5PinnedSources m u := ⟨e, rfl⟩
  let E := item5TranslateSourcePlacement (n + 2) m 0 u
  let L := Fin (n + 2) → JetLeg
  let X := Fin (n + 2) → Pt
  let R (l : L) (x : X) : Item5RelativeSourceSlot m := ⟨n, E.symm (x, pin), l⟩
  have hR (l : L) : Function.Injective (R l) := by
    intro x y h
    have hdata : (E.symm (x, pin), l) = (E.symm (y, pin), l) :=
      eq_of_heq (Sigma.mk.inj h).2
    exact congrArg Prod.fst (E.symm.injective (congrArg Prod.fst hdata))
  have hslot (l : L) (x : X) : (R l x).atAnchor u = ⟨List.ofFn e, n + 2, l, x⟩ := by
    have hp : E (E.symm (x, pin)) = (x, pin) := E.apply_symm_apply _
    exact congrArg (fun p : Item5SourcePlacement (n + 2) m u =>
      (⟨List.ofFn p.2.val, n + 2, l, p.1⟩ : Item5RemainderSlot)) hp
  have hfin (i : Item5RelativeSourceSlot m) : B i ≠ ⊤ :=
    ((ENNReal.le_tsum i).trans_lt (hsum.trans_lt hcap)).ne
  let V (l : L) (x : X) := ‖K (List.ofFn e) (n + 2) l x‖
  have hV (l : L) : Summable (V l) := by
    let C : ℝ := b ^ (n + 2) / (n + 2).factorial *
      t ^ (-engineeringDimension (n + 2) (m + 1)) * t ^ jetWordOrder l
    have hC : 0 < C := by
      have hn : (0 : ℝ) < (n + 2).factorial := by exact_mod_cast Nat.factorial_pos (n + 2)
      exact mul_pos (mul_pos (div_pos (pow_pos hb _) hn) (Real.rpow_pos_of_pos ht _)) (pow_pos ht _)
    let A (x : X) := (B (R l x)).toReal / C
    have ha : Summable A :=
      ((ENNReal.summable_toReal (hsum.trans_lt hcap).ne).comp_injective (hR l)).div_const C
    refine ha.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro x
    let p := E (E.symm (x, pin))
    let Z := wickSpatialSites s (Fin.append p.1 (anchor ∘ p.2.val))
    have hZ : 0 ≤ wickSpatialLength Z :=
      (Real.sqrt_nonneg _).trans (sqrt_diam_le_wickSpatialLength _)
    have hw : ENNReal.ofReal C ≤ (R l x).weight κ b s t u :=
      ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right hC.le (Real.one_le_exp (mul_nonneg hκ hZ)))
    let slot := (R l x).atAnchor u
    have hm : (R l x).weight κ b s t u * ‖K slot.word slot.degree slot.legs slot.positions‖ₑ ≤
        B (R l x) := hB u (R l x)
    have hs : slot = ⟨List.ofFn e, n + 2, l, x⟩ := hslot l x
    rw [hs] at hm
    have h : ENNReal.ofReal C * ‖K (List.ofFn e) (n + 2) l x‖ₑ ≤ B (R l x) :=
      (mul_le_mul' hw le_rfl).trans hm
    have hn := ENNReal.toReal_mono (hfin (R l x)) h
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le, toReal_enorm] at hn
    exact (le_div_iff₀ hC).mpr (by simpa only [mul_comm] using hn)
  let T := Equiv.arrowProdEquivProdArrow (Fin (n + 2)) (fun _ => JetLeg) (fun _ => Pt)
  apply T.symm.summable_iff.mp
  exact (summable_prod_of_nonneg (f := fun p : L × X => V p.1 p.2) (fun _ => norm_nonneg _)).mpr
    ⟨hV, Summable.of_finite⟩

end TiltedIsing.Impl.RG.Packet3
