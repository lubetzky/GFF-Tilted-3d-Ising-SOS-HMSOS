-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceSigned
public import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceDifferenceBase
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrdinaryDegreeMass
import Mathlib.Tactic

/-! # Signed differences of the actual canonical physical datum -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- The canonical positive Wick row is normally convergent from the
ordinary pinned degree masses and a single marked degree mass.
The color mask is applied before counting, in the original order
of the selected datum (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRescaledColorInternalRow_summable_of_endpointMass
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (A B : SourceRGRawKernel)
    (hB : ∀ n α x t, ‖B n α (fun j => x j + t)‖ = ‖B n α x‖)
    (hMass : ∀ n, Summable (sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 A) ∧
      Summable (sourceRGChildMassTerm False (0 : Fin (n + 2)) κ s 0 B))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    Summable (jetKernelOneStepKernelMajorant (q := d.pairs) (n := d.external) d.family
      (sourceRGRescaledPairing g s).value
      (fun i β y => (s : ℂ) ^ jetWordOrder β * sourceRGRawMaskedInput d.family d.mask
        (Function.update (fun _ => B) root A) i β y)
      (Real.sqrt (cΓ * s)) α x) := by
  let U := Function.update (fun _ : Fin (r + 1) => B) root A
  let f i := sourceRGChildMassTerm (i = root) (0 : Fin (d.degree i + 2)) κ s 0 (U i)
  have hf (i : Fin (r + 1)) : Summable (f i) := by
    by_cases hi : i = root
    · subst i
      simpa only [f, U, Function.update_self, eq_self_iff_true] using (hMass (d.degree root)).1
    · simpa only [f, U, Function.update_of_ne hi, hi] using (hMass (d.degree i)).2
  let c : JetKernelOneStepColorFiber d.degree d.retained d.selection :=
    ⟨d.color, d.balanced, d.nonconstant, d.even⟩
  let N (i : Fin (r + 1)) := ∑' y,
    if jetKernelOneStepWordColorMask (c.val i) (fun t => (y t).1) then f i y else 0
  have hN i : 0 ≤ N i := tsum_nonneg fun y => by
    unfold f
    simp only [N, sourceRGChildMassTerm, jetPositionWeight]
    split_ifs <;> positivity
  have hK (i : Fin (r + 1)) (hi : i ≠ root) (β : Fin (d.degree i + 2) → JetLeg)
      (y : Fin (d.degree i + 2) → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖U i (d.degree i + 2) β (fun l => y l + t)‖ =
        ‖U i (d.degree i + 2) β y‖ := by
    rw [show U i = B from Function.update_of_ne hi ..]
    exact hB _ _ _ _
  have hd : jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d.degree d.retained d.selection c = d := by
    cases d
    rfl
  have h := (sourceRGCenteredColorInputs_of_completeDegreeMass d.degree d.retained d.selection
    root (fun _ => 0) κ s 0 U hK hf).1 c
  let pivot (e : JetKernelOneStepColorDatum (r + 1)) (i : Fin (r + 1)) :
      Fin (e.family.words i).length := Fin.cast (e.length i).symm 0
  let e := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) d.degree d.retained d.selection c
  have h' : CoefficientRgCenteredColorInputs e root (pivot e) κ s 0 U N := by
    change CoefficientRgCenteredColorInputs e root
      (fun i => Fin.cast (e.length i).symm 0) κ s 0 U N
    exact h
  have h'' : CoefficientRgCenteredColorInputs d root (pivot d) κ s 0 U N :=
    (show e = d from hd) ▸ h'
  exact (d.sourceRescaledColorRowMass_of_inputs G root (pivot d) U N hN h'').1 α x

set_option backward.isDefEq.respectTransparency false in
/-- The signed canonical color derivative takes the actual marked slot
on the sampled endpoint. Its internal convergence follows from the
ordinary norm and the marked and ordinary disc budgets. All
derivative signs and occurrence factorials are inherited from the
actual raw contraction (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawColorContraction_atZero_of_endpointBudgets
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s ρ c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hρ : 0 < ρ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
    (F : ℂ → SourceRGRawKernel) (U A B : SourceRGRawKernel)
    {R : ℝ} (hR : 0 < R) (h₀ : F 0 = V.value)
    (hF : ∀ n, 2 ≤ n → ∀ α x t, t ∈ Metric.ball (0 : ℂ) R → ‖F t n α x‖ ≤ ‖B n α x‖)
    (hΔ : ∀ n α x t, t ∈ Metric.ball (0 : ℂ) R →
      ‖F t n α x - F 0 n α x‖ ≤ ‖A n α x‖ * ‖t‖)
    (hU : ∀ n α x, ‖U n α x‖ ≤ ‖A n α x‖)
    (hD : ∀ n α x, HasDerivAt (fun t => F t n α x) (U n α x) 0)
    (hB : ∀ n α x t, ‖B n α (fun j => x j + t)‖ = ‖B n α x‖)
    (hMass : ∀ n, Summable (sourceRGChildMassTerm True (0 : Fin (n + 2)) κ s 0 A) ∧
      Summable (sourceRGChildMassTerm False (0 : Fin (n + 2)) κ s 0 B))
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let P (t : ℂ) := sourceRGRawColorContraction g (r + 1) d (fun _ => F t) d.external α x
    HasDerivAt P (∑ i : Fin (r + 1), sourceRGRawColorContraction g (r + 1) d
      (Function.update (fun _ => V.value) i U) d.external α x) 0 ∧
    ∀ t, t ∈ Metric.ball (0 : ℂ) R →
      s ^ jetWordOrder α * ‖P t - P 0‖ ≤
        (∑ i : Fin (r + 1), sourceRGRescaledColorRowMass g s cΓ d
          (Function.update (fun _ => B) i A) α x) * ‖t‖ := by
  intro P
  have h := sourceRGRawColorContraction_atZero_of_rescaledEndpointRows G d F U A B hR hF hΔ hU hD α x
  let K (i : Fin (r + 1)) (β : Fin (d.family.words i).length → JetLeg)
      (y : Fin (d.family.words i).length → ℤ × ℤ) :=
    (s : ℂ) ^ jetWordOrder β * sourceRGRawMaskedInput d.family d.mask (fun _ => V.value) i β y
  have hK i β y t : ‖K i β (fun j => y j + t)‖ = ‖K i β y‖ := by
    by_cases hm : d.mask i β
    · simp only [K, sourceRGRawMaskedInput, hm, ite_true, norm_mul, V.norm_translate]
    · simp [K, sourceRGRawMaskedInput, hm]
  let pivot (i : Fin (r + 1)) : Fin (d.family.words i).length := Fin.cast (d.length i).symm 0
  have hs (i : Fin (r + 1)) (l : Fin (d.family.words i).length) :
      Summable fun z : {z : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) // (z l).2 = 0} =>
        ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2)) *
          ‖K i (fun j => (z.val j).1) (fun j => (z.val j).2)‖ := by
    let n := (d.family.words i).length
    have hn : n = d.degree i + 2 := d.length i
    have hOrd (m : ℕ) (b : Fin (m + 2)) :
        Summable (fun z : {z : Fin (m + 2) → JetLeg × (ℤ × ℤ) // (z b).2 = 0} =>
          ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2)) *
          ‖(s : ℂ) ^ jetWordOrder (fun j => (z.val j).1) *
            V.value (m + 2) (fun j => (z.val j).1) (fun j => (z.val j).2)‖) := by
      have ht := (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ G.scale_pos 0 m b).1
      refine (ht.comp_injective Subtype.val_injective).congr fun z => ?_
      simp only [Function.comp_apply, sourceRGChildMassTerm, ite_false, z.property, ite_true]
      ring
    have ht (n : ℕ) (b : Fin n) (he : n = d.degree i + 2) :
        Summable (fun z : {z : Fin n → JetLeg × (ℤ × ℤ) // (z b).2 = 0} =>
          ((s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (z.val j).2)) *
          ‖(s : ℂ) ^ jetWordOrder (fun j => (z.val j).1) *
            V.value n (fun j => (z.val j).1) (fun j => (z.val j).2)‖) := by
      subst n
      exact hOrd _ b
    refine (ht n l hn).of_nonneg_of_le (fun z => by unfold jetPositionWeight; positivity) ?_
    intro z
    by_cases hm : d.mask i (fun j => (z.val j).1)
    · simp only [K, sourceRGRawMaskedInput, hm, ite_true]
      exact le_rfl
    · simp only [K, sourceRGRawMaskedInput, hm, ite_false, mul_zero, norm_zero]
      unfold jetPositionWeight
      positivity
  have hbase (π : Equiv.Perm (Fin d.external)) :=
    sourceRGRescaledPairing_baseRow_summable_of_pinnedMass (q := d.pairs) (n := d.external) G
      d.family (fun i => (d.length i).symm ▸ d.even i) K hK
      ⟨0, lt_of_lt_of_le (by decide : 0 < 2) d.nonconstant⟩ pivot hs (α ∘ π) (x ∘ π)
  have hh := h (fun π => by simpa only [h₀] using hbase π) (fun π i =>
    sourceRGRescaledColorInternalRow_summable_of_endpointMass G d i A B hB hMass (α ∘ π) (x ∘ π))
  refine ⟨?_, hh.2⟩
  simpa only [h₀] using hh.1

end TiltedIsing.Impl.RG
