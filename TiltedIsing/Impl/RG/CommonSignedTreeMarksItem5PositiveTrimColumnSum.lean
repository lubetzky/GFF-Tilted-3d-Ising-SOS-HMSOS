-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveTrimBilinearIndex
import Mathlib.Tactic

/-! # Absolute mass of the actual positive trim columns -/

public section

open Classical
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5PositiveTrimColumn

private theorem forward_accepts_of_nonzero {Z : Item5SamplingWindow} (D : KernelChart) (j : ℕ)
    (c : Item5PositiveTrimColumn 0 Z) (e : Item5PinnedSources 0 0)
    (l : Fin 2 → JetLeg) (x : Fin 2 → Pt)
    (hi : c.input D j = .bilinear e l x)
    (hw : (c.1.relativeTrimProbe D j c.2.val).weight ≠ 0) :
    c.toBilinearForward.accepts l := by
  have he := c.recover_bilinear_of_ne_zero D j e l x hi hw
  have hi' : (c.toBilinearForward.output e l x).trimInput D j (c.toBilinearForward.probe x) =
      .bilinear e l x :=
    (congrArg (fun p : Item5RelativeSourceSlot 0 × Item5SourceTrimAddress =>
      p.1.trimInput D j p.2) he).symm.trans hi
  generalize c.toBilinearForward = f at hi' ⊢
  rcases f with ⟨π, u | ⟨i, a, y⟩⟩
  · trivial
  · let o := Item5SourceTrimAddress.bilinearSampleOutput 0 (Prod.fst ∘ l) x i a y
    have he := Item5RelativeSourceSlot.trimInput_bilinear_sample D j e (o.1 ∘ π.symm)
      (o.2 ∘ π.symm) x π i a y
    have h : Item5RelativeSourceSlot.bilinear e (fun k =>
        (((o.1 ∘ π.symm) (π k)).1, JetMultiIndex.zero)) x =
        Item5RelativeSourceSlot.bilinear e l x :=
      he.symm.trans hi'
    intro k
    have hl := congrArg Prod.snd (congrFun (bilinear_ext_fields h).2.1 k)
    exact hl.symm

/-- The full trim at every positive order has an anchor- and
cutoff-uniform column mass bound. The only nonidentity fibre is the
singleton bilinear, for which the half-scale gap pays the Taylor
moment before the positive sum. -/
theorem tsum_weight_le_of_valid (D : KernelChart) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ κ₀ →
    ∃ K : ENNReal, K ≠ ⊤ ∧ 1 ≤ K ∧
      ∀ j, D.sampler.Valid D.shell (j + 1) →
      ∀ (b s : ℝ), 0 < b → 0 < s → infraredScale D.shell (j + 1) ≤ s / 2 →
      ∀ (m : ℕ) (Z : Item5SamplingWindow) (r : Item5RelativeSourceSlot m),
        (∑' c : {c : Item5PositiveTrimColumn m Z // c.input D j = r},
          c.val.weight D j κ b s (infraredScale D.shell (j + 1))) ≤ K := by
  obtain ⟨κ₀, hκ₀, hmass⟩ := Item5BilinearForwardIx.tsum_mass_le D
  refine ⟨κ₀, hκ₀, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, hmass⟩ := hmass κ hκ hk
  let K := ENNReal.ofReal (1 + 2 * C)
  have hK : 1 ≤ K := by
    simpa only [ENNReal.ofReal_one, K] using
      (ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ 1 + 2 * C by linarith))
  refine ⟨K, ENNReal.ofReal_ne_top, hK, ?_⟩
  intro j hv b s hb hs hgap m Z r
  let t := infraredScale D.shell (j + 1)
  have ht : 0 < t := div_pos D.shell.dStar.property (by positivity)
  have hts : t ≤ s := hgap.trans (by linarith)
  by_cases hsector : m ≠ 0 ∨ r.1 ≠ 0
  · exact (tsum_weight_le_of_identitySector D j r hsector hκ.le hb ht hts).trans hK
  · push_neg at hsector
    obtain ⟨rfl, hn⟩ := hsector
    rcases r with ⟨n, ⟨x, e⟩, l⟩
    change n = 0 at hn
    subst n
    let r := Item5RelativeSourceSlot.bilinear e l x
    let I := {c : Item5PositiveTrimColumn 0 Z // c.input D j = r}
    let W (c : I) := c.val.weight D j κ b s t
    let U : Set I := {c | (c.val.1.relativeTrimProbe D j c.val.2.val).weight ≠ 0}
    let V := r.weight κ b s t 0
    have hU : Function.support W ⊆ U := by
      intro c hc
      change (c.val.1.relativeTrimProbe D j c.val.2.val).weight ≠ 0
      intro he
      exact hc (by simp only [W, weight, he, enorm_zero, mul_zero, ENNReal.zero_div])
    let forward (c : U) :=
      c.val.val.toBilinearForward
    have hInject : Function.Injective forward := by
      intro c d he
      let lift (a : U) : {a : Item5PositiveTrimColumn 0 Z //
          a.input D j = r ∧ (a.1.relativeTrimProbe D j a.2.val).weight ≠ 0} :=
        ⟨a.val.val, a.val.property, a.property⟩
      have hf := toBilinearForward_injective_of_input (Z := Z) D j e l x
        (a₁ := lift c) (a₂ := lift d) he
      have he : c.val.val = d.val.val := congrArg (fun a => a.val) hf
      exact Subtype.ext (Subtype.ext he)
    have hforward (c : U) :
        W c.val = Item5BilinearForwardIx.mass (forward c) D j e l x κ b t / V := by
      let d := c.val.val
      have hinput : d.input D j = r := c.val.property
      have hnonzero : (d.1.relativeTrimProbe D j d.2.val).weight ≠ 0 := c.property
      have ha := d.forward_accepts_of_nonzero D j e l x hinput hnonzero
      have he := d.recover_bilinear_of_ne_zero D j e l x hinput hnonzero
      have hout := congrArg (fun p : Item5RelativeSourceSlot 0 × Item5SourceTrimAddress =>
        p.1.weight κ b t t 0 * ‖(p.1.relativeTrimProbe D j p.2).weight‖ₑ) he
      change d.1.weight κ b t t 0 * ‖(d.1.relativeTrimProbe D j d.2.val).weight‖ₑ /
        (d.input D j).weight κ b s t 0 = _
      rw [hinput, hout, Item5BilinearForwardIx.mass, ite_eq_left ha]
    change (∑' i : I, W i) ≤ K
    rw [← tsum_subtype_eq_of_support_subset hU]
    simp_rw [hforward]
    refine (ENNReal.tsum_comp_le_tsum_of_injective hInject (fun u =>
      Item5BilinearForwardIx.mass u D j e l x κ b t / V)).trans ?_
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [← div_eq_mul_inv]
    apply (ENNReal.div_le_iff_le_mul (.inl (r.weight_ne_zero κ b s t hb ht 0))
      (.inl (r.weight_ne_top κ b s t 0))).mpr
    refine (hmass j hv b s hb hs hgap e l x).trans (mul_le_mul' ?_ le_rfl)
    apply ENNReal.ofReal_le_ofReal
    have hhalf : t / s ≤ 1 / 2 := (div_le_iff₀ hs).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hhalf hC.le]

end Item5PositiveTrimColumn

end TiltedIsing.Impl.RG.Packet3
