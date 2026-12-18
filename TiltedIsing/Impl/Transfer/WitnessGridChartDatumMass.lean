-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepWickPhysicalMass
import Mathlib.Tactic

/-! # Absolute convergence of the ordered planar coefficients -/

public section
open scoped InnerProductSpace
namespace TiltedIsing.Impl.Transfer
open RG

/-- The pinned majorant provides absolute convergence before
alternation, with the entire retained label word fixed. -/
theorem witnessGridDatum_orderedPinned_summable
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (V : Fin (r + 1) → JetKernel p) (hV : ∀ i, (V i).FiniteAt κ ρ s)
    (a : Fin d.external → JetLeg) :
    let pin : Fin d.external := ⟨0, Nat.zero_lt_of_lt (Nat.lt_of_succ_le d.nonconstant)⟩
    Summable (fun x : {x : Fin d.external → ℤ × ℤ // x pin = 0} =>
      ‖jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask V) a x.val‖) := by
  classical
  intro pin
  let R := ∑ l : JetLeg, Real.sqrt (cΓ * s) * s ^ l.2.order
  have hr : 0 ≤ R := Finset.sum_nonneg (fun _ _ => by positivity)
  have hb (l : JetLeg) : Real.sqrt (cΓ * s) * s ^ l.2.order ≤ R :=
    Finset.single_le_sum (f := fun l : JetLeg => Real.sqrt (cΓ * s) * s ^ l.2.order)
      (fun _ _ => by positivity) (Finset.mem_univ l)
  let K := jetKernelOneStepMaskedInput d.family d.mask V
  let X := {x : Fin d.external → ℤ × ℤ // x pin = 0}
  let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  let Y := {y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
    (y (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0}
  let M := jetKernelOneStepKernelMajorant d.family g.value K R a
  have hM : Summable (fun v : Y => jetKernelOneStepCompleteMajorant
      d.family g.value K R (fun _ _ => 1) v.val) :=
    jetWickPhysical_pinned_majorant_summable d g A B κ ρ s c₁ cΓ R hρ
      hκ hs hc₁ hcΓ hr hg hA hB hgs hgl V hV
  let E : (Fin d.external → JetLeg) × X × Z ≃ Y :=
    jetKernelOneStepExternalEquiv pin
  have hsplit : Summable (fun v : (Fin d.external → JetLeg) × X × Z =>
      jetKernelOneStepKernelMajorant d.family g.value K R v.1 v.2.1.val v.2.2) := by
    have h := E.summable_iff.mpr hM
    refine h.congr (fun v => ?_)
    change jetKernelOneStepCompleteMajorant d.family g.value K R (fun _ _ => 1)
      (jetKernelOneStepOccurrences v.2.2 v.1 v.2.1.val) = _
    exact (jetKernelOneStepCompleteMajorant_occurrences (q := d.pairs) (n := d.external)
      d.family g.value K R (fun _ _ => 1) v.1 v.2.1.val v.2.2).trans (one_mul _)
  have hx : Summable (fun v : X × Z => M v.1.val v.2) := hsplit.prod_factor a
  have hsum : Summable (fun x : X => ∑' z, M x.val z) := hx.prod
  apply (hsum.mul_left ‖jetKernelOneStepDatumNormalization d.family‖).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro x
  unfold jetKernelOneStepNormalizedContraction
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact (jetKernelOneStepContraction_le_majorant_of_summable d.family
    (fun i => (d.length i).symm ▸ d.even i) g.value A B R hr hg
    (fun l => (hA l).trans (hb l.1)) (fun l => (hB l).trans (hb l.1))
    K a x.val (hx.prod_factor x)).2

end TiltedIsing.Impl.Transfer
