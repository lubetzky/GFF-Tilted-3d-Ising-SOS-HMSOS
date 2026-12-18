-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceOrderedTest
import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRetainedTestReindex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Physical ordered cumulant identity on a retained-word fiber -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators

set_option backward.isDefEq.respectTransparency false in
/-- For each retained label word, the exact localized contraction tests
as the difference of the complete uncentered and centered cumulants
with the original ordered kernel. The center moves the retained sites
as well as the contracted ones when required (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). Both sides use the actual Gaussian datum. -/
theorem JetKernelOneStepColorDatum.localizedBilinear_retainedTest_of_shellControl
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {κ s c₁ cΓ b : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hs₁ : s ≤ 1) (hb : 0 ≤ b) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (order : Fin 2 ≃ Fin (d.family.words root).length)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    (U : Fin (r + 1) → SourceRGRawKernel) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b U N)
    (α : Fin d.external → JetLeg)
    (test : (Fin d.external → ℤ × ℤ) → ℂ) {B : ℝ}
    (htest : ∀ x, ‖test x‖ ≤ B) :
    let a := d.family
    let V := Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ)
    let i := (a.words root).get (order 0)
    let l := (a.words root).get (order 1)
    let center (v : V) := sourceRGMarkedOccurrenceAssignment v i l 0
    let jet (v : V) (j : Fin d.external) := (v (sourceRetainedBlock d.pairs d.external j)).1
    let sites (v : V) (j : Fin d.external) := (v (sourceRetainedBlock d.pairs d.external j)).2
    let K := sourceRGRawMaskedInput a d.mask (sourceRGOrderedMarkedChildren d root order U)
    let L := sourceRGRawLocalizedBilinearInput d root order U
    let T (v : V) :=
      renormalizedVertexCumulant (q := d.pairs) (n := d.external) a (fun i j =>
        g.value (v (sourceBlackBlock d.pairs d.external i))
          (v (sourceWhiteBlock d.pairs d.external j))) * test (sites v)
    let H (v : V) := jetKernelOneStepInputProduct a K v * (T v - T (center v))
    Summable (fun v : {v : V // jet v = α} => H v.val) ∧
      HasSum (fun x => jetKernelOneStepNormalizedContraction a g.value L α x * test x)
        (jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a * ∑' v : {v : V // jet v = α}, H v.val) := by
  classical
  intro a V i l center jet sites K L T H
  let A := Fin (d.pairs + d.pairs + d.external) → JetLeg
  let X := Fin (d.pairs + d.pairs + d.external) → ℤ × ℤ
  let I := {η : A // η ∘ sourceRetainedBlock d.pairs d.external = α}
  let J := {v : V // jet v = α}
  let e : I × X ≃ J :=
    { toFun := fun u => ⟨fun t => (u.1.val t, u.2 t), u.1.property⟩
      invFun := fun v => (⟨fun t => (v.val t).1, v.property⟩, fun t => (v.val t).2)
      left_inv := fun _ => rfl
      right_inv := fun v => Subtype.ext (funext fun _ => Prod.eta _) }
  let F (v : V) := jetKernelOneStepInputProduct a L v * T v
  have h (η : I) :=
    d.localizedBilinear_test_eq_centered_of_shellControl g G hs₁ hb root order pivot U hU
      η.val test htest
  have hprod (P : V → ℂ) (hs : ∀ η : I, Summable (fun x : X => P (e (η, x)).val)) :
      Summable (fun u : I × X => P (e u).val) := by
    let f (u : I × X) : ℝ := ‖P (e u).val‖
    have hf₀ (u : I × X) : 0 ≤ f u := norm_nonneg _
    have hs' (η : I) : Summable (fun x : X => f (η, x)) := (hs η).norm
    have hsI : Summable (fun η : I => ∑' x : X, f (η, x)) := Summable.of_finite
    have hf : Summable f := (summable_prod_of_nonneg hf₀).2 ⟨hs', hsI⟩
    exact hf.of_norm
  have hF := hprod F (fun η => (h η).1)
  have hH := hprod H (fun η => (h η).2.1)
  refine ⟨e.summable_iff.mp hH, ?_⟩
  have heq : (∑' v : J, F v.val) = ∑' v : J, H v.val := by
    rw [← e.tsum_eq (fun v => F v.val), ← e.tsum_eq (fun v => H v.val)]
    change (∑' u : I × X, F (e u).val) = ∑' u : I × X, H (e u).val
    rw [hF.tsum_prod, hH.tsum_prod]
    exact tsum_congr fun η => (h η).2.2
  have hp := sourceRGOrderedContraction_retainedTest_of_summable (q := d.pairs) (n := d.external) a g.value L α test
    (e.summable_iff.mp hF)
  change HasSum _ (jetKernelOneStepDatumNormalization (q := d.pairs) (n := d.external) a * ∑' v : J, F v.val) at hp
  rwa [heq] at hp

end TiltedIsing.Impl.RG
