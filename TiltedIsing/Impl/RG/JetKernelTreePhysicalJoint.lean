-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeDatumMassSeries
public import TiltedIsing.Impl.RG.JetKernelTreeJointMajorant
import Mathlib.Tactic

/-!
# Joint BBF convergence for the actual physical child families
 The normalized covariance and rescaled
kernel rows are the same ones used in the concrete one-step proof.
All child masses and all primitive spatial records are constructed
here from the shell and Gram bounds and the summed original norms.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Complete positive spatial summability jointly in actual child
choices and all labelled positions, with the original occurrence pin.
The only analytic inputs are differentiated Gram/G1 estimates and
finite total original child norms. -/
theorem jetKernelTreePhysical_joint_complete_summable
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → E) (κ ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) ≤
      c₁ * s ^ (l.2.order + m.2.order) / s)
    (I : Fin (r + 1) → Type*) (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤) :
    let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
    Summable (fun ty : ((i : Fin (r + 1)) → I i) ×
        {y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
          (y (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant d.family (jetKernelOneStepUnitPairing s cΓ g.value)
        (jetKernelOneStepMaskedInput d.family d.mask
          (fun i => ((K i (ty.1 i)).rescaleJets s).smul 1)) 1
        (fun _ x => (s ^ 2)⁻¹ * jetPositionWeight κ s x) ty.2.val) := by
  dsimp only
  let M := fun (i : Fin (r + 1)) (t : I i) => ((s ^ 2)⁻¹ * ‖(1 : ℂ)‖) *
    ((K i t).maskedDegreeNorm κ s (d.degree i)
      (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j)))).toReal
  have hM (i : Fin (r + 1)) (t : I i) : 0 ≤ M i t := by dsimp [M]; positivity
  have hMs (i : Fin (r + 1)) : Summable (M i) :=
    jetKernelTree_masked_inputMass_summable (K i) κ ρ s hρ hs (hK i) (d.degree i)
      (fun α => d.mask i (fun j => α (Fin.cast (d.length i) j))) 1
  let data : (t : (i : Fin (r + 1)) → I i) →
      JetKernelOneStepNormData JetLeg (ℤ × ℤ) E (fun i => d.degree i + 2) d.retained
        (fun i => M i (t i)) (c₁ / cΓ) := fun t =>
    d.unitData g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl
      (fun i => K i (t i))
      (fun i => jetKernelTree_family_finiteAt (K i) κ ρ s (hK i) (t i)) (fun _ => 1)
  have hh := jetKernelTreePrimitive_joint_complete_summable
    (fun i => d.degree i + 2) d.retained I M hM hMs (c₁ / cΓ) (div_nonneg hc₁ hcΓ.le) data
  exact (Equiv.sigmaEquivProd ((i : Fin (r + 1)) → I i)
    {y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
      (y (Fin.natAdd (d.pairs + d.pairs)
        (⟨0, by have hn := d.nonconstant; change 2 ≤ d.external at hn; omega⟩ : Fin d.external))).2 = 0}).summable_iff.mp hh

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreePhysical_joint_complete_summable`

```lean
theorem jetKernelTreePhysical_joint_complete_summable
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → E) (κ ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) ≤
      c₁ * s ^ (l.2.order + m.2.order) / s)
    (I : Fin (r + 1) → Type*) (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤) :
    let pin : Fin d.external := ⟨0, by have hh := d.nonconstant; change 2 ≤ d.external at hh; omega⟩
    Summable (fun ty : ((i : Fin (r + 1)) → I i) ×
        {y : Fin (d.pairs + d.pairs + d.external) → JetLeg × (ℤ × ℤ) //
          (y (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant d.family (jetKernelOneStepUnitPairing s cΓ g.value)
        (jetKernelOneStepMaskedInput d.family d.mask
          (fun i => ((K i (ty.1 i)).rescaleJets s).smul 1)) 1
        (fun _ x => (s ^ 2)⁻¹ * jetPositionWeight κ s x) ty.2.val)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
