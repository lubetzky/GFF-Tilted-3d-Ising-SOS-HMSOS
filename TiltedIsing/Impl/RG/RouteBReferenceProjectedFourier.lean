-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceMixedCutoff
public import TiltedIsing.Impl.RG.JetKernelRelativeMass
import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingTuple

/-! # Fourier tests of the exterior average on the source band -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A conserving test of a repinned row is the same test with its
momenta transported along the slot permutation. -/
theorem routeB_hasSum_repin_test {n : ℕ} (π : Equiv.Perm (Fin (n+1)))
    (q : Fin (n+1) → ℝ × ℝ) (hq : ∑ i, q i = 0)
    (K : RGAnchoredPositionTuple n → ℂ) (u : ℂ)
    (h : HasSum (fun y : RGAnchoredPositionTuple n =>
      K y * ∏ i, o4WardSamplingPhase (q (π i)) (rgIntegerDisplacement (y.val i))) u) :
    HasSum (fun y : RGAnchoredPositionTuple n => K (jetRelativePermute π y) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i))) u := by
  have ht (y : RGAnchoredPositionTuple n) :
      (∏ i, o4WardSamplingPhase (q (π i))
        (rgIntegerDisplacement ((jetRelativePermute π y).val i))) =
        ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)) := by
    have hpos (i) : rgIntegerDisplacement ((jetRelativePermute π y).val i) =
        rgIntegerDisplacement (-y.val (π 0)) + rgIntegerDisplacement (y.val (π i)) := by
      change rgIntegerDisplacement (y.val (π i) - y.val (π 0)) = _
      rw [sub_eq_neg_add, referencePlanar_rgIntegerDisplacement_add]
    have hq' : ∑ i, q (π i) = 0 := (Equiv.sum_comp π q).trans hq
    simp only [hpos]
    rw [o4WardSamplingPhase_prod_translate (fun i => q (π i)), hq']
    have hz (x : ℝ × ℝ) : o4WardSamplingPhase 0 x = 1 := by
      simp [o4WardSamplingPhase, momentumPairing]
    rw [hz, one_mul]
    exact Equiv.prod_comp π (fun i => o4WardSamplingPhase (q i)
      (rgIntegerDisplacement (y.val i)))
  have H := (jetRelativePermute π).hasSum_iff.mpr h
  change HasSum (fun y => K (jetRelativePermute π y) *
    ∏ i, o4WardSamplingPhase (q (π i))
      (rgIntegerDisplacement ((jetRelativePermute π y).val i))) u at H
  simpa only [ht] using H

/-- The signed field average commutes with the conserving Fourier sum.
The lifted permutations can fix the source slots, so their momenta
range over the source plateau in every summand. -/
theorem routeB_hasSum_exterior_test {f n : ℕ}
    (lift : Equiv.Perm (Fin f) → Equiv.Perm (Fin (n+1)))
    (q : Fin (n+1) → ℝ × ℝ) (hq : ∑ i, q i = 0)
    (K : Equiv.Perm (Fin f) → RGAnchoredPositionTuple n → ℂ)
    (u : Equiv.Perm (Fin f) → ℂ)
    (h : ∀ π, HasSum (fun y : RGAnchoredPositionTuple n =>
      K π y * ∏ i, o4WardSamplingPhase (q (lift π i)) (rgIntegerDisplacement (y.val i))) (u π)) :
    HasSum (fun y : RGAnchoredPositionTuple n =>
      ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f),
        (Equiv.Perm.sign π : ℂ) * K π (jetRelativePermute (lift π) y)) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) * u π) := by
  classical
  have hs := (hasSum_sum (s := (Finset.univ : Finset (Equiv.Perm (Fin f))))
      (fun π _ => (routeB_hasSum_repin_test (lift π) q hq (K π) (u π) (h π)).mul_left
        (Equiv.Perm.sign π : ℂ))).mul_left (f.factorial : ℂ)⁻¹
  simpa only [← mul_assoc, ← Finset.sum_mul] using hs

end TiltedIsing.Impl.RG

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory TiltedIsing.Impl.Reference

/-- A field permutation acts on the joint tuple by leaving every source
slot in place. -/
@[expose] def routeBReferenceFieldPerm {f m : ℕ} (hf : 2 ≤ f)
    (π : Equiv.Perm (Fin f)) : Equiv.Perm (Fin (f+m-1+1)) :=
  (nativeUVC3LatticeSlots f m hf).trans
    ((Equiv.sumCongr π (Equiv.refl (Fin m))).trans (nativeUVC3LatticeSlots f m hf).symm)

/-- The exterior average of a labelled mixed sample has the signed plane
pairing on the whole joint band. The measure label tuple follows the
field permutation, and the source labels and source momenta stay fixed. -/
theorem routeBReferenceUVSample_mixed_projected_hasSum
    (G : AdaptedInfraredCutoffData) (g : ℝ)
    (V : RouteBReferenceOrders) (f m : ℕ) (hf : 2 ≤ f)
    (α : Fin f → Bool × Bool) (weight : (Fin m → Bool) → ℂ)
    (hfin : ∀ (π : Equiv.Perm (Fin f)) χ,
      (∑' r, (((g : ℂ) / (packet7C3Parameters G).discriminant)^r •
        V f m hf χ (α ∘ π) r).variation Set.univ) ≠ ⊤)
    (hp : ∀ (π : Equiv.Perm (Fin f)) χ r,
      ∀ᵐ x ∂(V f m hf χ (α ∘ π) r).variation, x (.inl ⟨0, by omega⟩) = 0)
    (b : ℝ) (hb : 0 < b) (hbπ : 2 * b < Real.pi)
    (q : Fin (f+m-1+1) → ℝ × ℝ) (hsum : ∑ i, q i = 0)
    (hq : ∀ i, ‖q i‖ ≤ routeBReferenceSlotRadius G f m hf b i) :
    let W (π : Equiv.Perm (Fin f)) (χ : Fin m → Bool) := routeBReferenceUVMeasure G g V f m hf χ (α ∘ π) (hfin π χ)
    let p := routeBReferenceFieldPerm (m := m) hf
    HasSum (fun y : RGAnchoredPositionTuple (f+m-1) =>
      ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * routeBReferenceMixedSample G f m hf b (W π χ)
          (jetRelativePermute (p π) y).val) *
      ∏ i, o4WardSamplingPhase (q i) (rgIntegerDisplacement (y.val i)))
      ((f.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin f), (Equiv.Perm.sign π : ℂ) *
        ∑ χ, weight χ * ∫ᵛ x, (∏ i, o4WardSamplingPhase
          ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q (p π i)))
          (x (nativeUVC3LatticeSlots f m hf i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W π χ]) := by
  classical
  intro W p
  let K (π : Equiv.Perm (Fin f)) (y : RGAnchoredPositionTuple (f+m-1)) : ℂ :=
    ∑ χ, weight χ * routeBReferenceMixedSample G f m hf b (W π χ) y.val
  let I (π : Equiv.Perm (Fin f)) (χ : Fin m → Bool) : ℂ :=
    ∫ᵛ x, (∏ i, o4WardSamplingPhase
      ((packet7InitialRadius G / 2)⁻¹ • (packet7C3Parameters G).chartInv (q (p π i)))
      (x (nativeUVC3LatticeSlots f m hf i))) ∂[ContinuousLinearMap.mul ℝ ℂ; W π χ]
  let phase (π : Equiv.Perm (Fin f)) (y : RGAnchoredPositionTuple (f+m-1)) : ℂ :=
    ∏ i, o4WardSamplingPhase (q (p π i)) (rgIntegerDisplacement (y.val i))
  have hlabel (π : Equiv.Perm (Fin f)) (χ : Fin m → Bool) :
      HasSum (fun y => routeBReferenceMixedSample G f m hf b (W π χ) y.val * phase π y)
        (I π χ) := by
    have hr (i) : routeBReferenceSlotRadius G f m hf b (p π i) =
        routeBReferenceSlotRadius G f m hf b i := by
      simp only [p, routeBReferenceSlotRadius, routeBReferenceFieldPerm, Equiv.trans_apply,
        Equiv.apply_symm_apply]
      cases nativeUVC3LatticeSlots f m hf i <;> rfl
    exact routeBReferenceUVSample_mixed_hasSum G g V f m hf χ (α ∘ π)
      (hfin π χ) (hp π χ) b hb hbπ (q ∘ p π) ((Equiv.sum_comp (p π) q).trans hsum)
      (fun i => hr i ▸ hq (p π i))
  have hsumLabel (π : Equiv.Perm (Fin f)) :
      HasSum (fun y => K π y * phase π y) (∑ χ, weight χ * I π χ) := by
    have H := hasSum_sum (s := (Finset.univ : Finset (Fin m → Bool)))
      (fun χ _ => (hlabel π χ).mul_left (weight χ))
    simpa only [← mul_assoc, ← Finset.sum_mul, K] using H
  exact routeB_hasSum_exterior_test p q hsum K (fun π => ∑ χ, weight χ * I π χ) hsumLabel

end TiltedIsing.Impl.RG.Packet3
