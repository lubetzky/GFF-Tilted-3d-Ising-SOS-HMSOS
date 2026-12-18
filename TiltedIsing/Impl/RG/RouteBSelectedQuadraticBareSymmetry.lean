-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBSelectedQuadraticOrderedLeaf
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.RG.RouteBSelectedPinnedSeedCharge
import TiltedIsing.Impl.RG.RouteBSelectedPinnedFieldPermutation
import TiltedIsing.Impl.RG.RouteBReferencePinnedUVOrdinaryBudget
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusMarkKernelSymmetry
import all TiltedIsing.Impl.RG.RouteBSelectedMarkedCutPermutation

/-! # Conserved ordinary reads of the pinned quadratic UV seed -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- Before the kinetic subtraction the ordered quadratic UV read is invariant
under charge reversal and alternating under a permutation of the fields and
their conserving momenta. -/
theorem routeB_orderedQuadraticBareLeaf_symmetries
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    (hfin : ∀ f m hf χ α, (∑' r, (((g : ℂ) /
      (packet7C3Parameters D).discriminant)^r • V f m hf χ α r).variation univ) ≠ ⊤)
    (α : Fin 2 → Bool × Bool) (p : Slots 2 0 → ReferenceSamplingPlane)
    (hp : ∑ a, p a = 0) (π : Equiv.Perm (Fin 2)) :
    let B : SelectedPlaneWords := fun f m β col =>
      ((1 + nativeStepRatio D g 0)⁻¹ ^ (f / 2) : ℂ) •
        packet9RouteBReferencePlaneSeed D g c V hfin f m β col
    let L := routeBOrderedQuadraticLeaf D B
    L (fun i => ((α i).1, !(α i).2)) p = L α p ∧
      L (α ∘ π) (p ∘ π.sumCongr (Equiv.refl (Fin 0))) = (π.sign : ℂ) * L α p := by
  classical
  intro B L
  let W (γ : Fin 2 → Bool × Bool) :=
    routeBReferenceUVMeasure D g V 2 0 (by decide) Fin.elim0 γ (hfin 2 0 (by decide) _ γ)
  let a := (1 + nativeStepRatio D g 0)⁻¹
  let j (γ : Fin 2 → Bool × Bool) (δ : Fin 2 → JetMultiIndex) : ReceiverLegs 2 :=
    fun i => (γ i, δ i)
  let δ₀ : Fin 2 → JetMultiIndex := fun _ => JetMultiIndex.zero
  have hWord (γ : Fin 2 → Bool × Bool) (δ : Fin 2 → JetMultiIndex) :
      B 2 0 (j γ δ) Fin.elim0 = if δ = δ₀ then a • W γ else 0 := by
    have hc : (∀ l, (j γ δ l).2 = JetMultiIndex.zero) ↔ δ = δ₀ := ⟨funext, congrFun⟩
    change (a ^ (2 / 2) : ℂ) • _ = _
    rw [packet9RouteBReferencePlaneSeed_apply D g c V hfin (by decide) even_two]
    by_cases hδ : δ = δ₀
    · rw [ite_eq_left (hc.mpr hδ), ite_eq_left hδ, Finset.sum_eq_single Fin.elim0]
      · simp only [Nat.reduceDiv, pow_one, Nat.factorial_zero, Nat.cast_one,
          Finset.univ_eq_empty, Finset.prod_empty, mul_one, one_smul]
        rfl
      · intro χ _ hχ
        exact (hχ (Subsingleton.elim _ _)).elim
      · intro h
        exact (h (Finset.mem_univ _)).elim
    · rw [ite_eq_right (mt hc.mp hδ), ite_eq_right hδ, smul_zero]
  have hRead (γ : Fin 2 → Bool × Bool) (q : Slots 2 0 → ReferenceSamplingPlane) :
      L γ q = receiverLeaf D (a • W γ) (fun _ => []) q := by
    unfold L routeBOrderedQuadraticLeaf
    change (∑ δ, receiverLeaf D (B 2 0 (j γ δ) Fin.elim0)
      (selectedPlaneDirections ∘ j γ δ) q) = _
    rw [Finset.sum_eq_single δ₀]
    · rw [hWord, ite_eq_left rfl]
      have hd : selectedPlaneDirections ∘ j γ δ₀ = fun _ => [] := by
        funext l
        simp [j, δ₀, selectedPlaneDirections, JetMultiIndex.zero]
      rw [hd]
    · intro δ _ hδ
      rw [hWord, ite_eq_right hδ]
      simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout,
        VectorMeasure.integral_zero_vectorMeasure]
    · simp
  let γ (i : Fin 2) := ((α i).1, !(α i).2)
  let e := π.sumCongr (Equiv.refl (Fin 0))
  let pin : Slots 2 0 := .inl 0
  let R (x : Pos 2 0) := referenceUV_reanchor pin (x ∘ e)
  have hR : Measurable R := (referenceUV_reanchor_measurable pin).comp
    (measurable_pi_iff.mpr fun l => measurable_pi_apply (e l))
  have hUVflip : W γ = W α := by
    unfold W routeBReferenceUVMeasure
    congr 1
    funext r
    congr 1
    cases r with
    | zero => rw [hV.ordinary_zero _ _ γ, hV.ordinary_zero _ _ α]
    | succ r =>
        simpa only [pow_zero, one_smul] using
          (hV.reverseCharge (m := 0) (by decide : 2 ≤ 2) Fin.elim0 α (r+1) (by omega)).symm
  have hUVperm : W (α ∘ π) = (π.sign : ℂ) • (W α).map R := by
    unfold W routeBReferenceUVMeasure
    apply referenceUV_sumCoefficients_smul_map _ _ _ _ _ _ hR
    intro r
    cases r with
    | zero => simp [hV.ordinary_zero _ _ (α ∘ π), hV.ordinary_zero _ _ α]
    | succ r =>
        rw [hV.fieldPermute (m := 0) (by decide : 2 ≤ 2) even_two Fin.elim0 α (r+1) (by omega) π]
        rw [VectorMeasure.map_smul, smul_comm]
        rfl
  constructor
  · rw [hRead, hRead, hUVflip]
  · rw [hRead, hRead, hUVperm, smul_comm, ← VectorMeasure.map_smul]
    have hp' : ∑ a, (p ∘ e) a = 0 := (Equiv.sum_comp e p).trans hp
    haveI : IsFiniteMeasure (a • W α).variation := complexMeasure_isFiniteMeasure_variation _
    have hCompose : (p ∘ e) ∘ e.symm = p := by
      funext l
      simp
    rcases Int.units_eq_one_or π.sign with h | h
    · have h' := receiverLeaf_markedCut_map D pin π (fun _ => []) (p ∘ e) hp' (a • W α) 1
      change receiverLeaf D ((1 : ℝ) • (a • W α).map R) (fun _ => []) (p ∘ e) =
        ((1 : ℝ) : ℂ) * receiverLeaf D (a • W α) (fun _ => []) ((p ∘ e) ∘ e.symm) at h'
      rw [hCompose] at h'
      change receiverLeaf D ((π.sign : ℂ) • (a • W α).map R) (fun _ => []) (p ∘ e) = _
      simpa only [h, Units.val_one, Int.cast_one, Complex.ofReal_one, one_smul, one_mul] using h'
    · have h' := receiverLeaf_markedCut_map D pin π (fun _ => []) (p ∘ e) hp' (a • W α) (-1)
      change receiverLeaf D ((-1 : ℝ) • (a • W α).map R) (fun _ => []) (p ∘ e) =
        ((-1 : ℝ) : ℂ) * receiverLeaf D (a • W α) (fun _ => []) ((p ∘ e) ∘ e.symm) at h'
      rw [hCompose] at h'
      change receiverLeaf D ((π.sign : ℂ) • (a • W α).map R) (fun _ => []) (p ∘ e) = _
      simpa only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, Complex.ofReal_neg,
        Complex.ofReal_one, neg_smul, one_smul] using h'

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
