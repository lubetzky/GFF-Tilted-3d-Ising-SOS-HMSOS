-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionCarry
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
import Mathlib.Tactic

/-! # Complete-word degree bound on a finite jet section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

private theorem vacuumPlanarSpatial_alternating_zero_of_repeat
    {n : ℕ} (K : (Fin n → JetLeg) → (Fin n → Pt) → ℂ)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (i j : Fin n)
    (hij : i ≠ j) (ha : α i = α j) (hx : x i = x j)
    (h : jetKernelOneStepAlternating K α x = K α x) :
    K α x = 0 := by
  have ea : α ∘ Equiv.swap i j = α := funext fun l => Equiv.apply_swap_eq_self ha l
  have ex : x ∘ Equiv.swap i j = x := funext fun l => Equiv.apply_swap_eq_self hx l
  have hs := jetKernelOneStepAlternating_comp K α x (Equiv.swap i j)
  rw [ea, ex, h, Equiv.Perm.sign_swap hij] at hs
  norm_num at hs
  linear_combination (1 / 2 : ℂ) * hs

/-- An ordered coefficient on a finite section vanishes above the
number of section leg labels. This is coefficientwise Pauli
cancellation before any contraction or summation. -/
theorem vacuumPlanarSpatial_restrictedRaw_eq_zero_of_card_lt (V : Finset Pt)
    (U : SourceWord → Raw) (w : SourceWord) {n : ℕ} (hn : Fintype.card (JetLeg × V) < n)
    (α : Fin n → JetLeg) (x : Fin n → Pt)
    (hAlt : jetKernelOneStepAlternating (vacuumPlanarSpatialRestrict V U w n) α x =
      vacuumPlanarSpatialRestrict V U w n α x) :
    vacuumPlanarSpatialRestrict V U w n α x = 0 := by
  classical
  by_cases hx : ∀ i, x i ∈ V
  · let l (i : Fin n) : JetLeg × V := ⟨α i, ⟨x i, hx i⟩⟩
    have ht : ¬ Function.Injective l := by
      intro hl
      have hc := Fintype.card_le_of_injective l hl
      rw [Fintype.card_fin] at hc
      exact (not_lt_of_ge hc) hn
    obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp ht
    exact vacuumPlanarSpatial_alternating_zero_of_repeat
      (vacuumPlanarSpatialRestrict V U w n) α x i j hij
      (congrArg Prod.fst he) (congrArg (fun z : JetLeg × V => z.2.val) he) hAlt
  · simp only [vacuumPlanarSpatialRestrict, ite_eq_right hx]

/-- The complete-degree cutoff applies to every original labelled
subword of the compensated outer input, on every finite jet section. -/
theorem vacuumPlanarSpatial_restrictedOuter_eq_zero_of_card_lt
    [LinearOrder FieldOccurrence] {p : Fin 2 → ℝ × ℝ}
    (ordinary : Finset FieldOccurrence → ℂ)
    (marked : Finset FieldOccurrence → FirstBulkSourceMultiIndex → ℂ)
    (a c : {x : ℝ // 0 < x}) (ρ : NNReal) (hρ : 0 < ρ)
    (hw : firstBulkSourceMarkedNorm marked a c ρ < ⊤)
    (J : JetKernel p) (V : Finset Pt) (e : SourceWord)
    (n : ℕ) (hn : Fintype.card (JetLeg × V) < n) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    let U : SourceWord → Raw := fun w => match w with
      | [] => sourceRGRawAdd
        (coefficientRgZeroJetRaw (coefficientRgTorusFirstStepOrderedBulkKernel ordinary p)) J.value
      | f :: fs => firstStepOrderedSourceEndpoint marked p (f,fs)
    vacuumPlanarSpatialRestrict V U e n α x = 0 := by
  intro U
  exact vacuumPlanarSpatial_restrictedRaw_eq_zero_of_card_lt V U e hn α x
    (vacuumPlanarSpatial_correctionCarry_outerInput ordinary marked a c ρ hρ hw J V e n α x)

/-- If one complete child degree is beyond a cutoff shared by the
source subwords, its canonical contraction vanishes separately for
every allocation. -/
theorem vacuumPlanarSpatial_allocatedColor_eq_zero_of_cutoff
    {r : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum r) (U : SourceWord → Raw) (w : SourceWord)
    (cut : ℕ) (i : Fin r) (hi : cut < d.degree i + 2)
    (hU : ∀ v n (a : Fin n → JetLeg) (x : Fin n → Pt), cut < n → U v n a x = 0)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) :
    allocate w U (fun K => sourceRGRawColorContraction g r d K n α x) = 0 := by
  have hz (owner : Fin w.length → Fin r) :
      sourceRGRawColorContraction g r d (fun j => U (subword w owner j)) n α x = 0 := by
    rw [sourceRGRawColorContraction_eq_zero_of_slot g d _ i
      (fun a x => hU _ _ a x (by rw [d.length]; exact hi))]
    rfl
  simp only [allocate, hz, mul_zero, Finset.sum_const_zero]

end TiltedIsing.Impl.RG.Packet3

