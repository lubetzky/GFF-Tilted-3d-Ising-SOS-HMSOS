-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedSectionIndex
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionTranslate

/-! # From the anchored field norm to the emitted summation carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- A fixed jet word can be extracted from a relative rooted sector
without summing over an extra translation. The retained jet power and
field factorial are explicit in the conversion to unweighted mass. -/
theorem emittedSection_relativeRoots_mass_le
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) (B : SourceWord → Raw)
    (hB : ∀ (t : Pt) w n a x,
      ‖B (w.map (fun f => (f.1 + selectedPatchFourierCoord t, f.2)))
        n a (fun j => x j + t)‖ = ‖B w n a x‖)
    {n : ℕ} (pin : Fin n) (a : Fin n → JetLeg)
    (Γ : AddSubgroup Pt) (e : CoefficientRgEdge) {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) :
    let Y := {f : CoefficientRgEdge // f.2 = e.2 ∧ anchor f - anchor e ∈ Γ}
    let rootMass (z : CorrectionRetainedWord pin 2 × OrderedFieldRoot) :=
      correctionRetainedWordWeight κ s z.1 *
        vacuumPlanarCorrectionRootEnvelope g B
          (List.ofFn fun j => (selectedPatchFourierCoord (z.1.2 j), e.2)) n
          (Prod.fst ∘ z.1.1.val) (Prod.snd ∘ z.1.1.val) z.2
    let major (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :=
      vacuumPlanarCorrectionRootEnvelope g B [e,u.1.2.val] n a u.2 u.1.1
    let weight (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :=
      Real.exp (κ * Real.sqrt (s * ‖rgIntegerDisplacement (anchor u.1.2.val - anchor e)‖))
    Summable rootMass →
      (∀ u, 0 ≤ major u) ∧ Summable major ∧
      Summable (fun u => weight u * (s ^ jetWordOrder a / (n.factorial : ℝ)) * major u) ∧
      (∑' u, weight u * (s ^ jetWordOrder a / (n.factorial : ℝ)) * major u) ≤
        ∑' z, rootMass z := by
  intro Y rootMass major weight hRoots
  let R (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :=
    (emittedSectionRelativeWord pin a Γ e (u.1.2,u.2),u.1.1)
  have hR : Function.Injective R := by
    intro u v h
    have hOut := emittedSectionRelativeWord_injective pin a Γ e (congrArg Prod.fst h)
    exact Prod.ext (Prod.ext (congrArg Prod.snd h) (Prod.mk.inj hOut).1)
      (Prod.mk.inj hOut).2
  have hpos (w : CorrectionRetainedWord pin 2 × OrderedFieldRoot) : 0 ≤ rootMass w := by
    unfold rootMass correctionRetainedWordWeight
    apply mul_nonneg (by positivity)
    rcases w.2 with _ | (d | ⟨r,d⟩)
    · exact norm_nonneg _
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
  have hmajor (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) : 0 ≤ major u := by
    unfold major
    rcases u.1.1 with _ | (d | ⟨r,d⟩)
    · exact norm_nonneg _
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
    · unfold vacuumPlanarCorrectionRootEnvelope vacuumPlanarAllocatedCorrectionEnvelope
      positivity
  let c := s ^ jetWordOrder a / (n.factorial : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have hw (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) : 1 ≤ weight u :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hle (u : (OrderedFieldRoot × Y) × (Fin n → Pt)) :
      weight u * c * major u ≤ rootMass (R u) := by
    let t := -u.2 pin
    let Z := emittedSectionRelativeWord pin a Γ e (u.1.2,u.2)
    have hword := emittedSectionRelativeWord_sourceWord pin a Γ e (u.1.2,u.2)
    have hx : (Prod.snd ∘ Z.1.val) = (fun j => u.2 j + t) := by
      funext j
      change u.2 j - u.2 pin = u.2 j + t
      exact sub_eq_add_neg _ _
    change weight u * c * major u ≤ correctionRetainedWordWeight κ s Z *
      vacuumPlanarCorrectionRootEnvelope g B _ n a (Prod.snd ∘ Z.1.val) u.1.1
    rw [show (List.ofFn fun j => (selectedPatchFourierCoord (Z.2 j),e.2)) = _ from hword, hx,
      vacuumPlanarCorrectionRootEnvelope_translate_of_input g B t
        (fun f => (f.1 + selectedPatchFourierCoord t,f.2)) (hB t)]
    refine mul_le_mul_of_nonneg_right ?_ (hmajor u)
    let X := Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ Z.1.val) ∪
      Set.range (rgIntegerDisplacement ∘ Z.2)
    have hX : Bornology.IsBounded X :=
      ((Set.finite_range _).union (Set.finite_range _)).isBounded
    have hdist : dist (rgIntegerDisplacement (Z.2 1)) (rgIntegerDisplacement (Z.2 0)) ≤
        Metric.diam X :=
      Metric.dist_le_diam_of_mem hX (Or.inr ⟨1,rfl⟩) (Or.inr ⟨0,rfl⟩)
    have ha (f : CoefficientRgEdge) : anchor f = selectedPatchFourierCoord f.1 := by
      simp [anchor, firstTreePlanarOccurrence, blackVertex, selectedPatchFourierCoord]
    have hsub (f f' : CoefficientRgEdge) (v : Pt) :
        rgIntegerDisplacement (selectedPatchFourierCoord f.1 - v) -
          rgIntegerDisplacement (selectedPatchFourierCoord f'.1 - v) =
        rgIntegerDisplacement (anchor f - anchor f') := by
      rw [ha, ha]
      ext <;> simp [rgIntegerDisplacement]
    have hdiff : rgIntegerDisplacement (Z.2 1) - rgIntegerDisplacement (Z.2 0) =
        rgIntegerDisplacement (anchor u.1.2.val - anchor e) :=
      hsub u.1.2.val e (u.2 pin)
    rw [dist_eq_norm, hdiff] at hdist
    unfold c correctionRetainedWordWeight
    rw [← mul_div_assoc, mul_comm (weight u)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hs.le _)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist hs.le)) hκ)
  have hPull := hRoots.comp_injective hR
  have hC := hPull.of_nonneg_of_le
    (fun u => mul_nonneg (mul_nonneg (zero_le_one.trans (hw u)) hc.le) (hmajor u)) hle
  have hPlain : Summable (fun u => c * major u) :=
    hC.of_nonneg_of_le (fun u => mul_nonneg hc.le (hmajor u)) (fun u =>
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hc.le (hw u)) (hmajor u))
  exact ⟨hmajor, (summable_mul_left_iff hc.ne').mp hPlain, hC,
    (hC.tsum_le_tsum hle hPull).trans (tsum_comp_le_tsum_of_inj hRoots hpos hR)⟩

end TiltedIsing.Impl.RG.Packet3

