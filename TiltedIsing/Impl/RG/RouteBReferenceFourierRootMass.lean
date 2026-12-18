-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusRepeatedRoots
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlanePairing
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedWords
import Mathlib.Tactic
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldEmittedJetWeight
public import TiltedIsing.Impl.RG.O4ReferenceDensityWardOrdinarySamplingPhase

/-! # Relative lattice root mass for the reference Fourier tests -/

public section

open TiltedIsing.Impl.Reference
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem fourierTest_norm_le {f m : ℕ} {κ s C : ℝ}
    (hκ : 0 ≤ κ) (hs : 0 < s) (hC : 1 ≤ C) {pin : Fin f}
    (z : CorrectionRetainedWord pin m) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hBox : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ C * s) :
    let a := Prod.fst ∘ z.1.val
    ‖(jetSymbolPhase (Prod.fst ∘ a) p (Prod.snd ∘ z.1.val) *
      jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (z.2 l))‖ ≤
      (C^(2*f) * (f.factorial : ℝ)) * correctionRetainedWordWeight κ s z := by
  intro a
  have hphase : ‖jetSymbolPhase (Prod.fst ∘ a) p (Prod.snd ∘ z.1.val)‖ = 1 := by
    simp [jetSymbolPhase, Complex.norm_exp, Complex.mul_re]
  simp only [norm_mul, norm_prod, hphase, o4WardSamplingPhase_norm, Finset.prod_const_one,
    one_mul, mul_one]
  refine (emittedField_jetMultiplier_norm_le_of_slowBox a p hs hC hBox).trans ?_
  let X := Set.range (rgIntegerDisplacement ∘ Prod.snd ∘ z.1.val) ∪
    Set.range (rgIntegerDisplacement ∘ z.2)
  let w := Real.exp (κ * Real.sqrt (s * Metric.diam X))
  calc
    C^(2*f) * s^jetWordOrder a ≤ (C^(2*f) * s^jetWordOrder a) * w :=
      le_mul_of_one_le_right (by positivity) (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
    _ = _ := by
      change _ = (C^(2*f) * (f.factorial : ℝ)) * (s^jetWordOrder a * w / (f.factorial : ℝ))
      field_simp [show (f.factorial : ℝ) ≠ 0 by positivity]

private def packFourierWord {f m : ℕ} (hf : 2 ≤ f) (α : Fin f → Fin 4)
    (y : (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)) :
    CorrectionRetainedWord (⟨0, by omega⟩ : Fin f) m :=
  let slots := nativeUVC3LatticeSlots f m hf
  (⟨fun i => ((α i, y.1 i), y.2.val (slots.symm (.inl i))), by
      change y.2.val (slots.symm (.inl ⟨0, by omega⟩)) = 0
      rw [show slots.symm (.inl ⟨0, by omega⟩) = 0 from
        slots.symm_apply_eq.mpr (nativeUVC3LatticeSlots_zero f m hf).symm]
      exact y.2.property⟩,
    fun i => y.2.val (slots.symm (.inr i)))

private theorem packFourierWord_injective {f m : ℕ} (hf : 2 ≤ f) (α : Fin f → Fin 4) :
    Function.Injective (packFourierWord (m := m) hf α) := by
  let slots := nativeUVC3LatticeSlots f m hf
  intro v w h
  have hfield := congrArg (fun u : CorrectionRetainedWord (⟨0, by omega⟩ : Fin f) m =>
    u.1.val) h
  have hsource := congrArg Prod.snd h
  apply Prod.ext
  · funext i
    exact congrArg (fun u : JetLeg × Pt => u.1.2) (congrFun hfield i)
  · apply Subtype.ext
    funext i
    obtain ⟨j, rfl⟩ := slots.symm.surjective i
    rcases j with j | j
    · exact congrArg (fun u : JetLeg × Pt => u.2) (congrFun hfield j)
    · exact congrFun hsource j

private theorem relativeWord_fourierRootMass {κ s C : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hC : 1 ≤ C)
    {f m : ℕ} {pin : Fin f}
    (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hBox : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ C * s)
    (row : CorrectionRetainedWord pin m → OrderedFieldRoot → ℂ)
    (M : CorrectionRetainedWord pin m → OrderedFieldRoot → ℝ)
    (hMass : Summable fun z : CorrectionRetainedWord pin m × OrderedFieldRoot =>
      correctionRetainedWordWeight κ s z.1 * M z.1 z.2)
    (hDom : ∀ z r, ‖row z r‖ ≤ M z r) :
    Summable fun v : CorrectionRetainedWord pin m × OrderedFieldRoot =>
      let a := Prod.fst ∘ v.1.1.val
      ‖row v.1 v.2 * ((jetSymbolPhase (Prod.fst ∘ a) p (Prod.snd ∘ v.1.1.val) *
        jetWordMultiplier (Prod.fst ∘ a) (Prod.snd ∘ a) p) *
        ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (v.1.2 l)))‖ := by
  let K := C^(2*f) * (f.factorial : ℝ)
  refine (hMass.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨z, r⟩
  dsimp only
  rw [norm_mul]
  calc
    _ ≤ M z r * (K * correctionRetainedWordWeight κ s z) :=
      mul_le_mul (hDom z r) (fourierTest_norm_le hκ hs hC z p η hBox)
        (norm_nonneg _) ((norm_nonneg _).trans (hDom z r))
    _ = _ := by ring

/-- Weighted mass over relative words and roots controls the absolute
Fourier root sum, keeping the first field pinned and every source
displacement in its original place. -/
theorem packet9RouteB_fourierRootMass_of_relativeEnvelope
    {κ s C : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s) (hC : 1 ≤ C)
    {f m : ℕ} (hf : 2 ≤ f) (col : Fin m → Fin 3)
    (α : Fin f → Fin 4) (p : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (hBox : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ C * s)
    (row : SourceWord → OrderedFieldRoot → Raw)
    (M : CorrectionRetainedWord (⟨0, by omega⟩ : Fin f) m → OrderedFieldRoot → ℝ)
    (hMass : Summable fun z : CorrectionRetainedWord (⟨0, by omega⟩ : Fin f) m ×
        OrderedFieldRoot => correctionRetainedWordWeight κ s z.1 * M z.1 z.2)
    (hDom : ∀ z r, ‖row (List.ofFn fun j => (selectedPatchFourierCoord (z.2 j), col j))
      r f (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)‖ ≤ M z r) :
    let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
    let slots := nativeUVC3LatticeSlots f m hf
    let x (y : I) := y.2.val ∘ slots.symm
    let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)), col l))
    let a (y : I) := fun l => (α l,y.1 l)
    let test (y : I) := (jetSymbolPhase α p (x y ∘ Sum.inl) * jetWordMultiplier α y.1 p) *
      ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
    Summable (fun v : I × OrderedFieldRoot =>
      ‖row (e v.1) v.2 f (a v.1) (x v.1 ∘ Sum.inl) * test v.1‖) := by
  intro I slots x e a test
  let pack : I → CorrectionRetainedWord (⟨0, by omega⟩ : Fin f) m :=
    packFourierWord hf α
  let E : I × OrderedFieldRoot → CorrectionRetainedWord (⟨0, by omega⟩ : Fin f) m ×
      OrderedFieldRoot := fun v => (pack v.1, v.2)
  have hE : Function.Injective E := by
    intro u v h
    have hRoot := congrArg Prod.snd h
    exact Prod.ext (packFourierWord_injective hf α (congrArg Prod.fst h)) hRoot
  let F (z : CorrectionRetainedWord (⟨0, by omega⟩ : Fin f) m) (r : OrderedFieldRoot) :=
    row (List.ofFn fun l => (selectedPatchFourierCoord (z.2 l), col l)) r f
      (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
  have h := (relativeWord_fourierRootMass hκ hs hC p η hBox F M hMass hDom).comp_injective hE
  exact h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
