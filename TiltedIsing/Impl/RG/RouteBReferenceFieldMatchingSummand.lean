-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldPinnedInput
public import TiltedIsing.Impl.RG.RouteBReferenceFieldPinnedPhase
import Mathlib.Tactic.LinearCombination

/-! # A field-pinned lattice matching reads as a rooted loop summand -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The lattice coefficient of a fixed placed matching, tested with the
ordered external momenta, is the rooted loop summand before the center
sum. The input masks and all allocated source occurrences are retained. -/
theorem routeB_fieldMatchingSummand_of_covariant
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f)) (root : Fin r)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin m → Fin r)
    (σ : Equiv.Perm (Fin q)) (ω : Fin q → Fin 2) (α : Fin f → Fin 4)
    (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (y : (v : Fin r) →
      {z : Fin (A.words v).length → JetLeg × Pt // (z (pivot v)).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge))
    (x : {x : Fin r → Pt // x root = 0})
    (hLabel : ∀ v k, ((y v).1.val k).1.1 = routedSlotLabels σ ω α ((A.words v).get k)) :
    let W := (routeBFieldPinnedPlacementEquiv A root pivot owner).symm (y,x)
    let e := List.ofFn W.2
    let own := owner ∘ Fin.cast List.length_ofFn
    let ret (i : Fin f) := Fin.natAdd (q+q) i
    let rel l := (y (A.owner l)).1.val (A.wordSlot l)
    let pos l := (rel l).2 + x.val (A.owner l)
    let ξ := Fin.append (fun i => ((jetBlackLabel (ω (σ.symm i)), (rel (Fin.castAdd f (Fin.castAdd q i))).1.2),
      pos (Fin.castAdd f (Fin.castAdd q i))))
      (fun i => ((jetWhiteLabel (ω i), (rel (Fin.castAdd f (Fin.natAdd q i))).1.2),
        pos (Fin.castAdd f (Fin.natAdd q i))))
    let child := sourceRGRawMaskedInput A mask (fun v => U ((item5AllocationSlots owner v).map (y v).2))
    let coord (a : Pt) := ![a.1,a.2]
    (jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A mask (fun v => U (subword e own v))) W.1.val *
      gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (W.1.val ∘ Fin.castAdd f)) σ) *
      ((jetSymbolPhase α u (Prod.snd ∘ W.1.val ∘ ret) *
        jetWordMultiplier α (fun i => (W.1.val (ret i)).1.2) u) *
        ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (anchor (W.2 i)))) =
    (Complex.exp (∑ v, referenceLatticeFourierPairing (A.wickCenterCharges σ p ω α u v) (coord (x.val v))) *
      ∏ i, Complex.exp (referenceLatticeFourierPairing (referenceWickCenterMomentum (η i))
        (coord (x.val (owner i)) + coord (anchor ((y (owner i)).2 ⟨i,rfl⟩))))) *
      (((∏ v, child v (Prod.fst ∘ (y v).1.val) (Prod.snd ∘ (y v).1.val)) *
        (jetSymbolPhase α u (Prod.snd ∘ rel ∘ ret) *
          jetWordMultiplier α (fun i => (rel (ret i)).1.2) u)) *
        gaussianMomentCoefficient (jetKernelOneStepCovariance G.value ξ) σ) := by
  intro W e own ret rel pos ξ child coord
  obtain ⟨hField,hSource⟩ := routeBFieldPinnedPlacementEquiv_symm_word A root pivot owner y x
  have hAt (l : Fin (q+q+f)) : W.1.val l = ((rel l).1,pos l) := by
    have h := hField (A.owner l) (A.wordSlot l)
    rw [A.get_wordSlot] at h
    exact h
  have hLabelAt (l : Fin (q+q+f)) : (rel l).1.1 = routedSlotLabels σ ω α l := by
    simpa only [rel, A.get_wordSlot] using hLabel (A.owner l) (A.wordSlot l)
  have hInternal : W.1.val ∘ Fin.castAdd f = ξ := by
    funext l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · simp only [Function.comp_apply, hAt, ξ, Fin.append_left]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      simpa only [routedSlotLabels, Fin.append_left] using hLabelAt (Fin.castAdd f (Fin.castAdd q i))
    · simp only [Function.comp_apply, hAt, ξ, Fin.append_right]
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      simpa only [routedSlotLabels, Fin.append_left, Fin.append_right] using
        hLabelAt (Fin.castAdd f (Fin.natAdd q i))
  have hSrc (i : Fin m) : anchor (W.2 i) =
      anchor ((y (owner i)).2 ⟨i,rfl⟩) + x.val (owner i) := by
    change anchor (((routeBFieldPinnedPlacementEquiv A root pivot owner).symm (y,x)).2 i) = _
    rw [hSource, item5TranslateSource, item5SourceAt_anchor]
  have hIn := routeB_fieldPinnedInputProduct_of_covariant hU A root pivot owner mask y x
  change jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A mask (fun v => U (subword e own v))) W.1.val =
    (∏ v, child v (Prod.fst ∘ (y v).1.val) (Prod.snd ∘ (y v).1.val)) * _ at hIn
  simp only [jetWordMomentum, hLabel] at hIn
  have hPhase := routeB_fieldPinnedPhase_eq_loopPhase A σ p ω α u
    (coord ∘ x.val) (coord ∘ Prod.snd ∘ rel ∘ ret) owner η
    (fun i => coord (anchor ((y (owner i)).2 ⟨i,rfl⟩)))
  simp only [Function.comp_apply, coord, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← Prod.fst_add, ← Prod.snd_add, Prod.eta, jetWordMomentum] at hPhase
  simp only [hIn, hInternal, hAt, hSrc, pos, coord, Function.comp_def]
  simp_rw [add_comm (anchor _)]
  dsimp only [ret] at hPhase ⊢
  linear_combination (∏ v, child v (fun k => ((y v).1.val k).1) (fun k => ((y v).1.val k).2)) *
    jetWordMultiplier α (fun i => (rel (Fin.natAdd (q+q) i)).1.2) u *
    gaussianMomentCoefficient (jetKernelOneStepCovariance G.value ξ) σ * hPhase

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
