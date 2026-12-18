-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingIntegral
public import TiltedIsing.Impl.RG.RouteBReferenceRelativeMatchingMass

/-! # Absolute tested mass at a retained-field pin -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- Each fixed connected matching is absolutely summable at an arbitrary
field pin. The Fourier phases have unit norm, and the finite set of jet
labels bounds the remaining test factors. Empty source allocations are
included, so the same estimate applies to the ordinary sector. -/
theorem routeB_fieldMatchingTested_summable_of_childMass
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (root : Fin r) (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin m → Fin r)
    (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hLine : ∀ a b : JetLeg, Summable (fun x : Pt => ‖G.value (a,x) (b,0)‖))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop) :
    let Child (i : Fin r) :=
      {z : Fin (A.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} ×
        ({l : Fin m // owner l = i} → CoefficientRgEdge)
    let child (i : Fin r) (z : Child i) :=
      U ((item5AllocationSlots owner i).map z.2) (A.words i).length
        (Prod.fst ∘ z.1.val) (Prod.snd ∘ z.1.val)
    (∀ i, Summable (fun z => ‖child i z‖)) →
    let W := {z : Fin (q+q+f) → JetLeg × Pt // (z ((A.words root).get (pivot root))).2 = 0} ×
      (Fin m → CoefficientRgEdge)
    Summable (fun w : W => ‖routeBFieldMatchingTestedRow G U A mask owner σ α u η
      w.1.val w.2‖) := by
  classical
  intro Child child hChild W
  let E := routeBFieldPinnedPlacementEquiv A root pivot owner
  let ret (i : Fin f) := Fin.natAdd (q+q) i
  let radius := ∑ δ : Fin f → JetMultiIndex, ‖jetWordMultiplier α δ u‖
  have hMass := packet9RouteB_relativeFieldMatching_summable_of_childMass G U A
    root pivot owner σ hc hLine hChild
  apply E.symm.summable_iff.mp
  refine (hMass.mul_right radius).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  rintro ⟨y,x⟩
  let w := E.symm (y,x)
  have hSlot (l : Fin (q+q+f)) :
      w.1.val l = let z := (y (A.owner l)).1.val (A.wordSlot l)
        (z.1,z.2 + x.val (A.owner l)) := by
    have h := (routeBFieldPinnedPlacementEquiv_symm_word A root pivot owner y x).1
      (A.owner l) (A.wordSlot l)
    rw [A.get_wordSlot] at h
    exact h
  let place (l : Fin (q+q+f)) :=
    let z := (y (A.owner l)).1.val (A.wordSlot l)
    (z.1,z.2 + x.val (A.owner l))
  have hPlace : place = w.1.val := (funext hSlot).symm
  change ‖routeBFieldMatchingTestedRow G U A mask owner σ α u η w.1.val w.2‖ ≤
    ‖(∏ i, child i (y i)) *
      gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (place ∘ Fin.castAdd f)) σ‖ *
      radius
  have hIn := routeB_fieldPinnedInputProduct_of_covariant hU A root pivot owner mask y x
  dsimp only at hIn
  change jetKernelOneStepInputProduct A
    (sourceRGRawMaskedInput A mask (fun v => U (subword (List.ofFn w.2)
      (owner ∘ Fin.cast List.length_ofFn) v))) w.1.val = _ at hIn
  have hPhase : ‖jetSymbolPhase α u (Prod.snd ∘ w.1.val ∘ ret)‖ = 1 := by
    simp [jetSymbolPhase, Complex.norm_exp]
  have hJet : ‖jetWordMultiplier α (fun i => (w.1.val (ret i)).1.2) u‖ ≤ radius :=
    Finset.single_le_sum (f := fun b => ‖jetWordMultiplier α b u‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
  simp only [routeBFieldMatchingTestedRow, hIn, hPlace, norm_mul, norm_prod, hPhase, ret,
    one_mul, o4WardSamplingPhase_norm, renormalizedLatticeCharacter_norm, Finset.prod_const_one,
    mul_one]
  have hInput :
      (∏ v, ‖sourceRGRawMaskedInput A mask (fun v => U ((item5AllocationSlots owner v).map (y v).2))
        v (Prod.fst ∘ (y v).1.val) (Prod.snd ∘ (y v).1.val)‖) ≤ ∏ v, ‖child v (y v)‖ := by
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
    unfold sourceRGRawMaskedInput
    split
    · exact le_rfl
    · simpa only [norm_zero] using norm_nonneg (child v (y v))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hInput (norm_nonneg _))
    hJet (norm_nonneg _) (by positivity)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
