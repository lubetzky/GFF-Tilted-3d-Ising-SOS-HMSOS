-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingIntegral
public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingRepin
import all TiltedIsing.Impl.RG.RouteBReferenceRootedChild
import TiltedIsing.Impl.RG.JetKernelOneStepWickAnchor
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionTranslate
import Mathlib.Tactic.LinearCombination

/-! # Translation of the signed retained-field matching test -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The actual signed matching row is invariant under a common shift
on its reciprocal branch. Both the enumeration of repeated source edges
and the child masks follow the translated placement. -/
theorem routeB_fieldMatchingTestedRow_translate_of_reciprocal
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (w : Fin (q+q+f) → JetLeg × Pt) (e : Fin m → CoefficientRgEdge) (a : Pt)
    (hRec : InfraredReciprocalMomentum
      (jetWordMomentum p (Prod.fst ∘ w) + jetQuasiMomentum α u + ∑ l, η l)) :
    routeBFieldMatchingTestedRow G U A mask owner σ α u η
      (fun l => ((w l).1,(w l).2 + a)) (physicalT2ShiftEdge a ∘ e) =
      routeBFieldMatchingTestedRow G U A mask owner σ α u η w e := by
  classical
  let L := List.ofFn e
  let L' := List.ofFn (physicalT2ShiftEdge a ∘ e)
  let K := sourceRGRawMaskedInput A mask
    (fun v => U (subword L (owner ∘ Fin.cast List.length_ofFn) v))
  let K' := sourceRGRawMaskedInput A mask
    (fun v => U (subword L' (owner ∘ Fin.cast List.length_ofFn) v))
  let w' (l : Fin (q+q+f)) := ((w l).1,(w l).2 + a)
  let phase := renormalizedLatticeCharacter (jetWordMomentum p (Prod.fst ∘ w)) a
  have hWord (v : Fin r) :
      subword L' (owner ∘ Fin.cast List.length_ofFn) v =
        (subword L (owner ∘ Fin.cast List.length_ofFn) v).map (physicalT2ShiftEdge a) := by
    have h := vacuumPlanar_subword_map L (physicalT2ShiftEdge a)
      (owner ∘ Fin.cast List.length_ofFn) v
    let select (l : {l : SourceWord // l.length = m}) :=
      subword l.val (owner ∘ Fin.cast l.property) v
    have hList : (⟨L', List.length_ofFn⟩ : {l : SourceWord // l.length = m}) =
        ⟨L.map (physicalT2ShiftEdge a), (List.length_map _).trans List.length_ofFn⟩ :=
      Subtype.ext (List.map_ofFn (f := e) (g := physicalT2ShiftEdge a)).symm
    refine (congrArg select hList).trans ?_
    simpa only [select, Function.comp_def, Fin.cast_cast] using h
  have hInput : jetKernelOneStepInputProduct A K' w' = jetKernelOneStepInputProduct A K w * phase := by
    have hLocal (v : Fin r) :
        K' v (fun k => (w' ((A.words v).get k)).1) (fun k => (w' ((A.words v).get k)).2) =
          K v (fun k => (w ((A.words v).get k)).1) (fun k => (w ((A.words v).get k)).2) *
          renormalizedLatticeCharacter (jetWordMomentum p (fun k => (w ((A.words v).get k)).1)) a := by
      by_cases h : mask v (fun k => (w ((A.words v).get k)).1)
      · simpa only [K, K', w', sourceRGRawMaskedInput, h, ite_true, hWord v] using
          hU a (subword L (owner ∘ Fin.cast List.length_ofFn) v) (A.words v).length
            (fun k => (w ((A.words v).get k)).1) (fun k => (w ((A.words v).get k)).2)
      · simp only [K, K', w', sourceRGRawMaskedInput, h, ite_false, zero_mul]
    simp only [jetKernelOneStepInputProduct, hLocal, Finset.prod_mul_distrib, phase]
    congr 1
    simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, Function.comp_apply]
    exact jetKernelOneStep_prod_occurrences A (fun l =>
      renormalizedLatticeCharacter
        (infraredSignedMomentum (w l).1.1 (p (infraredLabelFlavor (w l).1.1))) a)
  have hCov : jetKernelOneStepCovariance G.value (w' ∘ Fin.castAdd f) =
      jetKernelOneStepCovariance G.value (w ∘ Fin.castAdd f) := by
    funext b c
    exact G.translate a _ _
  let ret (i : Fin f) := Fin.natAdd (q+q) i
  have hPhase := routeB_fieldMatchingPhase_translate_of_reciprocal
    (jetWordMomentum p (Prod.fst ∘ w)) α u η (Prod.snd ∘ w ∘ ret) (anchor ∘ e) a hRec
  unfold routeBFieldMatchingTestedRow
  change (jetKernelOneStepInputProduct A K' w' *
      gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (w' ∘ Fin.castAdd f)) σ) * _ =
    (jetKernelOneStepInputProduct A K w *
      gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (w ∘ Fin.castAdd f)) σ) * _
  rw [hInput,hCov]
  simp only [phase, physicalT2_anchor_shift, Function.comp_def, ret] at hPhase ⊢
  linear_combination jetKernelOneStepInputProduct A K w *
    gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (fun i => w (Fin.castAdd f i))) σ *
    jetWordMultiplier α (fun i => (w (Fin.natAdd (q+q) i)).1.2) u * hPhase

/-- The signed HasSum agrees at two field pins on a fixed matching
label fibre. The fixed source colors allow repeated edges at either pin. -/
theorem routeB_repinFieldMatching_hasSum_of_reciprocal
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant p U)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (labels : Fin (q+q+f) → Fin 4) (col : Fin m → Fin 3)
    (i j : Fin (q+q+f)) (v : ℂ)
    (hRec : InfraredReciprocalMomentum
      (jetWordMomentum p (fun l => (labels l, JetMultiIndex.zero)) + jetQuasiMomentum α u + ∑ l, η l)) :
    let X (k : Fin (q+q+f)) :=
      {w : {w : Fin (q+q+f) → JetLeg × Pt // (w k).2 = 0} × (Fin m → CoefficientRgEdge) //
        (∀ l, (w.1.val l).1.1 = labels l) ∧ (∀ l, (w.2 l).2 = col l)}
    let row (k : Fin (q+q+f)) (w : X k) :=
      routeBFieldMatchingTestedRow G U A mask owner σ α u η w.val.1.val w.val.2
    HasSum (row i) v → HasSum (row j) v := by
  intro X row h
  let E : X i ≃ X j :=
    Equiv.subtypeEquiv (routeBFieldMatchingRepinEquiv i j) (fun _ => Iff.rfl)
  apply E.hasSum_iff.mp
  refine h.congr_fun fun w => ?_
  have hMom : jetWordMomentum p (Prod.fst ∘ w.val.1.val) =
      jetWordMomentum p (fun l => (labels l, JetMultiIndex.zero)) := by
    simp only [jetWordMomentum, Function.comp_apply, w.property.1]
  have hShift := routeB_fieldMatchingTestedRow_translate_of_reciprocal
    G hU A mask owner σ α u η w.val.1.val w.val.2 (-(w.val.1.val j).2)
    (by rw [hMom]; exact hRec)
  change routeBFieldMatchingTestedRow G U A mask owner σ α u η
      (fun l => ((w.val.1.val l).1,(w.val.1.val l).2 - (w.val.1.val j).2))
      (fun l => item5TranslateSource (-(w.val.1.val j).2) (w.val.2 l)) =
    routeBFieldMatchingTestedRow G U A mask owner σ α u η w.val.1.val w.val.2
  simpa only [sub_eq_add_neg, rootedChild_translate_source, Function.comp_def] using hShift

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
