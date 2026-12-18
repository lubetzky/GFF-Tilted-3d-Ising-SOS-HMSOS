-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceFieldMatchingSummand

/-! # The routed integral of a field-pinned matching fibre -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The signed covariance matching with the original allocated input
words and the retained-field and source Fourier tests. -/
@[expose] noncomputable def routeBFieldMatchingTestedRow
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f))
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop)
    (owner : Fin m → Fin r) (σ : Equiv.Perm (Fin q))
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ)
    (w : Fin (q+q+f) → JetLeg × Pt) (sources : Fin m → CoefficientRgEdge) : ℂ :=
  let e := List.ofFn sources
  let own := owner ∘ Fin.cast List.length_ofFn
  let ret (i : Fin f) := Fin.natAdd (q+q) i
  (jetKernelOneStepInputProduct A (sourceRGRawMaskedInput A mask (fun v => U (subword e own v))) w *
    gaussianMomentCoefficient (jetKernelOneStepCovariance G.value (w ∘ Fin.castAdd f)) σ) *
    ((jetSymbolPhase α u (Prod.snd ∘ w ∘ ret) * jetWordMultiplier α (fun i => (w (ret i)).1.2) u) *
      ∏ i, o4WardSamplingPhase (η i) (rgIntegerDisplacement (anchor (sources i))))

/-- At a fixed matching and line flavour, exact incoming support
identifies the sum of the actual tested lattice placements with the
routed loop integral, including the vanishing reciprocal branches. -/
theorem routeB_fieldMatchingIntegral_of_incomingSupport
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {U : SourceWord → Raw} (hU : PhysicalT2SourceCovariant D.shell.p U)
    {r q f m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+f)) (root : Fin r)
    (σ : Equiv.Perm (Fin q)) (ω : Fin q → Fin 2)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (pivot : (v : Fin r) → Fin (A.words v).length) (owner : Fin m → Fin r)
    (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (mask : (v : Fin r) → (Fin (A.words v).length → JetLeg) → Prop) :
    let G := sourceRGShellPairing D (criticalComplexShells D z true j)
    let I := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let X (v : Fin r) := {y :
      {w : Fin (A.words v).length → JetLeg × Pt // (w (pivot v)).2 = 0} ×
        ({l : Fin m // owner l = v} → CoefficientRgEdge) //
      (∀ l, (y.1.val l).1.1 = routedSlotLabels σ ω α ((A.words v).get l)) ∧
        ∀ l, (y.2 l).2 = col l.val}
    let K (v : Fin r) (y : X v) := sourceRGRawMaskedInput A mask
      (fun _ => U ((item5AllocationSlots owner v).map y.val.2)) v
        (Prod.fst ∘ y.val.1.val) (Prod.snd ∘ y.val.1.val)
    let pos (v : Fin r) (y : X v) (k : Fin (A.words v).length) := (y.val.1.val k).2
    let jet (v : Fin r) (y : X v) (k : Fin (A.words v).length) := (y.val.1.val k).1.2
    let offset (l : Fin m) (y : X (owner l)) := (finTwoArrowEquiv ℤ).symm (anchor (y.val.2 ⟨l,rfl⟩))
    let F := routeBMatchingIncomingSymbol A σ ω α u X K pos jet owner η offset
    let a (v : Fin r) := A.wickCenterCharges σ D.shell.p ω α u v +
      referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)
    let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
    let charge t v := (∑ l, infraredPhysicalMomenta D.shell.p
      (routedSlotLabels σ ω α ∘ (A.words v).get)
      (routedSlotMomenta σ t u ∘ (A.words v).get) l) + ∑ l, if owner l = v then η l else 0
    (∀ v, Summable (fun y => ‖K v y‖)) → InfraredReciprocalMomentum total →
    (∀ t v, (∀ e, criticalComplexShells D z true j (ω e) (t e) ≠ 0) →
      InfraredReciprocalMomentum (charge t v) → F t v ≠ 0 → charge t v = 0) →
    (∑' y : (v : Fin r) → X v, ∑' x : {x : Fin r → Pt // x root = 0},
      let W := (routeBFieldPinnedPlacementEquiv A root pivot owner).symm (fun v => (y v).val,x)
      routeBFieldMatchingTestedRow G U A mask owner σ α u η W.1.val W.2) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∫ k : {e : Fin q // e ∉ Set.range I.parentLine} → ReferenceSamplingPlane,
        if total = 0 then
          let t := referenceWickAngularMomentum ∘ I.routeMomenta a k
          (∏ e, criticalComplexShells D z true j (ω e) (t e)) * ∏ v, F t v
        else 0 := by
  intro G I X K pos jet offset F a total charge hK hTotal hSupport
  have hIntegral := routeB_sourcedMatching_eq_exactIntegral_of_incomingSupport D z j hz A root σ ω hc
    α u d hd X K hK pos jet owner η offset hTotal hSupport
  refine Eq.trans ?_ hIntegral
  apply tsum_congr
  intro y
  let coords := (finTwoArrowEquiv ℤ).symm
  have hZero : coords 0 = 0 := by
    funext i
    fin_cases i <;> rfl
  let E : {x : Fin r → Pt // x root = 0} ≃ {x : Fin r → (Fin 2 → ℤ) // x root = 0} :=
    Equiv.subtypeEquiv (Equiv.piCongrRight fun _ => coords) (fun x => by
      change x root = 0 ↔ coords (x root) = 0
      rw [← hZero]
      exact coords.injective.eq_iff.symm)
  rw [← E.tsum_eq]
  apply tsum_congr
  intro x
  have hSlot (l : Fin (q+q+f)) : A.wordSlotsEquiv.symm l = ⟨A.owner l,A.wordSlot l⟩ := by
    apply A.wordSlotsEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (A.get_wordSlot l).symm
  have hWord (l : Fin (q+q+f)) :
      (y (A.wordSlotsEquiv.symm l).1).val.1.val (A.wordSlotsEquiv.symm l).2 =
        (y (A.owner l)).val.1.val (A.wordSlot l) :=
    congrArg (fun s : Σ v, Fin (A.words v).length => (y s.1).val.1.val s.2) (hSlot l)
  have hArray (v : Fin r) : (E x).val v = ![(x.val v).1,(x.val v).2] := rfl
  refine (routeB_fieldMatchingSummand_of_covariant G hU A root pivot owner σ ω α u η mask
      (fun v => (y v).val) x (fun v => (y v).property.1)).trans ?_
  simp only [hArray, K, pos, jet, offset, G, sourceRGRawMaskedInput, Function.comp_def, hWord, Prod.eta,
    GaussianOccurrenceFamily.blackVertex, GaussianOccurrenceFamily.whiteVertex,
    finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, add_comm]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
