-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ScalarMarkedCard
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOrderedTranslation
public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Tactic

/-! # Intrinsic source-readout covariance for selected pair rows -/

@[expose] public section

open TiltedIsing.Impl.RG
open TiltedIsing.Impl.RG.Packet3
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

local instance packet9SelectedPairSourceTranslationOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- Taylor readouts commute with an exact source-coordinate equivalence, including for repeated
source labels. This transports intrinsic finite-support readouts without extending either source
germ. -/
theorem coefficientRgSourceTaylorReadout_eq_of_sourceEquiv
    {E E' : Finset CoefficientRgEdge} {m : ℕ}
    (L : CoefficientRgFiniteSource E ≃L[ℂ] CoefficientRgFiniteSource E')
    (c : ℂˣ) (G : CoefficientRgFiniteSource E → ℂ)
    (G' : CoefficientRgFiniteSource E' → ℂ)
    (hG : G' ∘ L = fun A => (c : ℂ) * G A)
    (e : Fin m → E) (e' : Fin m → E')
    (hL : ∀ i, L (Pi.single (e i) 1) = Pi.single (e' i) 1) :
    coefficientRgSourceTaylorReadout G' e' =
      (c : ℂ) * coefficientRgSourceTaylorReadout G e := by
  let Cmul : ℂ ≃L[ℂ] ℂ := ContinuousLinearEquiv.smulLeft c
  have hcomp : G' ∘ L = Cmul ∘ G := by
    funext A
    simpa [Cmul, Units.smul_def, smul_eq_mul] using congrFun hG A
  have hderiv := congrArg (fun f => iteratedFDerivWithin ℂ m f Set.univ 0) hcomp
  have hR := L.iteratedFDerivWithin_comp_right (f := G') (s := Set.univ)
    (x := (0 : CoefficientRgFiniteSource E)) uniqueDiffOn_univ (by simp) m
  have hR' : iteratedFDerivWithin ℂ m (G' ∘ L) Set.univ 0 =
      (iteratedFDerivWithin ℂ m G' Set.univ (L 0)).compContinuousLinearMap
        (fun _ => L) := by
    simpa only [Set.preimage_univ, map_zero] using hR
  have hCL := Cmul.iteratedFDerivWithin_comp_left (f := G) (s := Set.univ)
    (x := (0 : CoefficientRgFiniteSource E)) uniqueDiffOn_univ (by simp) m
  rw [hR', hCL] at hderiv
  have hEval := congrArg (fun D => D (fun i => Pi.single (e i) 1)) hderiv
  change iteratedFDerivWithin ℂ m G' Set.univ (L 0)
      (fun i => L (Pi.single (e i) 1)) =
    Cmul (iteratedFDerivWithin ℂ m G Set.univ 0 (fun i => Pi.single (e i) 1)) at hEval
  rw [L.map_zero] at hEval
  have hdirs : (fun i => L (Pi.single (e i) 1)) =
      (fun i => Pi.single (e' i) 1) := funext hL
  rw [hdirs] at hEval
  have hEval' :
      iteratedFDerivWithin ℂ m G' Set.univ 0 (fun i => Pi.single (e' i) 1) =
        (c : ℂ) * iteratedFDerivWithin ℂ m G Set.univ 0
          (fun i => Pi.single (e i) 1) := by
    simpa [Cmul, Units.smul_def, smul_eq_mul] using hEval
  have hEvalStd : iteratedFDeriv ℂ m G' 0 (fun i => Pi.single (e' i) 1) =
      (c : ℂ) * iteratedFDeriv ℂ m G 0 (fun i => Pi.single (e i) 1) := by
    simpa only [iteratedFDerivWithin_univ] using hEval'
  change coefficientRgSourceTaylorReadout G' e' =
    (c : ℂ) * coefficientRgSourceTaylorReadout G e
  unfold coefficientRgSourceTaylorReadout
  rw [hEvalStd]
  ring

/-- The labelled first-step source readout has an exact translation law with no marked-radius
bound: finite source coordinates are permuted by the physical edge shift, and the raw field gains
the Fermi character. -/
theorem movingFirstStepSourceTupleReadout_translate_intrinsic
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (N : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)) (y : ι)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → (ℤ × ℤ))
    {n : ℕ} (e : Fin n → CoefficientRgEdge) (d : ℤ × ℤ) :
    let bulk := movingFirstStepBulkKernel Q K N M sites y
    let t := selectedPatchFourierCoord d
    coefficientRgSourceTupleReadout
      (fun E A => coefficientRgFirstStepSourceField bulk p (F := E) A k α
        (fun i => x i + t))
      (fun i => ((e i).1 + d, (e i).2)) =
      infraredFermiPhase p (fun i => (α i).1) (fun _ => t) *
        coefficientRgSourceTupleReadout
          (fun E A => coefficientRgFirstStepSourceField bulk p (F := E) A k α x) e := by
  classical
  intro bulk t
  let e' := movingSourceEdgeShift d ∘ e
  let E := coefficientRgSourceTupleSupport e
  let E' := coefficientRgSourceTupleSupport e'
  have hE : E' = E.map (movingSourceEdgeShift d).toEmbedding := by
    dsimp only [E, E', e', coefficientRgSourceTupleSupport]
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  let b := initialSourceShift d hE
  let A := initialSourceShiftField b
  let L : CoefficientRgFiniteSource E ≃L[ℂ] CoefficientRgFiniteSource E' :=
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : E' => ℂ) b
  let G (X : CoefficientRgFiniteSource E) :=
    coefficientRgFirstStepSourceField bulk p X k α x
  let G' (X : CoefficientRgFiniteSource E') :=
    coefficientRgFirstStepSourceField bulk p X k α (fun i => x i + t)
  let phase := infraredFermiPhase p (fun i => (α i).1) (fun _ : Fin k => t)
  let f (i : Fin n) : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hAL : ∀ X, L X = A X := by
    intro X
    ext u
    simp [L, A, initialSourceShiftField, ContinuousLinearEquiv.piCongrLeft,
      Equiv.piCongrLeft_apply]
  have hG : G' ∘ L = fun X => phase * G X := by
    funext X
    have h := initialSourceShift_field bulk d
      (fun S hS m => movingFirstStepBulkKernel_translate Q K N M sites y d S hS m)
      p k α x hE X
    simpa [G, G', phase, hAL X, smul_eq_mul] using h
  have hA (i : Fin n) : A (Pi.single (f i) 1) = Pi.single (b (f i)) 1 := by
    funext u
    change (Pi.single (f i) 1 : CoefficientRgFiniteSource E) (b.symm u) = _
    by_cases hu : u = b (f i)
    · subst u
      simp
    · have hne : b.symm u ≠ f i := by
        intro h
        apply hu
        calc
          u = b (b.symm u) := by simp
          _ = b (f i) := by rw [h]
      simp [Pi.single_eq_of_ne, hne, hu]
  have hf (i : Fin n) : L (Pi.single (f i) 1) = Pi.single (b (f i)) 1 := by
    rw [hAL]
    exact hA i
  have hphase_norm : ‖phase‖ = 1 := by
    simpa [phase] using infraredFermiPhase_norm p (fun i => (α i).1) (fun _ => t)
  have hphase_ne : phase ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hphase_norm
    norm_num at hphase_norm
  let phaseUnit : ℂˣ := Units.mk0 phase hphase_ne
  have hread := coefficientRgSourceTaylorReadout_eq_of_sourceEquiv L phaseUnit G G' hG f
      (fun i => b (f i)) hf
  have hcoord (i : Fin n) : b (f i) =
      ⟨e' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩ := by
    apply Subtype.ext
    simp [b, f, e', initialSourceShift, movingSourceEdgeShift]
  have hphase : phase = renormalizedLatticeCharacter (jetWordMomentum p α) t := by
    dsimp [phase]
    rw [show (fun _ : Fin k => t) = (fun _ => (0 : ℤ × ℤ) + t) by simp,
      infraredFermiPhase_translate]
    simp [infraredFermiPhase, rgIntegerDisplacement, sourceMomentumDot, jetWordMomentum,
      renormalizedLatticeCharacter]
  have hunit : (phaseUnit : ℂ) = phase := rfl
  have hcoords : (fun i => b (f i)) =
      (fun i => ⟨e' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) := by
    funext i
    exact hcoord i
  have hread' : coefficientRgSourceTaylorReadout G'
        (fun i => ⟨e' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) =
      renormalizedLatticeCharacter (jetWordMomentum p α) t *
        coefficientRgSourceTaylorReadout G f := by
    rw [hcoords] at hread
    calc
      _ = (phaseUnit : ℂ) * coefficientRgSourceTaylorReadout G f := hread
      _ = renormalizedLatticeCharacter (jetWordMomentum p α) t *
          coefficientRgSourceTaylorReadout G f := by rw [hunit, hphase]
  rw [← hphase] at hread'
  change coefficientRgSourceTaylorReadout
      (fun A : CoefficientRgFiniteSource E' =>
        coefficientRgFirstStepSourceField bulk p A k α (fun i => x i + t))
      (fun i => ⟨e' i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) =
    infraredFermiPhase p (fun i => (α i).1) (fun _ => t) *
      coefficientRgSourceTaylorReadout
        (fun A : CoefficientRgFiniteSource E =>
          coefficientRgFirstStepSourceField bulk p A k α x) f
  exact hread'

/-- The physical first-integration endpoint keeps its simultaneous source and field translation
law without a positive-radius marked estimate. The finite-source Taylor coefficients are moved by
the intrinsic coordinate equivalence above; the outer-to-native correction then preserves the
open-field character by its ordered contraction identity. -/
theorem physicalNativeUVBulkSource_translate_intrinsic
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ)) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (e : SourceWord) (t : ℤ × ℤ) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    let U : SourceWord → Raw := fun w₀ => match w₀ with
      | [] => V.value
      | f :: fs => firstStepOrderedSourceEndpoint w O.shell.p (f, fs)
    let shift (f : CoefficientRgEdge) := (f.1 + selectedPatchFourierCoord t, f.2)
    SourceRGRawTranslates O.shell.p t (physicalNativeUVBulkSource O U (e.map shift))
      (physicalNativeUVBulkSource O U e) := by
  intro w U shift
  apply physicalNativeUVBulkSource_translate_of_children
  intro u
  cases u with
  | nil =>
    intro n α x
    exact V.translate n α x t
  | cons f fs =>
    intro n α x
    let l := f :: fs
    let l' := l.map shift
    have he : l'.get = (shift ∘ l.get) ∘
        Fin.cast (List.length_map (as := l) shift) := by
      funext j
      simp only [l', Function.comp_apply, List.get_eq_getElem, List.getElem_map]
      rfl
    have hreadCast (F₀ : (E : Finset CoefficientRgEdge) →
        CoefficientRgFiniteSource E → ℂ) {n₀ m₀ : ℕ}
        (h₀ : n₀ = m₀) (v₀ : Fin n₀ → CoefficientRgEdge) :
        coefficientRgSourceTupleReadout F₀ (v₀ ∘ Fin.cast h₀.symm) =
          coefficientRgSourceTupleReadout F₀ v₀ := by
      subst m₀
      rfl
    let G (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :=
      coefficientRgFirstStepSourceField w O.shell.p X n α (fun j => x j + t)
    change coefficientRgSourceTupleReadout G l'.get =
      coefficientRgSourceTupleReadout
        (fun E X => coefficientRgFirstStepSourceField w O.shell.p X n α x) l.get * _
    rw [he, hreadCast G (List.length_map (as := l) shift).symm]
    have hflip : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
      ext <;> simp [selectedPatchFourierCoord]
    have hread := movingFirstStepSourceTupleReadout_translate_intrinsic Q K L M sites y
      O.shell.p n α x l.get (selectedPatchFourierCoord t)
    have hphase : infraredFermiPhase O.shell.p (fun i => (α i).1)
        (fun _ : Fin n => t) = renormalizedLatticeCharacter (jetWordMomentum O.shell.p α) t := by
      rw [show (fun _ : Fin n => t) = (fun _ => (0 : ℤ × ℤ) + t) by simp,
        infraredFermiPhase_translate]
      simp [infraredFermiPhase, rgIntegerDisplacement, sourceMomentumDot, jetWordMomentum,
        renormalizedLatticeCharacter]
    have hread' : coefficientRgSourceTupleReadout G
        (fun i => ((l.get i).1 + selectedPatchFourierCoord t, (l.get i).2)) =
        renormalizedLatticeCharacter (jetWordMomentum O.shell.p α) t *
          coefficientRgSourceTupleReadout
            (fun E X => coefficientRgFirstStepSourceField w O.shell.p X n α x) l.get := by
      simpa [hflip, G, w, hphase, mul_comm] using hread
    have harg : (shift ∘ l.get) =
        (fun i => ((l.get i).1 + selectedPatchFourierCoord t, (l.get i).2)) := by
      funext i
      rfl
    rw [harg]
    calc
      _ = renormalizedLatticeCharacter (jetWordMomentum O.shell.p α) t *
          coefficientRgSourceTupleReadout
            (fun E X => coefficientRgFirstStepSourceField w O.shell.p X n α x) l.get := hread'
      _ = coefficientRgSourceTupleReadout
          (fun E X => coefficientRgFirstStepSourceField w O.shell.p X n α x) l.get *
          renormalizedLatticeCharacter (jetWordMomentum O.shell.p α) t := mul_comm _ _

/-- The selected corrected source inherits the simultaneous source and field translation law
from its physical outer-to-native construction, with no positive-radius marker premise. -/
theorem packet8NativeCorrectedSource_translate_intrinsic
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (e : SourceWord)
    (n : ℕ) (α : Fin n → JetLeg) (z : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    T.correctedSource (e.map (fun f => (f.1 + selectedPatchFourierCoord t, f.2)))
        n α (fun i => z i + t) =
      T.correctedSource e n α z *
        renormalizedLatticeCharacter (jetWordMomentum T.outer.shell.p α) t := by
  let Q := T.split
  let K := T.packetOne.K T.weight
  let L := T.packetOne.packingSize
  let M := T.packetOne.packing T.weight
  let O := T.outer
  have h := physicalNativeUVBulkSource_translate_intrinsic Q K L M T.sites T.parameter O
    T.outerInput e t
  change (physicalNativeUVBulkSource O (fun
      | [] => T.outerInput.value
      | f :: fs => firstStepOrderedSourceEndpoint T.bulk O.shell.p (f, fs))
      (e.map (fun f => (f.1 + selectedPatchFourierCoord t, f.2))) n α
        (fun i => z i + t)) = _
  convert h n α z using 1 <;> rfl

/-- The corrected source's positive Taylor field has the raw simultaneous translation law. Each
ordered source tuple is reindexed by the source-coordinate equivalence; its external fermion word
keeps the same unit Fermi character. -/
theorem packet8NativeSourceField_translate_intrinsic
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {E : Finset CoefficientRgEdge}
    (t : ℤ × ℤ) (A : CoefficientRgFiniteSource E) :
    let E' := E.map (movingSourceEdgeShift (selectedPatchFourierCoord t)).toEmbedding
    let b : E ≃ E' := {
      toFun := fun e => ⟨movingSourceEdgeShift (selectedPatchFourierCoord t) e.1, by
        rw [show E' = E.map (movingSourceEdgeShift (selectedPatchFourierCoord t)).toEmbedding by rfl]
        exact Finset.mem_map.mpr ⟨e.1, e.2, rfl⟩⟩
      invFun := fun e => ⟨(movingSourceEdgeShift (selectedPatchFourierCoord t)).symm e.1, by
        have hm : e.1 ∈ E.map (movingSourceEdgeShift (selectedPatchFourierCoord t)).toEmbedding := by
          simpa only [E'] using e.2
        rw [Finset.mem_map] at hm
        obtain ⟨v, hv, he⟩ := hm
        have he' : movingSourceEdgeShift (selectedPatchFourierCoord t) v = e.1 := by simpa using he
        have he'' : (movingSourceEdgeShift (selectedPatchFourierCoord t)).symm e.1 = v := by
          rw [← he']
          exact Equiv.symm_apply_apply _ _
        rw [he'']
        exact hv⟩
      left_inv := fun e => Subtype.ext ((movingSourceEdgeShift (selectedPatchFourierCoord t)).symm_apply_apply e.1)
      right_inv := fun e => Subtype.ext ((movingSourceEdgeShift (selectedPatchFourierCoord t)).apply_symm_apply e.1) }
    let A' : CoefficientRgFiniteSource E' := fun e => A (b.symm e)
    SourceRGRawTranslates T.native.shell.p t (T.sourceField (E := E') A')
      (T.sourceField (E := E) A) := by
  classical
  dsimp only
  let shift := movingSourceEdgeShift (selectedPatchFourierCoord t)
  let E' := E.map shift.toEmbedding
  let b : E ≃ E' := {
    toFun := fun e => ⟨shift e.1, by
      rw [show E' = E.map shift.toEmbedding by rfl]
      exact Finset.mem_map.mpr ⟨e.1, e.2, rfl⟩⟩
    invFun := fun e => ⟨shift.symm e.1, by
      have hm : e.1 ∈ E.map shift.toEmbedding := by simpa only [E'] using e.2
      rw [Finset.mem_map] at hm
      obtain ⟨v, hv, he⟩ := hm
      have he' : shift v = e.1 := by simpa using he
      have he'' : shift.symm e.1 = v := by
        rw [← he']
        exact Equiv.symm_apply_apply _ _
      rw [he'']
      exact hv⟩
    left_inv := fun e => Subtype.ext (shift.symm_apply_apply e.1)
    right_inv := fun e => Subtype.ext (shift.apply_symm_apply e.1) }
  let A' : CoefficientRgFiniteSource E' := fun e => A (b.symm e)
  intro n α z
  have hcoeff (m : ℕ) (e : Fin (m + 1) → E) :
      T.correctedSource (List.ofFn fun i => (b (e i)).val) n α (fun i => z i + t) *
          ∏ i, A' (b (e i)) =
        (T.correctedSource (List.ofFn fun i => (e i).val) n α z *
          ∏ i, A (e i)) *
          renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p α) t := by
    have hlist : List.ofFn (fun i => (b (e i)).val) =
        (List.ofFn fun i => (e i).val).map shift := by
      simp only [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      rfl
    have hsource := packet8NativeCorrectedSource_translate_intrinsic T
      (List.ofFn fun i => (e i).val) n α z t
    have hsourceMap :
        T.correctedSource ((List.ofFn fun i => (e i).val).map shift) n α
            (fun i => z i + t) =
          T.correctedSource (List.ofFn fun i => (e i).val) n α z *
            renormalizedLatticeCharacter (jetWordMomentum T.outer.shell.p α) t := by
      have hmap :
          (List.ofFn fun i => (e i).val).map shift =
            (List.ofFn fun i => (e i).val).map
              (fun f => (f.1 + selectedPatchFourierCoord t, f.2)) := by
        apply List.map_congr_left
        intro f hf
        exact movingSourceEdgeShift_apply (selectedPatchFourierCoord t) f
      rw [hmap]
      exact hsource
    have hsource' :
        T.correctedSource (List.ofFn fun i => (b (e i)).val) n α (fun i => z i + t) =
          T.correctedSource (List.ofFn fun i => (e i).val) n α z *
            renormalizedLatticeCharacter (jetWordMomentum T.outer.shell.p α) t := by
      rw [hlist]
      exact hsourceMap
    have hp : T.native.shell.p = T.outer.shell.p := by rfl
    rw [← hp] at hsource'
    rw [hsource']
    have hAprod : (∏ i, A' (b (e i))) = ∏ i, A (e i) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [A', b]
    rw [hAprod]
    ring
  have hsum (m : ℕ) :
      coefficientRgSourceTaylorSum (m + 1)
          (fun e => T.correctedSource (List.ofFn fun i => (e i).val) n α (fun i => z i + t)) A' =
        coefficientRgSourceTaylorSum (m + 1)
          (fun e => T.correctedSource (List.ofFn fun i => (e i).val) n α z) A *
          renormalizedLatticeCharacter (jetWordMomentum T.native.shell.p α) t := by
    unfold coefficientRgSourceTaylorSum
    rw [← (Equiv.piCongrRight fun _ => b).sum_comp]
    simp only [Function.comp_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    have he := hcoeff m e
    simpa [mul_assoc] using he
  simp only [Packet8NativeTrajectoryAt.sourceField]
  rw [tsum_congr hsum]
  rw [tsum_mul_right]

/-- The zero-fermion shell action is invariant whenever its raw source fields obey the simultaneous
translation law. This is the scalar consequence of the source-only contraction identity. -/
theorem packet8NativeShellSource_translate_of_sourceField
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) {E E' : Finset CoefficientRgEdge}
    (t : ℤ × ℤ) (A : CoefficientRgFiniteSource E) (A' : CoefficientRgFiniteSource E')
    (hfield : SourceRGRawTranslates T.native.shell.p t
      (T.sourceField (E := E') A') (T.sourceField (E := E) A)) (j : ℕ) :
    T.shellSource (E := E') j A' = T.shellSource (E := E) j A := by
  change sourceRGSourceOnlyScaleTerm T.native T.shells T.prescription T.compensated
      (fun A => T.sourceField (E := E') A) j A' =
    sourceRGSourceOnlyScaleTerm T.native T.shells T.prescription T.compensated
      (fun A => T.sourceField (E := E) A) j A
  exact sourceRGSourceOnlyScaleTerm_translate T.native T.shells T.prescription T.compensated
    (fun A => T.sourceField (E := E) A) (fun A => T.sourceField (E := E') A)
    t A A' hfield j

/-- The corrected native shell pair is invariant under a simultaneous shift of its two source
edges. This is the quadratic, zero-fermion consequence of the intrinsic source translation law;
it is the coefficient covariance needed to turn the sampled Taylor pairing into a lattice
multiplier test. -/
theorem packet8NativeShellPair_translate_intrinsic
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hAnalytic : ∀ E j, AnalyticAt ℂ (T.shellSource (E := E) j) 0) (j : ℕ)
    (e : Fin 2 → CoefficientRgEdge) (t : ℤ × ℤ) :
    T.shellPair j (fun i => ((e i).1 + selectedPatchFourierCoord t, (e i).2)) =
      T.shellPair j e := by
  classical
  let shift := movingSourceEdgeShift (selectedPatchFourierCoord t)
  let E := coefficientRgSourceTupleSupport e
  let shifted := fun i => shift (e i)
  let E' := E.map shift.toEmbedding
  let b : E ≃ E' := {
    toFun := fun a => ⟨shift a.1, by
      rw [show E' = E.map shift.toEmbedding by rfl]
      exact Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
    invFun := fun a => ⟨shift.symm a.1, by
      have hm : a.1 ∈ E.map shift.toEmbedding := by simpa only [E'] using a.2
      rw [Finset.mem_map] at hm
      obtain ⟨v, hv, he⟩ := hm
      have he' : shift v = a.1 := by simpa using he
      have he'' : shift.symm a.1 = v := by
        rw [← he']
        exact Equiv.symm_apply_apply _ _
      rw [he'']
      exact hv⟩
    left_inv := fun a => Subtype.ext (shift.symm_apply_apply a.1)
    right_inv := fun a => Subtype.ext (shift.apply_symm_apply a.1) }
  let L : CoefficientRgFiniteSource E ≃L[ℂ] CoefficientRgFiniteSource E' :=
    ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : E' => ℂ) b
  let eE : Fin 2 → E := fun i => ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  let eE' : Fin 2 → E' := fun i => b (eE i)
  have hLA (A : CoefficientRgFiniteSource E) : L A = fun a => A (b.symm a) := by
    funext a
    simp [L, ContinuousLinearEquiv.piCongrLeft, Equiv.piCongrLeft_apply]
  have hG : (fun A => T.shellSource (E := E') j (L A)) =
      (fun A => (1 : ℂ) * T.shellSource (E := E) j A) := by
    funext A
    simpa using packet8NativeShellSource_translate_of_sourceField T t A (L A)
      (by rw [hLA]; exact packet8NativeSourceField_translate_intrinsic T t A)
      j
  have hL : ∀ i, L (Pi.single (eE i) 1) = Pi.single (eE' i) 1 := by
    intro i
    rw [hLA]
    have hs : ∀ a : E', (Pi.single (eE i) (1 : ℂ) : CoefficientRgFiniteSource E)
        (b.symm a) = (Pi.single (b (eE i)) (1 : ℂ) : CoefficientRgFiniteSource E') a := by
      intro a
      by_cases ha : a = b (eE i)
      · subst a
        simp
      · have hne : b.symm a ≠ eE i := by
          intro h
          apply ha
          calc
            a = b (b.symm a) := by simp
            _ = b (eE i) := by rw [h]
        simp [Pi.single_eq_of_ne, ha, hne]
    funext a
    exact hs a
  let G : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ :=
    fun E A => T.shellSource (E := E) j A
  have hread := coefficientRgSourceTaylorReadout_eq_of_sourceEquiv L 1
    (G E) (G E') hG eE eE' hL
  have heE'val : (fun i => (eE' i).1) = fun i => shift (e i) := by
    funext i
    rfl
  have hpair : coefficientRgSourceTupleReadout G (fun i => (eE' i).1) =
      coefficientRgSourceTupleReadout G e := by
    have hNew := T.signedScalarReadout_eq_taylorReadout j (hAnalytic E' j) eE'
    have hOld := T.signedScalarReadout_eq_taylorReadout j (hAnalytic E j) eE
    have hNew' : coefficientRgSourceTupleReadout G shifted =
        coefficientRgSourceTaylorReadout (G E') eE' := by
      simpa [Packet8NativeTrajectoryAt.signedScalarReadout, G, shifted,
        Function.comp_def, heE'val] using hNew
    have hOld' : coefficientRgSourceTupleReadout G e =
        coefficientRgSourceTaylorReadout (G E) eE := by
      simpa [Packet8NativeTrajectoryAt.signedScalarReadout, G, eE,
        Function.comp_def] using hOld
    calc
      coefficientRgSourceTupleReadout G (fun i => (eE' i).1) =
          coefficientRgSourceTupleReadout G shifted := by
            congr 1
      _ = coefficientRgSourceTaylorReadout (G E') eE' := hNew'
      _ = coefficientRgSourceTaylorReadout (G E) eE := by simpa [G] using hread
      _ = coefficientRgSourceTupleReadout G e := hOld'.symm
  change 2 * coefficientRgSourceTupleReadout G
      (fun i => ((e i).1 + selectedPatchFourierCoord t, (e i).2)) =
    2 * coefficientRgSourceTupleReadout G e
  simpa [G, Packet8NativeTrajectoryAt.shellPair, hpair, heE'val]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

end
