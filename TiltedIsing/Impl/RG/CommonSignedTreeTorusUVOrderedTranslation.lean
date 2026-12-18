-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalNativeEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalOrderedInitial
public import TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import all TiltedIsing.Impl.RG.CoefficientRgSourceInitialTranslation
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! # Translating a complete ordered endpoint through the physical correction -/

public section
namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Filter
open scoped ENNReal NNReal

private theorem subword_map {r : ℕ} (f : CoefficientRgEdge → CoefficientRgEdge)
    (e : SourceWord) (owner : Fin e.length → Fin r) (i : Fin r) :
    subword (e.map f) (fun j => owner (Fin.cast (List.length_map (as := e) f) j)) i =
      (subword e owner i).map f := by
  unfold subword
  rw [List.map_filterMap]
  have hlist :
      (List.ofFn fun j : Fin (e.map f).length =>
        (owner (Fin.cast (List.length_map (as := e) f) j), (e.map f).get j)) =
      (List.ofFn fun j : Fin e.length => (owner j, e.get j)).map
        (fun z => (z.1, f z.2)) := by
    rw [List.map_ofFn]
    refine (List.ofFn_congr (List.length_map (as := e) f) _).trans ?_
    congr 1
    funext j
    simp only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self, List.get_eq_getElem, List.getElem_map]
    rfl
  rw [hlist, List.filterMap_map]
  apply congrArg (fun a => List.filterMap a (List.ofFn fun j : Fin e.length => (owner j, e.get j)))
  funext z
  by_cases hz : z.1 = i <;> simp [hz]

private theorem allocate_map {r : ℕ} (f : CoefficientRgEdge → CoefficientRgEdge)
    (e : SourceWord) (U : SourceWord → Raw) (row : (Fin r → Raw) → ℂ) :
    allocate (e.map f) U row = allocate e (U ∘ List.map f) row := by
  unfold allocate
  rw (occs := .pos [1]) [List.length_map]
  congr 1
  let E : (Fin e.length → Fin r) ≃ (Fin (e.map f).length → Fin r) :=
    Equiv.arrowCongr (finCongr (List.length_map (as := e) f).symm) (Equiv.refl _)
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro owner _
  have h (i) : subword (e.map f) (E owner) i = (subword e owner i).map f :=
    subword_map f e owner i
  simp only [h, List.length_map, Function.comp_apply]

/-- A relabelling commutes with the full signed source allocation of
the ordered Gaussian field contraction, including the carry, the
contracted self term and every branching order. -/
theorem orderedField_map {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (U : SourceWord → Raw)
    (f : CoefficientRgEdge → CoefficientRgEdge) (e : SourceWord) :
    orderedField g U (e.map f) = orderedField g (U ∘ List.map f) e := by
  funext n a x
  simp only [orderedField, allocate_map, Function.comp_apply]

/-- If the two ordered input families are related by the full Fermi
character, so are the corrected output families. The propagator
cancels the phases on the contracted occurrences. No spatial norm
or series rearrangement is used in the signed identity. -/
theorem orderedField_translates_of_children {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) {U' U : SourceWord → Raw}
    (t : Pt) (hU : ∀ e, SourceRGRawTranslates p t (U' e) (U e)) (e : SourceWord) :
    SourceRGRawTranslates p t (orderedField g U' e) (orderedField g U e) := by
  intro n a x
  let c := renormalizedLatticeCharacter (jetWordMomentum p a) t
  have hs (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction g 1 d.datum (fun _ => U' e) n a (fun j => x j + t) =
        sourceRGRawColorContraction g 1 d.datum (fun _ => U e) n a x * c :=
    sourceRGRawColorContraction_translate g t d.datum (fun _ => hU e) n a x
  have hb (k : ℕ) (d : JetKernelOneStepColorDatum (k + 2)) :
      allocate e U' (fun K => sourceRGRawColorContraction g (k + 2) d K n a (fun j => x j + t)) =
        allocate e U (fun K => sourceRGRawColorContraction g (k + 2) d K n a x) * c := by
    unfold allocate
    simp_rw [sourceRGRawColorContraction_translate g t d
      (fun i => hU (subword e _ i)) n a x]
    simp only [← mul_assoc, ← Finset.sum_mul, c]
  unfold orderedField
  simp_rw [hU e n a x, hs, hb, ← mul_assoc, tsum_mul_right]
  ring

/-- For the physical outer-to-native correction a simultaneous
translation of all sources and fields carries exactly the outgoing
word character, provided by the incoming ordered coefficients. -/
theorem physicalNativeUVBulkSource_translate_of_children
    (O : AdaptedInfraredCutoffData) (U : SourceWord → Raw) (t : Pt)
    (f : CoefficientRgEdge → CoefficientRgEdge)
    (hU : ∀ e, SourceRGRawTranslates O.shell.p t (U (e.map f)) (U e)) (e : SourceWord) :
    SourceRGRawTranslates O.shell.p t (physicalNativeUVBulkSource O U (e.map f))
      (physicalNativeUVBulkSource O U e) := by
  unfold physicalNativeUVBulkSource
  rw [orderedField_map]
  exact orderedField_translates_of_children _ t hU e

private theorem sourceTupleReadout_cast (F : (E : Finset CoefficientRgEdge) → CoefficientRgFiniteSource E → ℂ)
    {n m : ℕ} (h : n = m) (v : Fin n → CoefficientRgEdge) :
    coefficientRgSourceTupleReadout F (v ∘ Fin.cast h.symm) = coefficientRgSourceTupleReadout F v := by
  subst m
  rfl

private theorem sourceTupleReadout_translate_signed
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hnorm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites y) a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → Pt)
    {n : ℕ} (e : Fin n → CoefficientRgEdge) (d : HexCoord) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    let t := selectedPatchFourierCoord d
    coefficientRgSourceTupleReadout
      (fun E A => coefficientRgFirstStepSourceField w p (F := E) A k α (fun i => x i + t))
        (fun i => ((e i).1 + d, (e i).2)) =
    coefficientRgSourceTupleReadout (fun E A => coefficientRgFirstStepSourceField w p (F := E) A k α x) e *
      renormalizedLatticeCharacter (jetWordMomentum p α) t := by
  intro w t
  let e' := movingSourceEdgeShift d ∘ e
  let E := coefficientRgSourceTupleSupport e
  let E' := coefficientRgSourceTupleSupport e'
  have hE : E' = E.map (movingSourceEdgeShift d).toEmbedding := by
    dsimp only [E, E', e', coefficientRgSourceTupleSupport]
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  let b := initialSourceShift d hE
  let A := initialSourceShiftField b
  let G (X : CoefficientRgFiniteSource E) := coefficientRgFirstStepSourceField w p X k α x
  let G' (X : CoefficientRgFiniteSource E') :=
    coefficientRgFirstStepSourceField w p X k α (fun i => x i + t)
  let phase := infraredFermiPhase p (fun i => (α i).1) (fun _ : Fin k => t)
  let f (i : Fin n) : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg : G' ∘ A = fun X => phase • G X := by
    funext X
    exact initialSourceShift_field w d
      (fun S hS m => movingFirstStepBulkKernel_translate Q K L M sites y d S hS m)
      p k α x hE X
  obtain ⟨P, r, hP⟩ := coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    w a c ρ hρ hnorm p E' k α (fun i => x i + t)
  obtain ⟨P₀, r₀, hP₀⟩ := coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    w a c ρ hρ hnorm p E k α x
  have hA (i : Fin n) : A (Pi.single (f i) 1) = Pi.single (b (f i)) 1 := by
    funext j
    change (Pi.single (f i) 1 : CoefficientRgFiniteSource E) (b.symm j) = _
    by_cases hj : j = b (f i)
    · subst j
      simp
    · have hn : b.symm j ≠ f i := fun h => hj (b.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne, hn, hj]
  have ht := coefficientRgSourceTaylorReadout_eq_of_extension A Metric.isOpen_eball
    (Metric.mem_eball_self hP.r_pos) hP.analyticOnNhd.contDiffOn_of_completeSpace
    (Eventually.of_forall (fun X => congrFun hg.symm X)) f (fun i => b (f i)) hA
  have hphase : phase = renormalizedLatticeCharacter (jetWordMomentum p α) t := by
    dsimp only [phase]
    rw [show (fun _ : Fin k => t) = (fun _ => (0 : Pt) + t) by simp, infraredFermiPhase_translate]
    simp [infraredFermiPhase, rgIntegerDisplacement, sourceMomentumDot, jetWordMomentum,
      renormalizedLatticeCharacter]
  change coefficientRgSourceTaylorReadout G' (fun i => b (f i)) =
    coefficientRgSourceTaylorReadout G f * _
  rw [← ht, ← hphase]
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_const_smul_apply' hP₀.analyticAt.contDiffAt]
  simp only [smul_apply, smul_eq_mul]
  ring

/-- The actual compensated first-integration input and its cutoff
correction transform by the same outgoing Fermi character. The
translation applies to the whole ordered source word, so its unit
norm can be used when pinning a corrected marked child. -/
theorem physicalNativeUVBulkSource_translate_of_markedNorm
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (O : AdaptedInfraredCutoffData) (V : JetKernel O.shell.p)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hnorm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites y) a c ρ < ⊤)
    (e : SourceWord) (t : Pt) :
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
    have he : l'.get = (shift ∘ l.get) ∘ Fin.cast (List.length_map (as := l) shift) := by
      funext j
      simp only [l', Function.comp_apply, List.get_eq_getElem, List.getElem_map]
      rfl
    let G (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :=
      coefficientRgFirstStepSourceField w O.shell.p X n α (fun j => x j + t)
    change coefficientRgSourceTupleReadout G l'.get =
      coefficientRgSourceTupleReadout
        (fun E X => coefficientRgFirstStepSourceField w O.shell.p (F := E) X n α x) l.get * _
    rw [he, sourceTupleReadout_cast G (List.length_map (as := l) shift).symm]
    have hflip : selectedPatchFourierCoord (selectedPatchFourierCoord t) = t := by
      ext <;> simp [selectedPatchFourierCoord]
    rw [show shift ∘ l.get = (fun j => ((l.get j).1 + selectedPatchFourierCoord t, (l.get j).2)) from rfl]
    simpa only [hflip, G, w] using sourceTupleReadout_translate_signed Q K L M sites y a c ρ hρ hnorm
      O.shell.p n α x l.get (selectedPatchFourierCoord t)

end TiltedIsing.Impl.RG.Packet3

