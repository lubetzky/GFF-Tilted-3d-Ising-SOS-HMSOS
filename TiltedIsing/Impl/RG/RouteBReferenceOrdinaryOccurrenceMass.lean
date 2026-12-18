-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShape
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAllocatedTransfer
public import TiltedIsing.Impl.Reference.PlaneRoutedLattice
import TiltedIsing.Impl.Reference.PlaneTransfer
import TiltedIsing.Impl.Reference.PlaneUntrimmedWick
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily

/-! # Signed total mass of an ordered ordinary occurrence -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

private theorem ordinaryHistoryRow_mass_eq_of_relabel
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q t : ℕ} {f : Fin (r+1) → ℕ}
    (A B : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick pick' : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (hb : ∀ l, (pick (.inl l)).1 = A.blackVertex l)
    (hw : ∀ l, (pick (.inr (.inl l))).1 = A.whiteVertex l)
    (χ ψ χ' ψ' : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0) (V : ∀ i, VM (f i) 0)
    [∀ i, IsFiniteMeasure (V i).variation] (c a : ℂ)
    (hSign : ∀ P : PlacedBlocks f (fun _ => 0),
      B.wickSign * planeConnectedWickSum D g j B pick' χ' ψ' dirs P =
        a * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P))
    (hBase : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume)))
    (hRelabel : ∀ H : JetKernelOneStepWickHistories B.blackVertex B.whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j B pick' χ' ψ' dirs H.1.val H.2.val
          (nativePositionHistoryPlacement B pick' H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume))) :
    planeHistoryRowSum D g j B pick' 0 χ' ψ' dirs (noSource r) anchor V c Set.univ =
      (c * a) * planeHistoryRowSum D g j A pick 0 χ ψ dirs (noSource r) anchor V 1 Set.univ := by
  let s : Fin t ⊕ Fin 0 → ReferenceSamplingPlane := 0
  have hs : ∑ k, s k = 0 := by simp [s]
  have hTest : planeRetainedTest (packet7C3Parameters D) (planeHalf_pos D) s = fun _ => 1 := by
    funext x
    simp [planeRetainedTest, s, planeLinePairing]
  have hSorted' := planeHistoryRowSum_fourier_readout_transfer (f := f) D g j hz B pick' 0
    χ' ψ' dirs (noSource r) anchor V c (fun H => by simpa only [one_mul] using (hRelabel H).const_mul c)
    s hs A pick hb hw χ ψ dirs s hs a hSign (fun _ => by simp only [hTest])
  have hBase' := planeHistoryRowSum_fourier_readout_of_integrable (f := f) D g j hz A pick 0
    hb hw χ ψ dirs (noSource r) anchor V 1 (fun H => by simpa only [one_mul] using hBase H) s hs
  letI (ν : VM t 0) : IsFiniteMeasure ν.variation := complexMeasure_isFiniteMeasure_variation ν
  simp only [hTest, VectorMeasure.integral_const, ContinuousLinearMap.mul_apply', one_mul] at hSorted' hBase'
  rwa [← hBase'] at hSorted'

private theorem ordinaryOccurrence_eq_historyRow
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord)
    (K : NativePositionRetainedSubset (fun i => (p i).1.val) (fun i => Prod.fst ∘ (p i).2))
    (π : Equiv.Perm (Fin K.degree)) (U : SelectedPlaneWords) :
    let d := finiteWindowRetainedShape (fun i => (p i).1.property.1)
      (fun i => (p i).1.property.2) (fun i => (p i).2) K
      (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (r+1)))
      (finiteWindowAllocationSlots_strictMono _) π
    let anchor : Fin K.degree ⊕ Fin 0 := .inl ⟨0,K.degree_pos⟩
    selectedPlaneOccurrenceRow d D g j U Fin.elim0 anchor =
      planeHistoryRowSum D g j (selectedPlaneOccurrenceFamily d) d.pick 0
        (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
        (fun i => selectedPlaneDirections ∘ (p i).2) (noSource r) anchor
        (fun i => U (p i).1.val 0 (p i).2 Fin.elim0) (selectedPlaneOccurrenceFactor d) := by
  intro d anchor
  unfold selectedPlaneOccurrenceRow
  have hKeep : (⇑d.sourceSlots : Fin 0 → Σ i : Fin (r+1), Fin 0) = noSource r :=
    funext fun i => Fin.elim0 i
  have hChild : (fun i => selectedPlaneVertexInput d U Fin.elim0 i) =
      fun i => U (p i).1.val 0 (p i).2 Fin.elim0 := by
    funext i
    change U (p i).1.val 0 (p i).2 _ = U (p i).1.val 0 (p i).2 _
    exact congrArg (U (p i).1.val 0 (p i).2) (Subsingleton.elim _ _)
  rw [hKeep, hChild]
  rfl

private theorem ordinaryHistoryRow_map_eq_of_relabel
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q t : ℕ} {f : Fin (r+1) → ℕ}
    (A B : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick pick' : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ χ' ψ' : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (anchor : Fin t ⊕ Fin 0) (V : ∀ i, VM (f i) 0)
    [∀ i, IsFiniteMeasure (V i).variation] (c a : ℂ)
    (out : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ((Fin t ⊕ Fin 0) → ℝ × ℝ))
    (hOut : Measurable out)
    (hPlaced : ∀ P : PlacedBlocks f (fun _ => 0),
      referenceUV_reanchor anchor (placedRetained pick' (noSource r) P) =
        out (referenceUV_reanchor anchor (placedRetained pick (noSource r) P)))
    (hSign : ∀ P : PlacedBlocks f (fun _ => 0),
      B.wickSign * planeConnectedWickSum D g j B pick' χ' ψ' dirs P =
        a * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P))
    (hBase : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume)))
    (hRelabel : ∀ H : JetKernelOneStepWickHistories B.blackVertex B.whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j B pick' χ' ψ' dirs H.1.val H.2.val
          (nativePositionHistoryPlacement B pick' H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume))) :
    planeHistoryRowSum D g j B pick' 0 χ' ψ' dirs (noSource r) anchor V c =
      a • (planeHistoryRowSum D g j A pick 0 χ ψ dirs (noSource r) anchor V c).map out := by
  ext E hE
  let test := E.indicator (fun _ => (1 : ℂ))
  let test' := (out ⁻¹' E).indicator (fun _ => a)
  have hTest : Measurable test := measurable_const.indicator hE
  have hTest' : Measurable test' := measurable_const.indicator (hOut hE)
  have hTestNorm (x) : ‖test x‖ ≤ 1 := by
    by_cases hx : x ∈ E <;> simp [test, hx]
  have hTestNorm' (x) : ‖test' x‖ ≤ ‖a‖ := by
    by_cases hx : x ∈ out ⁻¹' E <;> simp [test', hx]
  have hEq (x) : test' x = test (out x) * a := by
    by_cases hx : out x ∈ E <;> simp [test, test', hx]
  have h₁ := planeHistoryRowSum_readout_of_integrable D g j hz B pick' 0
    χ' ψ' dirs (noSource r) anchor V c
    (fun H => by simpa only [one_mul] using (hRelabel H).const_mul c)
    test hTest 1 hTestNorm
  have h₂ := planeHistoryRowSum_readout_of_integrable D g j hz A pick 0
    χ ψ dirs (noSource r) anchor V c
    (fun H => by simpa only [one_mul] using (hBase H).const_mul c)
    test' hTest' ‖a‖ hTestNorm'
  letI (ν : VM t 0) : IsFiniteMeasure ν.variation := complexMeasure_isFiniteMeasure_variation ν
  rw [smul_apply, VectorMeasure.map_apply _ hOut hE]
  rw [show test = E.indicator (fun _ => (1 : ℂ)) from rfl,
    VectorMeasure.integral_indicator_const _ hE, ContinuousLinearMap.mul_apply', one_mul] at h₁
  rw [show test' = (out ⁻¹' E).indicator (fun _ => a) from rfl,
    VectorMeasure.integral_indicator_const _ (hOut hE), ContinuousLinearMap.mul_apply'] at h₂
  rw [h₁, smul_eq_mul, h₂]
  apply VectorMeasure.integral_congr_ae
  apply ae_of_all
  intro y
  apply integral_congr_ae
  apply ae_of_all
  intro Z
  let P := nativePositionVertexPlacement (0 : Fin (r+1)) y Z
  change test (referenceUV_reanchor anchor (placedRetained pick' (noSource r) P)) *
    (1 * (c * (B.wickSign * planeConnectedWickSum D g j B pick' χ' ψ' dirs P))) =
    test' (referenceUV_reanchor anchor (placedRetained pick (noSource r) P)) *
    (1 * (c * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P)))
  rw [hPlaced P, hSign P, hEq]
  ring

/-- At zero transfer, each ordered occurrence reads the grouped cut's mass
with its retained permutation sign and reciprocal exterior factorial. -/
theorem packet9RouteB_ordinaryOccurrence_mass_eq_cut
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord)
    (K : NativePositionRetainedSubset (fun i => (p i).1.val) (fun i => Prod.fst ∘ (p i).2))
    (U : SelectedPlaneWords) :
    let f (i : Fin (r+1)) := (p i).1.val
    let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ (p i).2
    let V (i : Fin (r+1)) := U (f i) 0 (p i).2 Fin.elim0
    let anchor : Fin K.degree ⊕ Fin 0 := .inl ⟨0,K.degree_pos⟩
    let χ (i : Fin K.pairs) := ((p (K.pick (.inl i)).1).2 (K.pick (.inl i)).2).1.1
    let ψ (i : Fin K.pairs) := ((p (K.pick (.inr (.inl i))).1).2 (K.pick (.inr (.inl i))).2).1.1
    let d (π : Equiv.Perm (Fin K.degree)) := finiteWindowRetainedShape
      (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2) K
      (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (r+1)))
      (finiteWindowAllocationSlots_strictMono _) π
    ∀ π, (∀ i, IsFiniteMeasure (V i).variation) →
    (∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j K.occurrences K.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    (∀ H : JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily (d π)).blackVertex
        (selectedPlaneOccurrenceFamily (d π)).whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily (d π)) (d π).pick
          (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily (d π)) (d π).pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    selectedPlaneOccurrenceRow (d π) D g j U Fin.elim0 anchor Set.univ =
      ((π.sign : ℂ) / (K.degree.factorial : ℂ)) *
        K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) V
          (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ Set.univ := by
  classical
  intro f dirs V anchor χ ψ d π hV hBase hSorted
  letI (i : Fin (r+1)) := hV i
  let F : GaussianOccurrenceFamily (Fin (r+1)) (K.pairs + K.pairs + K.degree) :=
    selectedPlaneOccurrenceFamily (d π)
  let b := (finiteWindowRetainedCutPerms K).1
  let w := (finiteWindowRetainedCutPerms K).2
  let c : ℂ := selectedPlaneOccurrenceFactor (d π)
  have hSign (P : PlacedBlocks f (fun _ => 0)) :
      F.wickSign * planeConnectedWickSum D g j F (d π).pick
        (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs P =
      (π.sign : ℂ) * (K.occurrences.wickSign *
        planeConnectedWickSum D g j K.occurrences K.pick χ ψ dirs P) := by as_aux_lemma =>
    have hF : F = relabelledFamily K.occurrences b w π :=
      finiteWindowRetainedShape_family_eq _ _ _ K _ _ π
    rw [hF]
    exact wickSign_mul_planeConnectedWickSum_relabel D g j K.occurrences K.pick χ ψ dirs P b w π
  have hMass := ordinaryHistoryRow_mass_eq_of_relabel (f := f) D g j hz K.occurrences F
    K.pick (d π).pick K.pick_black_vertex K.pick_white_vertex χ ψ
    (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs anchor V
    c (π.sign : ℂ) hSign hBase hSorted
  have hRow := ordinaryOccurrence_eq_historyRow D g j p K π U
  have hCut : K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) V
      (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ =
      (((r+1).factorial : ℂ)⁻¹) •
        planeHistoryRowSum D g j K.occurrences K.pick 0 χ ψ dirs (noSource r) anchor V 1 :=
    nativePositionOrdinaryCoefficient_eq_historyRowSum D g j K dirs V
  have hFactor : c * (π.sign : ℂ) =
      (π.sign : ℂ) / (K.degree.factorial : ℂ) * (((r+1).factorial : ℂ)⁻¹) := by
    change (((r+1).factorial : ℂ) * (K.degree.factorial : ℂ))⁻¹ * (π.sign : ℂ) = _
    rw [mul_inv_rev, div_eq_mul_inv]
    ring
  calc
    _ = planeHistoryRowSum D g j F (d π).pick 0 (selectedPlaneBlackColour (d π))
        (selectedPlaneWhiteColour (d π)) dirs (noSource r) anchor V c Set.univ :=
      congrArg (fun ν : VM K.degree 0 => ν Set.univ) hRow
    _ = (c * (π.sign : ℂ)) * planeHistoryRowSum D g j K.occurrences K.pick 0
        χ ψ dirs (noSource r) anchor V 1 Set.univ := hMass
    _ = _ := by rw [hCut, smul_apply, smul_eq_mul, hFactor, mul_assoc]

/-- Each ordered occurrence is the signed pushforward of the grouped cut.
The permutation is followed by reanchoring at the first output slot. -/
theorem packet9RouteB_ordinaryOccurrence_eq_reanchored_cut
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r : ℕ} (p : Fin (r+1) → SelectedScalarInputWord)
    (K : NativePositionRetainedSubset (fun i => (p i).1.val) (fun i => Prod.fst ∘ (p i).2))
    (U : SelectedPlaneWords) :
    let f (i : Fin (r+1)) := (p i).1.val
    let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ (p i).2
    let V (i : Fin (r+1)) := U (f i) 0 (p i).2 Fin.elim0
    let anchor : Fin K.degree ⊕ Fin 0 := .inl ⟨0,K.degree_pos⟩
    let χ (i : Fin K.pairs) := ((p (K.pick (.inl i)).1).2 (K.pick (.inl i)).2).1.1
    let ψ (i : Fin K.pairs) := ((p (K.pick (.inr (.inl i))).1).2 (K.pick (.inr (.inl i))).2).1.1
    let d (π : Equiv.Perm (Fin K.degree)) := finiteWindowRetainedShape
      (fun i => (p i).1.property.1) (fun i => (p i).1.property.2) (fun i => (p i).2) K
      (finiteWindowAllocationSlots (Fin.elim0 : Fin 0 → Fin (r+1)))
      (finiteWindowAllocationSlots_strictMono _) π
    ∀ π, (∀ i, IsFiniteMeasure (V i).variation) →
    (∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j K.occurrences K.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    (∀ H : JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily (d π)).blackVertex
        (selectedPlaneOccurrenceFamily (d π)).whiteVertex,
      Integrable (fun y : PlacedBlocks f (fun _ => 0) × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily (d π)) (d π).pick
          (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily (d π)) (d π).pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod
          (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))) →
    selectedPlaneOccurrenceRow (d π) D g j U Fin.elim0 anchor =
      ((π.sign : ℂ) / (K.degree.factorial : ℂ)) •
        (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) V
          (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹).map
          (fun x => referenceUV_reanchor anchor (x ∘ Sum.map π id)) := by
  classical
  intro f dirs V anchor χ ψ d π hV hBase hSorted
  letI (i : Fin (r+1)) := hV i
  let F : GaussianOccurrenceFamily (Fin (r+1)) (K.pairs + K.pairs + K.degree) :=
    selectedPlaneOccurrenceFamily (d π)
  let b := (finiteWindowRetainedCutPerms K).1
  let w := (finiteWindowRetainedCutPerms K).2
  let c : ℂ := selectedPlaneOccurrenceFactor (d π)
  have hSign (P : PlacedBlocks f (fun _ => 0)) :
      F.wickSign * planeConnectedWickSum D g j F (d π).pick
        (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs P =
      (π.sign : ℂ) * (K.occurrences.wickSign *
        planeConnectedWickSum D g j K.occurrences K.pick χ ψ dirs P) := by as_aux_lemma =>
    have hF : F = relabelledFamily K.occurrences b w π :=
      finiteWindowRetainedShape_family_eq _ _ _ K _ _ π
    rw [hF]
    exact wickSign_mul_planeConnectedWickSum_relabel D g j K.occurrences K.pick χ ψ dirs P b w π
  let out (x : Pos K.degree 0) :=
    referenceUV_reanchor anchor (x ∘ Sum.map π id)
  have hOut : Measurable out := by
    apply (referenceUV_reanchor_measurable anchor).comp
    exact Measurable.of_eval fun k => measurable_pi_apply (Sum.map π id k)
  have hPlaced (P : PlacedBlocks f (fun _ => 0)) :
      referenceUV_reanchor anchor (placedRetained (d π).pick (noSource r) P) =
        out (referenceUV_reanchor anchor (placedRetained K.pick (noSource r) P)) := by
    have hPos : placedRetained (d π).pick (noSource r) P =
        placedRetained K.pick (noSource r) P ∘ Sum.map π id := by
      funext k
      cases k with
      | inl l => rfl
      | inr l => exact l.elim0
    rw [hPos]
    funext k
    simp only [out, referenceUV_reanchor, Function.comp_apply]
    abel
  have hPush := ordinaryHistoryRow_map_eq_of_relabel (f := f) D g j hz K.occurrences F
    K.pick (d π).pick χ ψ (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π))
    dirs anchor V c (π.sign : ℂ) out hOut hPlaced hSign hBase hSorted
  have hRow := ordinaryOccurrence_eq_historyRow D g j p K π U
  have hCut : K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) V
      (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ =
      (((r+1).factorial : ℂ)⁻¹) •
        planeHistoryRowSum D g j K.occurrences K.pick 0 χ ψ dirs (noSource r) anchor V 1 :=
    nativePositionOrdinaryCoefficient_eq_historyRowSum D g j K dirs V
  have hFactor : c * (π.sign : ℂ) =
      (π.sign : ℂ) / (K.degree.factorial : ℂ) * (((r+1).factorial : ℂ)⁻¹) := by
    change (((r+1).factorial : ℂ) * (K.degree.factorial : ℂ))⁻¹ * (π.sign : ℂ) = _
    rw [mul_inv_rev, div_eq_mul_inv]
    ring
  have hScaled :
      planeHistoryRowSum D g j K.occurrences K.pick 0 χ ψ dirs (noSource r) anchor V c =
        c • planeHistoryRowSum D g j K.occurrences K.pick 0 χ ψ dirs (noSource r) anchor V 1 := by
    unfold planeHistoryRowSum
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun H _ => nativePositionPlacedHistoryRow_factor ..
  rw [hRow]
  change planeHistoryRowSum D g j F (d π).pick 0 (selectedPlaneBlackColour (d π))
    (selectedPlaneWhiteColour (d π)) dirs (noSource r) anchor V c =
      _ • (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs (noSource r) V
        (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹).map out
  refine hPush.trans ?_
  rw [hScaled, hCut, VectorMeasure.map_smul, VectorMeasure.map_smul,
    smul_smul, smul_smul, mul_comm (π.sign : ℂ) c, hFactor]

/-- The degree-two pairless swap separates the reanchored pushforward from
the coordinate permutation on any atom with a nonzero displacement. -/
theorem packet9RouteB_ordinarySwap_requires_reanchor
    (x : Pos 2 0) (hx : x (.inl 1) ≠ 0) :
    let pin : Slots 2 0 := .inl 0
    let swap (y : Pos 2 0) := y ∘ Sum.map (Equiv.swap (0 : Fin 2) 1) id
    let μ : VM 2 0 := VectorMeasure.dirac x 1
    μ.map (referenceUV_reanchor pin ∘ swap) ≠ μ.map swap := by
  intro pin swap μ h
  let E : Set (Pos 2 0) := {y | y pin = 0}
  have hE : MeasurableSet E := (measurable_pi_apply pin) (measurableSet_singleton 0)
  have hs : Measurable swap :=
    Measurable.of_eval fun k => measurable_pi_apply (Sum.map (Equiv.swap (0 : Fin 2) 1) id k)
  have hr : x ∈ (referenceUV_reanchor pin ∘ swap) ⁻¹' E := by
    change swap x pin - swap x pin = 0
    exact sub_self _
  have hp : x ∉ swap ⁻¹' E := by
    change swap x pin ≠ 0
    simpa [swap, pin] using hx
  have he := congrArg (fun ν : VM 2 0 => ν E) h
  rw [VectorMeasure.map_apply _ ((referenceUV_reanchor_measurable pin).comp hs) hE,
    VectorMeasure.map_apply _ hs hE] at he
  change VectorMeasure.dirac x (1 : ℂ) _ = VectorMeasure.dirac x (1 : ℂ) _ at he
  rw [VectorMeasure.dirac_apply_of_mem (((referenceUV_reanchor_measurable pin).comp hs) hE) hr,
    VectorMeasure.dirac_apply_of_notMem hp] at he
  exact one_ne_zero he

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
