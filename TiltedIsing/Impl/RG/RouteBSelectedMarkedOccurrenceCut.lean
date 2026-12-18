-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowRetainedShape
public import TiltedIsing.Impl.RG.RouteBSelectedMarkedCutPermutation
import TiltedIsing.Impl.Reference.PlaneTransfer
import TiltedIsing.Impl.Reference.PlaneMassMoments
import TiltedIsing.Impl.Reference.PlaneUntrimmedWick
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.RG.ReferenceUVAnchoredFamily

/-! # The signed occurrence measure of a grouped marked cut -/

public section

open MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Set PlaneContract

private theorem markedHistoryRow_map_eq_of_relabel
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q t m : ℕ} {f src : Fin (r+1) → ℕ}
    (A B : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (pick pick' : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ χ' ψ' : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keep : Fin m → Σ i, Fin (src i)) (anchor : Fin t ⊕ Fin m)
    (V : ∀ i, VM (f i) (src i))
    [∀ i, IsFiniteMeasure (V i).variation] (c a : ℂ)
    (out : ((Fin t ⊕ Fin m) → ℝ × ℝ) → ((Fin t ⊕ Fin m) → ℝ × ℝ))
    (hOut : Measurable out)
    (hPlaced : ∀ P : PlacedBlocks f src,
      referenceUV_reanchor anchor (placedRetained pick' keep P) =
        out (referenceUV_reanchor anchor (placedRetained pick keep P)))
    (hSign : ∀ P : PlacedBlocks f src,
      B.wickSign * planeConnectedWickSum D g j B pick' χ' ψ' dirs P =
        a * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P))
    (hBase : ∀ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
      Integrable (fun y : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j A pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement A pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume)))
    (hRelabel : ∀ H : JetKernelOneStepWickHistories B.blackVertex B.whiteVertex,
      Integrable (fun y : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j B pick' χ' ψ' dirs H.1.val H.2.val
          (nativePositionHistoryPlacement B pick' H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume))) :
    planeHistoryRowSum D g j B pick' 0 χ' ψ' dirs keep anchor V c =
      a • (planeHistoryRowSum D g j A pick 0 χ ψ dirs keep anchor V c).map out := by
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
    χ' ψ' dirs keep anchor V c
    (fun H => by simpa only [one_mul] using (hRelabel H).const_mul c)
    test hTest 1 hTestNorm
  have h₂ := planeHistoryRowSum_readout_of_integrable D g j hz A pick 0
    χ ψ dirs keep anchor V c
    (fun H => by simpa only [one_mul] using (hBase H).const_mul c)
    test' hTest' ‖a‖ hTestNorm'
  let (ν : VM t m) : IsFiniteMeasure ν.variation := complexMeasure_isFiniteMeasure_variation ν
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
  change test (referenceUV_reanchor anchor (placedRetained pick' keep P)) *
    (1 * (c * (B.wickSign * planeConnectedWickSum D g j B pick' χ' ψ' dirs P))) =
    test' (referenceUV_reanchor anchor (placedRetained pick keep P)) *
    (1 * (c * (A.wickSign * planeConnectedWickSum D g j A pick χ ψ dirs P)))
  rw [hPlaced P, hSign P, hEq]
  ring

/-- An occurrence on an ordered source allocation is the signed,
normalized pushforward of the grouped Wick cut. Only the outgoing
fermionic slots are permuted before changing the pin. -/
theorem routeB_markedOccurrence_eq_reanchored_cut
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r m : ℕ} {f src : Fin (r+1) → ℕ}
    (he : ∀ i, Even (f i)) (hf : ∀ i, 0 < f i)
    (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
    (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
    (keep : Fin (m + 1) ≃ Σ i, Fin (src i)) (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
    (U : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3) :
    let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ legs i
    let V (i : Fin (r+1)) := U (f i) (src i) (legs i) (fun l => col (keep.symm ⟨i,l⟩))
    let pin : Slots K.degree (m + 1) := .inl ⟨0,K.degree_pos⟩
    let χ (i : Fin K.pairs) := (legs (K.pick (.inl i)).1 (K.pick (.inl i)).2).1.1
    let ψ (i : Fin K.pairs) := (legs (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1.1
    let d := finiteWindowRetainedShape he hf legs K keep hkeep
    ∀ π, (∀ i, IsFiniteMeasure (V i).variation) →
    (∀ H : JetKernelOneStepWickHistories K.occurrences.blackVertex K.occurrences.whiteVertex,
      Integrable (fun y : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j K.occurrences K.pick χ ψ dirs H.1.val H.2.val
          (nativePositionHistoryPlacement K.occurrences K.pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume))) →
    (∀ H : JetKernelOneStepWickHistories (selectedPlaneOccurrenceFamily (d π)).blackVertex
        (selectedPlaneOccurrenceFamily (d π)).whiteVertex,
      Integrable (fun y : PlacedBlocks f src × (Fin H.1.val.toList.length → ℝ × ℝ) =>
        planeHistoryDensityAt D g j (selectedPlaneOccurrenceFamily (d π)) (d π).pick
          (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs H.1.val H.2.val
          (nativePositionHistoryPlacement (selectedPlaneOccurrenceFamily (d π)) (d π).pick H 0 y.1 y.2))
        ((referenceUV_coefficientProduct V).variation.prod (Measure.pi fun _ => volume))) →
    selectedPlaneOccurrenceRow (d π) D g j U col pin =
      (((K.degree.factorial : ℝ)⁻¹) * (Equiv.Perm.sign π : ℝ)) •
        (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep V
          (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹).map
          (fun x => referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin (m + 1))))) := by
  classical
  intro dirs V pin χ ψ d π hV hBase hSorted
  let (i : Fin (r+1)) := hV i
  let F := selectedPlaneOccurrenceFamily (d π)
  let b := (finiteWindowRetainedCutPerms K).1
  let w := (finiteWindowRetainedCutPerms K).2
  let c := selectedPlaneOccurrenceFactor (d π)
  have hSign (P : PlacedBlocks f src) :
      F.wickSign * planeConnectedWickSum D g j F (d π).pick
        (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π)) dirs P =
      (Equiv.Perm.sign π : ℂ) * (K.occurrences.wickSign *
        planeConnectedWickSum D g j K.occurrences K.pick χ ψ dirs P) := by
    rw [show F = relabelledFamily K.occurrences b w π from finiteWindowRetainedShape_family_eq ..]
    exact wickSign_mul_planeConnectedWickSum_relabel D g j K.occurrences K.pick χ ψ dirs P b w π
  let e := Equiv.sumCongr π (Equiv.refl (Fin (m + 1)))
  let out (x : Pos K.degree (m + 1)) := referenceUV_reanchor pin (x ∘ e)
  have hOut : Measurable out := (referenceUV_reanchor_measurable pin).comp
    (Measurable.of_eval fun k => measurable_pi_apply (e k))
  have hPlaced (P : PlacedBlocks f src) :
      referenceUV_reanchor pin (placedRetained (d π).pick keep P) =
        out (referenceUV_reanchor pin (placedRetained K.pick keep P)) := by
    have hPos : placedRetained (d π).pick keep P = placedRetained K.pick keep P ∘ e := by
      funext k
      cases k <;> rfl
    rw [hPos]
    funext k
    simp only [out, referenceUV_reanchor, Function.comp_apply]
    abel
  have hPush := markedHistoryRow_map_eq_of_relabel D g j hz K.occurrences F
    K.pick (d π).pick χ ψ (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π))
    dirs keep pin V c (Equiv.Perm.sign π : ℂ) out hOut hPlaced hSign hBase hSorted
  let B (factor : ℂ) := planeHistoryRowSum D g j K.occurrences K.pick 0 χ ψ dirs keep pin V factor
  have hScaled (a : ℂ) : B a = a • B 1 := by
    unfold B planeHistoryRowSum
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun H _ => nativePositionPlacedHistoryRow_factor ..
  have hFac : ((r+1 : ℕ) : ℂ)⁻¹ * (r.factorial : ℂ)⁻¹ = ((r+1).factorial : ℂ)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv_rev, mul_comm]
  have hCut : K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep V
      (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹ = B (((r+1).factorial : ℂ)⁻¹) := by
    simp only [B, NativePositionRetainedSubset.coefficient, planeHistoryRowSum, one_pow,
      Finset.prod_const_one, mul_one, hFac]
    rfl
  have hNorm : (Equiv.Perm.sign π : ℂ) * c =
      (↑((K.degree.factorial : ℝ)⁻¹ * (Equiv.Perm.sign π : ℝ)) : ℂ) *
        ((r+1).factorial : ℂ)⁻¹ := by
    change (Equiv.Perm.sign π : ℂ) * (((r+1).factorial : ℂ) * (K.degree.factorial : ℂ))⁻¹ = _
    simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.ofReal_intCast, mul_inv_rev]
    ring
  change planeHistoryRowSum D g j F (d π).pick 0 (selectedPlaneBlackColour (d π))
    (selectedPlaneWhiteColour (d π)) dirs keep pin V c =
    _ • (K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep V
      (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹).map out
  refine hPush.trans ?_
  rw [show planeHistoryRowSum D g j K.occurrences K.pick 0 χ ψ dirs keep pin V c = B c from rfl,
    hCut, hScaled c, hScaled (((r+1).factorial : ℂ)⁻¹), VectorMeasure.map_smul, VectorMeasure.map_smul]
  have hReal (a : ℝ) (μ : VM K.degree (m + 1)) : a • μ = (a : ℂ) • μ := by
    ext E hE
    simp [Complex.real_smul]
  rw [hReal, smul_smul, smul_smul, hNorm]

/-- At positive source degree, the exterior sum of a cut's complete
ordered occurrence fibre agrees with the grouped Taylor remainder.
The shared incoming spatial mass supplies the two history integrability
conditions for the same ordered source allocation. -/
theorem routeB_markedOccurrence_remainder_eq_cut_of_inputMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ) (j : ℕ)
      (κ : ℝ), 0 ≤ κ → κ ≤ κ₀ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/2 →
      ∀ {r m : ℕ} {f src : Fin (r+1) → ℕ}
        (he : ∀ i, Even (f i)) (hf : ∀ i, 0 < f i)
        (legs : ∀ i, Fin (f i) → SelectedPlaneLeg)
        (K : NativePositionRetainedSubset f (fun i l => (legs i l).1))
        (keep : Fin (m + 1) ≃ Σ i, Fin (src i))
        (hkeep : ∀ i, StrictMono (fun k => keep.symm ⟨i,k⟩))
        (U : SelectedPlaneWords) (col : Fin (m + 1) → Fin 3)
        (α : Fin K.degree → Bool × Bool) (μ : Slots K.degree (m + 1) → Plane),
      (∑ a, μ a) = 0 →
      let dirs (i : Fin (r+1)) := selectedPlaneDirections ∘ legs i
      let V (i : Fin (r+1)) := U (f i) (src i) (legs i) (fun l => col (keep.symm ⟨i,l⟩))
      let pin : Slots K.degree (m + 1) := .inl ⟨0,K.degree_pos⟩
      let β (l : Fin K.degree) := let a := K.pick (.inr (.inr l)); legs a.1 a.2
      let d := finiteWindowRetainedShape he hf legs K keep hkeep
      let A := K.coefficient (nativePositionShellGeometryP D g j) 0 dirs keep V
        (fun _ => 1) ((r+1 : ℕ) : ℂ)⁻¹
      let read (γ : ReceiverLegs K.degree) (V : VM K.degree (m + 1))
          (q : Slots K.degree (m + 1) → Plane) :=
        receiverLeaf D V (selectedPlaneDirections ∘ γ) q -
          receiverLocal D (selectedPlaneDirections ∘ γ) V q
      (∀ k, (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(V k).variation) < ⊤) →
      (∑ π : Equiv.Perm (Fin K.degree), receiverAlt α μ
        (fun γ q => if γ = β ∘ π then read γ (selectedPlaneOccurrenceRow (d π) D g j U col pin) q
          else 0)) = receiverAlt α μ (fun γ q => if γ = β then read β A q else 0) := by
  obtain ⟨_,κ₀,_,hκ₀,hInt⟩ := selectedPositionPlaneHistory_integrable P
  refine ⟨κ₀,hκ₀,?_⟩
  intro i g j κ hκ hCap D R hz r m f src he hf legs K keep hkeep U col α μ hμ
    dirs V pin β d A read hV
  let hSlots (k : Fin (r+1)) : Nonempty (Fin (f k) ⊕ Fin (src k)) := ⟨.inl ⟨0,hf k⟩⟩
  let hFin (k : Fin (r+1)) : IsFiniteMeasure (V k).variation := by
    let := hSlots k
    exact ⟨variation_univ_lt_top_of_scaledSteinerMass κ R hκ (V k) (hV k)⟩
  let : ∀ k, IsFiniteMeasure (V k).variation := hFin
  let χ (i : Fin K.pairs) := (legs (K.pick (.inl i)).1 (K.pick (.inl i)).2).1.1
  let ψ (i : Fin K.pairs) := (legs (K.pick (.inr (.inl i))).1 (K.pick (.inr (.inl i))).2).1.1
  have hDirs k l : (dirs k l).length ≤ 2 := selectedPlaneDirections_length_le_two _
  have hRead (π : Equiv.Perm (Fin K.degree)) :=
    routeB_markedOccurrence_eq_reanchored_cut D g j hz he hf legs K keep hkeep U col π hFin
  have hEq (π : Equiv.Perm (Fin K.degree)) : selectedPlaneOccurrenceRow (d π) D g j U col pin =
      (((K.degree.factorial : ℝ)⁻¹) * (Equiv.Perm.sign π : ℝ)) •
        A.map (fun x => referenceUV_reanchor pin (x ∘ Equiv.sumCongr π (Equiv.refl (Fin (m + 1))))) := by
    apply hRead π
    · intro H
      simpa only [one_mul] using hInt i g j hz κ hκ hCap K.occurrences K.pick
        (funext K.pick_black_vertex).symm (funext K.pick_white_vertex).symm
        H 0 χ ψ dirs hDirs hSlots keep pin V 1 hV
    · intro H
      let G := selectedPlaneOccurrenceFamily (d π)
      have hG : G = relabelledFamily K.occurrences (finiteWindowRetainedCutPerms K).1
          (finiteWindowRetainedCutPerms K).2 π := finiteWindowRetainedShape_family_eq ..
      have hb : G.blackVertex = fun k => ((d π).pick (.inl k)).1 := by
        funext k
        rw [hG]
        exact (relabelledFamily_blackVertex K.occurrences _ _ π k).trans
          (K.pick_black_vertex _).symm
      have hw : G.whiteVertex = fun k => ((d π).pick (.inr (.inl k))).1 := by
        funext k
        rw [hG]
        exact (relabelledFamily_whiteVertex K.occurrences _ _ π k).trans
          (K.pick_white_vertex _).symm
      have hSorted := hInt i g j hz κ hκ hCap
        (r := r) (q := K.pairs) (t := K.degree) (m := m + 1) (f := f) (src := src)
        G (d π).pick hb hw H 0
        (selectedPlaneBlackColour (d π)) (selectedPlaneWhiteColour (d π))
        dirs hDirs hSlots keep pin V 1 hV
      simp only [one_mul] at hSorted
      exact hSorted
  let : IsFiniteMeasure A.variation := complexMeasure_isFiniteMeasure_variation A
  change _ = receiverAlt α μ (fun γ q => if γ = β then
    receiverLeaf D A (selectedPlaneDirections ∘ β) q -
      receiverLocal D (selectedPlaneDirections ∘ β) A q else 0)
  rw [← routeB_markedCutRemainder_signedOccurrenceAverage D pin α β μ hμ A]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [hEq π]
  congr 1
  funext γ q
  by_cases hγ : γ = β ∘ π
  · subst γ
    rfl
  · simp only [ite_eq_right hγ]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
