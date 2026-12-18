-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceReceivingMarginal
public import TiltedIsing.Impl.RG.RouteBReferenceZeroTransferContraction
public import TiltedIsing.Impl.Reference.W1Interface
import all TiltedIsing.Impl.RG.CoefficientRgSourceRunningTranslation
import TiltedIsing.Impl.RG.RouteBReferenceSourcePinnedColourMass
import TiltedIsing.Impl.RG.JetKernelOneStepColorOperators
import all TiltedIsing.Impl.RG.DensityInitialContractions
import Mathlib.Tactic

/-! # A translated marked colour at every retained positive degree -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

private theorem routeB_translatedColour_norm
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) (U : SourceWord → Raw)
    (hU : PhysicalT2SourceCovariant p U) (root : Fin (r+1)) (e : Fin 3)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Pt) (t : Pt) :
    let C (e' : CoefficientRgEdge) := sourceRGRawColorContraction g (r+1) d
      (Function.update (fun _ => U []) root (U [e']))
    ‖C (selectedPatchFourierCoord t,e) n α x‖ =
      ‖C (0,e) n α (fun i => x i - t)‖ := by
  classical
  intro C
  have h (i : Fin (r+1)) : SourceRGRawTranslates p t
      (Function.update (fun _ => U []) root (U [(selectedPatchFourierCoord t,e)]) i)
      (Function.update (fun _ => U []) root (U [(0,e)]) i) := by
    by_cases hi : i = root
    · subst i
      simpa only [Function.update_self, List.map_cons, List.map_nil, physicalT2ShiftEdge, zero_add]
        using hU t [(0,e)]
    · simpa only [Function.update_of_ne hi, List.map_nil] using hU t []
  have hC := sourceRGRawColorContraction_translate g t d h n α (fun l => x l - t)
  simp only [sub_add_cancel] at hC
  change C (selectedPatchFourierCoord t,e) n α x = _ at hC
  rw [hC, norm_mul, renormalizedLatticeCharacter_norm, mul_one]

private theorem canonicalColour_value_eq_raw
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) :
    (JetKernel.oneStepColorContraction g r d K).value d.external α x =
      sourceRGRawColorContraction g r d (fun v => (K v).value) d.external α x := by
  unfold sourceRGRawColorContraction sourceRGRawSector JetKernel.oneStepColorContraction
    JetKernel.oneStepMaskedContraction JetKernel.oneStepSector
  rfl

private theorem routeB_translatedColour_summable_of_discMass
    {p : Fin 2 → ℝ × ℝ} {r n : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (V : JetKernel p)
    (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s) (root : Fin (r+1)) (e : Fin 3)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (α : Fin n → JetLeg) (x : Fin n → Pt) (pin : Fin n) (hPin : x pin = 0) :
    Summable (fun t : Pt => sourceRGRawColorContraction g (r+1) d
      (Function.update (fun _ => U []) root (U [(selectedPatchFourierCoord t,e)])) n α x) := by
  have hE : Function.Injective (fun t : Pt => fun l => x l - t) := by
    intro t u h
    have ht := congrFun h pin
    simpa only [hPin, zero_sub, neg_inj] using ht
  have hAbs := (routeB_rawColorContraction_sourcePinned_summable_of_discMass
    g d G hs hρ U V hOrd hV root (0,e) hDisc n α).comp_injective hE
  exact Summable.of_norm (hAbs.congr fun t =>
    (routeB_translatedColour_norm g d U hU root e n α x t).symm)

private theorem routeB_translatedColour_tsum_canonical_of_discMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (J V : JetKernel p)
    (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s) (root : Fin (r+1)) (e : Fin 3)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (hJ : ∀ n α x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n α x) (J.value n α x))
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) (pin : Fin d.external)
    (hPin : x pin = 0) :
    (∑' t : Pt, sourceRGRawColorContraction g (r+1) d
      (Function.update (fun _ => U []) root (U [(selectedPatchFourierCoord (-t),e)])) d.external α x) =
      (JetKernel.oneStepColorContraction g (r+1) d (Function.update (fun _ => V) root J)).value
        d.external α x := by
  classical
  have hJ' (n : ℕ) (a : Fin n → JetLeg) (y : Fin n → Pt) :
      HasSum (fun t : Pt => U [physicalT2ShiftEdge (-t) (0,e)] n a y) (J.value n a y) := by
    have h := (Equiv.neg Pt).hasSum_iff.mpr (hJ n a y)
    simpa only [Function.comp_def, Equiv.neg_apply, physicalT2ShiftEdge, zero_add] using h
  have hCanonical := routeB_rawColorContraction_zeroTransfer_of_discMass
    g d G hs hρ U hU J V hOrd hV root (0,e) hDisc hJ' α x pin hPin
  have hFactor :
      (fun v => (Function.update (fun _ => V) root J v).value) =
        Function.update (fun _ => U []) root J.value := by
    funext v
    by_cases hv : v = root
    · subst v
      simp
    · simp [Function.update_of_ne hv, hOrd]
  rw [canonicalColour_value_eq_raw, hFactor]
  simpa only [physicalT2ShiftEdge, zero_add] using hCanonical

private theorem routeB_hasSum_of_tsum_neg (F : Pt → ℂ) (hF : Summable F) {w : ℂ}
    (hw : (∑' t : Pt, F (-t)) = w) : HasSum F w := by
  have h := (Equiv.neg Pt).hasSum_iff.mpr hF.hasSum
  change HasSum (fun t => F (-t)) _ at h
  rw [h.tsum_eq] at hw
  exact hw ▸ hF.hasSum

/-- For a fixed marked colour and a field anchor, its translated
source series converges to the canonical colour evaluated on the
incoming zero-transfer marginal. -/
theorem routeB_translatedColour_hasSum_canonical_of_discMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (g : JetKernelOneStepPairingData p)
    (d : JetKernelOneStepColorDatum (r+1)) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (J V : JetKernel p)
    (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s) (root : Fin (r+1)) (e : Fin 3)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (hJ : ∀ n α x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n α x) (J.value n α x))
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) (pin : Fin d.external)
    (hPin : x pin = 0) :
    HasSum (fun t : Pt => sourceRGRawColorContraction g (r+1) d
      (Function.update (fun _ => U []) root (U [(selectedPatchFourierCoord t,e)])) d.external α x)
      ((JetKernel.oneStepColorContraction g (r+1) d (Function.update (fun _ => V) root J)).value
        d.external α x) := by
  let F (t : Pt) : ℂ := sourceRGRawColorContraction g (r+1) d
    (Function.update (fun _ => U []) root (U [(selectedPatchFourierCoord t,e)])) d.external α x
  have hF : Summable F := routeB_translatedColour_summable_of_discMass g d G hs hρ U hU V
    hOrd hV root e hDisc α x pin hPin
  exact routeB_hasSum_of_tsum_neg F hF
    (routeB_translatedColour_tsum_canonical_of_discMass g d G hs hρ U hU J V hOrd hV
      root e hDisc hJ α x pin hPin)

/-- The translated branching root sums over the actual marked slot
choices, with the same factorial as the canonical marked step. -/
theorem routeB_translatedBranchRoot_hasSum_markedTerm_of_discMass
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) (j r : ℕ)
    (d : JetKernelOneStepColorDatum (r+2)) {κ ρ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl (g j) κ s c₁ cΓ) (hs : s ≤ 1) (hρ : 0 < ρ)
    (U : SourceWord → Raw) (hU : PhysicalT2SourceCovariant p U) (J V : JetKernel p)
    (hOrd : U [] = V.value) (hV : V.FiniteAt κ ρ s) (e : Fin 3)
    (hDisc : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U [(0,e)] i.1 i.2.1 i.2.2‖)
    (hJ : ∀ n α x, HasSum (fun t : Pt => U [(selectedPatchFourierCoord t,e)] n α x) (J.value n α x))
    (α : Fin d.external → JetLeg) (x : Fin d.external → Pt) (pin : Fin d.external)
    (hPin : x pin = 0) :
    let A := jetKernelCanonicalIntegration g
    HasSum (fun t : Pt => orderedFieldRoot (g j) U [(selectedPatchFourierCoord t,e)] (.inr (.inr ⟨r,d⟩))
      d.external α x)
      (∑ i : Fin (r+2),
        (TiltedIsing.Impl.Reference.Packet7R1.markedTerm A j V J (.inr ⟨r,d,i⟩)).value d.external α x) := by
  classical
  intro A
  have hSum := (hasSum_sum (s := Finset.univ) (fun i (_ : i ∈ Finset.univ) =>
    routeB_translatedColour_hasSum_canonical_of_discMass (g j) d G hs hρ U hU J V hOrd hV
      i e hDisc hJ α x pin hPin)).mul_left (((r+2).factorial : ℂ)⁻¹)
  have hK (i : Fin (r+2)) : Function.update (fun _ => V) i J = fun t => if t = i then J else V := by
    funext t
    by_cases ht : t = i
    · subst t
      simp
    · simp [ht]
  simp only [Finset.mul_sum] at hSum
  convert hSum using 1
  · funext t
    simp only [orderedFieldRoot, allocate_singleton_eq_sum_update, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro i _
    simp only [TiltedIsing.Impl.Reference.Packet7R1.markedTerm, A, jetKernelCanonicalIntegration,
      JetKernel.smul, hK]

end TiltedIsing.Impl.RG.Packet3
