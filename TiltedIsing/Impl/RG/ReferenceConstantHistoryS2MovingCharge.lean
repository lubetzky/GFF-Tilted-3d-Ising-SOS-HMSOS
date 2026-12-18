-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2MovingInput
public import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
import TiltedIsing.Impl.RG.CriticalFlowComplexRealShells
import TiltedIsing.Impl.RG.JetKernelOneStepLocal
import Mathlib.Tactic

/-! # Separate flavor conservation in the prescribed reference history

§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]. The local
vertices and diagonal covariance conserve each flavor separately.
Inherited vertices conserve the same charges through the signed
integration, normalization and sampled Taylor subtraction.
-/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The black-minus-white charge of each flavor, independent of derivatives. -/
private def referenceFlavorCharge (a : JetLeg) : Fin 2 → ℤ :=
  jetKernelOneStepFlavorCharge (fun l : JetLeg => infraredLabelFlavor l.1)
    (fun l => decide (l.1.val % 2 = 0)) a

/-- Support only on words with zero charge in each flavor. -/
private def JetKernel.ReferenceFlavorNeutral {p : Fin 2 → ℝ × ℝ} (K : JetKernel p) : Prop :=
  ∀ n (a : Fin n → JetLeg) x, (∑ i, referenceFlavorCharge (a i)) ≠ 0 → K.value n a x = 0

private theorem referenceFlavorCharge_comp {n : ℕ} (a : Fin n → JetLeg)
    (π : Equiv.Perm (Fin n)) :
    (∑ i, referenceFlavorCharge ((a ∘ π) i)) = ∑ i, referenceFlavorCharge (a i) :=
  Equiv.sum_comp π (fun i => referenceFlavorCharge (a i))

private theorem referenceFlavorCharge_pairing
    (g : JetMultiIndex → JetMultiIndex → Fin 2 → (ℤ × ℤ) → ℂ)
    (l m : JetLeg × (ℤ × ℤ)) (h : jetKernelOneStepShellPairing g l m ≠ 0) :
    referenceFlavorCharge l.1 + referenceFlavorCharge m.1 = 0 := by
  have hc : l.1.1.val % 2 = 0 ∧ m.1.1.val % 2 = 1 ∧
      infraredLabelFlavor l.1.1 = infraredLabelFlavor m.1.1 := by
    by_contra hc
    exact h (ite_eq_right hc)
  funext w
  by_cases hw : infraredLabelFlavor m.1.1 = w <;>
    simp [referenceFlavorCharge, jetKernelOneStepFlavorCharge, hc.1, hc.2.1, hc.2.2, hw]

private theorem referenceNeutral_onsite
    (p : Fin 2 → ℝ × ℝ) (d : ℕ) (hd : 2 ≤ d) (he : Even d)
    (b : Fin d → JetLeg) (hb : InfraredBalancedLabels (fun i => (b i).1))
    (hm : jetWordMomentum p b = 0) (c : ℂ) (h : ∑ i, referenceFlavorCharge (b i) = 0) :
    (JetKernel.onsite p d hd he b hb hm c).ReferenceFlavorNeutral := by
  intro n a x ha
  by_cases hn : n = d
  · subst n
    rw [JetKernel.onsite_value]
    have hz : jetWordDelta b a = 0 := by
      by_contra hz
      obtain ⟨π, hπ⟩ := jetWordDelta_nonzero _ _ hz
      exact ha (by rw [← referenceFlavorCharge_comp a π, hπ, h])
    simp [hz]
  · simp only [JetKernel.onsite, dite_eq_right hn]

private theorem referenceNeutral_localize (p : Fin 2 → ℝ × ℝ)
    (s : ℝ) (l : JetLocalCoefficients) :
    (JetKernel.localize p s l).ReferenceFlavorNeutral := by
  have hquad (w : Fin 2) (m : JetMultiIndex) (c : ℂ) :
      (jetLocalQuadratic p w m c).ReferenceFlavorNeutral := by
    apply referenceNeutral_onsite
    funext f
    fin_cases w <;> fin_cases f <;>
      norm_num [Fin.sum_univ_two, jetQuadraticWord, referenceFlavorCharge,
        jetKernelOneStepFlavorCharge, infraredLabelFlavor, jetBlackLabel, jetWhiteLabel]
  have hquart : (jetLocalQuartic p l.quartic).ReferenceFlavorNeutral := by
    apply referenceNeutral_onsite
    funext f
    fin_cases f <;>
      norm_num [Fin.sum_univ_four, jetQuarticWord, referenceFlavorCharge,
        jetKernelOneStepFlavorCharge, infraredLabelFlavor]
  intro n a x ha
  simp only [JetKernel.localize, JetKernel.add, JetKernel.finSum, hquad _ _ _ n a x ha,
    hquart n a x ha, Finset.sum_const_zero, add_zero]

private theorem referenceNeutral_trim [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.ReferenceFlavorNeutral)
    (D : InfraredShellData) (k : ℕ) : (K.trim D k).ReferenceFlavorNeutral := by
  intro n a x ha
  have hquad (a : Fin 2 → JetLeg) (y : ℤ × ℤ)
      (ha : (∑ i, referenceFlavorCharge (a i)) ≠ 0) :
      K.quadraticTrimCoefficient D k a y = 0 := by
    have hz (b : Fin 2 → JetMultiIndex) (z : ℤ × ℤ) :
        K.value 2 (fun i => ((a i).1, b i)) ![0, z] = 0 :=
      hK _ _ _ ha
    simp [JetKernel.quadraticTrimCoefficient, hz]
  have hquart (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ)
      (ha : (∑ i, referenceFlavorCharge (a i)) ≠ 0) :
      K.quarticTrimCoefficient D k a x = 0 := by
    have hz (z : RGAnchoredPositionTuple 3) :
        K.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val = 0 :=
      hK _ _ _ ha
    simp [JetKernel.quarticTrimCoefficient, hz]
  have hrelative (n : ℕ) (a : Fin (n + 1) → JetLeg) (z : RGAnchoredPositionTuple n)
      (ha : (∑ i, referenceFlavorCharge (a i)) ≠ 0) :
      K.trimRelativeCoefficients D k n a z = 0 := by
    rcases n with _ | _ | _ | _ | n <;> simp only [JetKernel.trimRelativeCoefficients]
    · simp [hquad a (z.val 1) ha]
    · simp [hquart a z.val ha]
  have hr := JetKernel.ofRelative_support_pred p (K.trimRelativeCoefficients D k)
    (fun {_} a => ∑ i, referenceFlavorCharge (a i) = 0)
    (fun _ a π => by rw [referenceFlavorCharge_comp a π]) hrelative n a x ha
  simp [JetKernel.trim, JetKernel.add, JetKernel.retainIrrelevant, hK n a x ha, hr]

private theorem referenceNeutral_datum
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    (hg : ∀ l m, g.value l m ≠ 0 → referenceFlavorCharge l.1 + referenceFlavorCharge m.1 = 0)
    {r : ℕ} (d : JetKernelOneStepColorDatum r) (K : Fin r → JetKernel p)
    (hK : ∀ i, (K i).ReferenceFlavorNeutral) :
    (JetKernel.oneStepColorContraction g r d K).ReferenceFlavorNeutral := by
  let _ : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  intro n a x ha
  by_cases hn : n = d.external
  · subst n
    rw [JetKernel.oneStepColorContraction_value]
    unfold jetKernelOneStepAlternatingContraction
    apply jetKernelOneStepAlternating_charge_support _ referenceFlavorCharge _ a x ha
    intro α y hα
    unfold jetKernelOneStepNormalizedContraction
    rw [jetKernelOneStepContraction_charge_support d.family
      (fun i => (d.length i).symm ▸ d.even i) g.value referenceFlavorCharge hg
      (jetKernelOneStepMaskedInput d.family d.mask K) _ α y hα, mul_zero]
    intro i β z hβ
    by_contra h
    exact hβ (by simp [jetKernelOneStepMaskedInput, hK i _ _ _ h])
  · have hdegree : n ≠ firstTreeRoleCount (jetKernelOneStepInputRole d.selection
        (fun i j => jetKernelOneStepColorRepresentative (d.color i j))) .external := hn
    simp only [JetKernel.oneStepColorContraction, JetKernel.oneStepMaskedContraction,
      JetKernel.oneStepSector, dite_eq_right hdegree]

private theorem referenceNeutral_integration [JetSamplingKernel]
    {p : Fin 2 → ℝ × ℝ} {g : ℕ → JetKernelOneStepPairingData p}
    (j : ℕ)
    (hg : ∀ l m, (g j).value l m ≠ 0 → referenceFlavorCharge l.1 + referenceFlavorCharge m.1 = 0)
    {V : JetKernel p} (hV : V.ReferenceFlavorNeutral) :
    ((jetKernelCanonicalIntegration g).integration j V).ReferenceFlavorNeutral := by
  intro n a x ha
  simp only [JetKernelIntegration.integration, JetKernelIntegration.selfPart,
    JetKernelIntegration.branchingPart, jetKernelCanonicalIntegration, JetKernel.add,
    JetKernel.tsum, JetKernel.smul, JetKernel.oneStepCanonicalSelf, hV n a x ha,
    referenceNeutral_datum hg _ _ (fun _ => hV) n a x ha, mul_zero, tsum_zero, add_zero]

/-- The actual input and pre-trim output are separately flavor neutral
at every step of the prescribed reference history. The statement uses the
matching shell at zero, the absorbed reference shells thereafter, and the
normalized, sampled carry (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; §5.4.1 [`sec:infrared-scales`]). It is a
coefficient support identity and requires no smallness of the history. -/
private theorem criticalCanonicalReference_history_flavorNeutral
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
    (G.flowInput D.shell (criticalCanonicalReadoutHistory l z j)
      (JetKernel.zero D.shell.p) j).ReferenceFlavorNeutral ∧
      (criticalCanonicalReferenceUnrescaled D l z j).ReferenceFlavorNeutral := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let g := criticalCanonicalReferencePairing D z
  let G := jetKernelCanonicalIntegration g
  let H := criticalCanonicalReadoutHistory l z j
  have hg (k : ℕ) (a b : JetLeg × (ℤ × ℤ)) (h : (g k).value a b ≠ 0) :
      referenceFlavorCharge a.1 + referenceFlavorCharge b.1 = 0 :=
    referenceFlavorCharge_pairing _ a b h
  have step (k : ℕ)
      (h : (G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) k).ReferenceFlavorNeutral) :
      (G.flowInput D.shell H (JetKernel.zero D.shell.p) k).ReferenceFlavorNeutral := by
    intro n a x ha
    simp only [JetKernelIntegration.flowInput, JetKernel.add,
      referenceNeutral_localize _ _ _ n a x ha, h n a x ha, zero_add]
  have hir (k : ℕ) :
      (G.irrelevantFlow D.shell H (JetKernel.zero D.shell.p) k).ReferenceFlavorNeutral := by
    induction k with
    | zero => exact referenceNeutral_trim (fun _ _ _ _ => rfl) _ _
    | succ k ih =>
      rw [JetKernelIntegration.irrelevantFlow_succ]
      apply referenceNeutral_trim
      intro n a x ha
      change (H.normalization k)⁻¹ ^ (n / 2) *
        (G.integration k (G.flowInput D.shell H (JetKernel.zero D.shell.p) k)).value n a x = 0
      rw [referenceNeutral_integration k (hg k) (step k ih) n a x ha, mul_zero]
  exact ⟨step j (hir j), referenceNeutral_integration j (hg j) (step j (hir j))⟩

/-- A separately neutral word has zero total Fermi momentum in any
chart. The physical centers may move while the same charge test
applies (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
private theorem jetWordMomentum_eq_zero_of_referenceFlavorNeutral
    (p : Fin 2 → ℝ × ℝ) {n : ℕ} (a : Fin n → JetLeg)
    (h : ∑ i, referenceFlavorCharge (a i) = 0) : jetWordMomentum p a = 0 := by
  have hleg (l : JetLeg) : infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1)) =
      referenceFlavorCharge l 0 • p 0 + referenceFlavorCharge l 1 • p 1 := by
    obtain ⟨b, m⟩ := l
    fin_cases b <;>
      norm_num [infraredSignedMomentum, infraredLabelFlavor, referenceFlavorCharge,
        jetKernelOneStepFlavorCharge]
  have hsum (w : Fin 2) : ∑ i, referenceFlavorCharge (a i) w = 0 := by
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun h w
  simp only [jetWordMomentum, hleg, Finset.sum_add_distrib, ← Finset.sum_smul,
    hsum, zero_smul, add_zero]

/-- On the actual vertex input, a nonzero inherited symbol forces
zero Fermi momentum in any moving chart with the same label ordering
(the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]). -/
theorem criticalCanonicalReferenceInput_fermiMomentum_eq_zero_of_symbol_ne_zero
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (j n : ℕ)
    (a : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (p' : Fin 2 → ℝ × ℝ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
    let V := G.flowInput D.shell (criticalCanonicalReadoutHistory l z j)
      (JetKernel.zero D.shell.p) j
    V.symbol n a q ≠ 0 → jetWordMomentum p' (fun i => (a i, JetMultiIndex.zero)) = 0 := by
  intro G V h
  have hK : V.ReferenceFlavorNeutral := (criticalCanonicalReference_history_flavorNeutral D l z j).1
  apply jetWordMomentum_eq_zero_of_referenceFlavorNeutral
  by_contra ha
  apply h
  have hz (m : Fin (n + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
      V.value (n + 1) (fun i => (a i, m i)) x.val = 0 := hK _ _ _ ha
  simp [JetKernel.symbol, hz]

/-- Statement (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; the proof of Lemma 5.28 [`lem:critical-data-moving-dispersion`]).
For a contributing complete word of the actual prescribed history,
the adapted change of coordinates carries the shell radius and exact
physical momentum constraint to the other member. The two Fermi-center
conditions of `criticalMovingReferenceMomenta_transport` follow from
the nonzero symbol in the first member. -/
theorem criticalMovingReferenceMomenta_transport_of_inputSymbol
    (F : DressedDispersionSourceFastFamily)
    (D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData)
    (hchart : ∀ y, S2PhysicalChart F y (D y))
    (y y' : DressedSourceParameter F.s₀.val F.bStar)
    (l z : ℕ → ℝ) (j n : ℕ) (a : Fin (n + 1) → Fin 4) (q : Fin (n + 1) → ℝ × ℝ)
    (h : ∀ i, momentumNorm ((D y).A (q i)) ≤ 2 * infraredScale (D y).shell j)
    (hzero : ∑ i, infraredPhysicalMomenta (D y).shell.p a q i = 0) :
    letI : JetSamplingKernel := jetF54SamplingKernel (D y)
    let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing (D y) z)
    let V := G.flowInput (D y).shell (criticalCanonicalReadoutHistory l z j)
      (JetKernel.zero (D y).shell.p) j
    V.symbol n a q ≠ 0 →
      let q' := fun i => (D y').A.symm ((D y).A (q i))
      (∀ i, momentumNorm ((D y').A (q' i)) ≤ 2 * infraredScale (D y').shell j) ∧
        (∑ i, infraredPhysicalMomenta (D y').shell.p a q' i) = 0 := by
  intro G V hV
  exact criticalMovingReferenceMomenta_transport F D hchart y y' j a q
    (criticalCanonicalReferenceInput_fermiMomentum_eq_zero_of_symbol_ne_zero _ l z j n a q _ hV)
    (criticalCanonicalReferenceInput_fermiMomentum_eq_zero_of_symbol_ne_zero _ l z j n a q _ hV)
    h hzero

/-- At a real prescribed prefix, the input tested by the complex signed
Wick expansion is the actual input of the real reference integration.
The equality retains the matching shell and the terminal normalization
convention (the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]; §5.4.1 [`sec:infrared-scales`]). -/
theorem criticalCanonicalReferenceInput_eq_complex_ofReal
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℝ) (hz : z 0 = 0) (j : ℕ) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let H := criticalCanonicalReadoutHistory l z j
    let Hc := criticalComplexCurvatureHistory (fun k => (l k : ℂ)) (fun k => (z k : ℂ)) j
    let G := jetKernelCanonicalIntegration (criticalCanonicalReferencePairing D z)
    let Gc := sourceRGIntegration D (criticalComplexShells D (fun k => (z k : ℂ)) true)
    G.flowInput D.shell H (JetKernel.zero D.shell.p) j =
      Gc.flowInput D.shell Hc (JetKernel.zero D.shell.p) j := by
  intro H Hc G Gc
  have hH : H = Hc := by
    simp [H, Hc, criticalCanonicalReadoutHistory, criticalPureReferenceHistory,
      criticalComplexCurvatureHistory, criticalComplexPureHistory, Pi.zero_def]
  have hg : (fun k => sourceRGShellPairing D
      (criticalComplexShells D (fun k => (z k : ℂ)) true k)) =
      criticalCanonicalReferencePairing D z := by
    funext k
    rw [criticalComplexShells_ofReal D z hz true k]
    rfl
  have hG : Gc = G := congrArg jetKernelCanonicalIntegration hg
  rw [hG, hH]

section
set_option pp.fullNames true

end

end TiltedIsing.Impl.RG
