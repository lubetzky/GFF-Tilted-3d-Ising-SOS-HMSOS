-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRestoredSingleton
public import TiltedIsing.Impl.RG.DensityNativeBirthOrders
import TiltedIsing.Impl.RG.DensityUnitTrim
import TiltedIsing.Impl.RG.DensityInitialContractions
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsSourceRemainder
import TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # Separate flavor conservation for a single basis insertion -/

public section

open Classical Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Packet3

private def carriesCharge (q : Fin 2 → ℤ) (K : Raw) : Prop :=
  ∀ n (a : Fin n → JetLeg) x, (∑ i, referenceFlavorCharge (a i).1) ≠ q → K n a x = 0

private theorem rawColorContraction_carriesCharge
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    (hG : ∀ l m, G.value l m ≠ 0 → referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    {r : ℕ} (d : JetKernelOneStepColorDatum r)
    (K : Fin r → Raw) (q : Fin r → Fin 2 → ℤ) (hK : ∀ i, carriesCharge (q i) (K i)) :
    carriesCharge (∑ i, q i) (sourceRGRawColorContraction G r d K) := by
  let : Nonempty (Fin r) := ⟨⟨0, d.arity_pos⟩⟩
  intro n a x ha
  unfold sourceRGRawColorContraction sourceRGRawSector
  split
  next hn =>
    subst n
    unfold jetKernelOneStepAlternatingContraction jetKernelOneStepAlternating
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro π _
    apply mul_eq_zero.mpr
    right
    unfold jetKernelOneStepNormalizedContraction
    apply mul_eq_zero.mpr
    right
    unfold jetKernelOneStepContraction
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro z
    by_contra h
    obtain ⟨hp, hc⟩ := mul_ne_zero_iff.mp h
    let W := jetKernelOneStepOccurrences z (a ∘ π) (x ∘ π)
    have hInput (v : Fin r) :
        ∑ i : Fin (d.family.words v).length,
          referenceFlavorCharge (W ((d.family.words v).get i)).1.1 = q v := by
      by_contra hv
      have hz := hK v _ (fun i => (W ((d.family.words v).get i)).1)
        (fun i => (W ((d.family.words v).get i)).2) hv
      exact ((Finset.prod_ne_zero_iff.mp hp) v (Finset.mem_univ v))
        (by
          change sourceRGRawMaskedInput d.family d.mask K v
            (fun i => (W ((d.family.words v).get i)).1)
            (fun i => (W ((d.family.words v).get i)).2) = 0
          unfold sourceRGRawMaskedInput
          split
          · exact hz
          · rfl)
    have hAll : (∑ i, referenceFlavorCharge (W i).1.1) = ∑ i, q i := by
      rw [← jetKernelOneStep_sum_occurrences d.family]
      exact Finset.sum_congr rfl fun v _ => hInput v
    have hContract := jetKernelOneStep_cumulant_charge d.family
      (fun v => (d.length v).symm ▸ d.even v) _ (fun l : JetLeg × Pt => referenceFlavorCharge l.1.1)
      hG _ _ hc
    simp only [W, jetKernelOneStepOccurrences, Fin.sum_univ_add,
      Fin.append_left, Fin.append_right] at hAll
    simp only [hContract, zero_add, Function.comp_apply,
      Equiv.sum_comp π (fun i => referenceFlavorCharge (a i).1)] at hAll
    exact ha hAll
  next => rfl

private theorem markedContraction_carriesCharge
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelOneStepPairingData p)
    (hG : ∀ l m, G.value l m ≠ 0 → referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (V K : Raw) {q : Fin 2 → ℤ} (hV : carriesCharge 0 V) (hK : carriesCharge q K) :
    carriesCharge q (sourceRGRawMarkedContraction G V K) := by
  intro n a x h
  have hSelf (d : JetKernelOneStepCanonicalSelfIndex) :
      sourceRGRawColorContraction G 1 d.datum (fun _ => K) n a x = 0 :=
    rawColorContraction_carriesCharge G hG d.datum (fun _ => K) (fun _ => q)
      (fun _ => hK) n a x (by simpa using h)
  have hBranch (r : ℕ) (d : JetKernelOneStepColorDatum (r+2)) (i : Fin (r+2)) :
      sourceRGRawColorContraction G (r+2) d (Function.update (fun _ => V) i K) n a x = 0 := by
    let Q := Function.update (fun _ : Fin (r+2) => (0 : Fin 2 → ℤ)) i q
    have hSum : ∑ v, Q v = q := by simp [Q, Function.update_apply]
    apply rawColorContraction_carriesCharge G hG d _ Q _ n a x (hSum ▸ h)
    intro v
    by_cases hv : v = i
    · subst v
      simpa [Q] using hK
    · simpa [Q, hv] using hV
  simp only [sourceRGRawMarkedContraction, hSelf, hBranch, Finset.sum_const_zero, mul_zero,
    tsum_zero, add_zero]

private theorem sourceTrim_carriesCharge (D : KernelChart) (k : ℕ) (e : CoefficientRgEdge)
    (U : Raw) {q : Fin 2 → ℤ} (hU : carriesCharge q U) : carriesCharge q (D.sourceR k e U) := by
  intro n a x ha
  let R := fun b => @sourceBilinearSpatialRemainder D.sampler D.shell k (bilinear e U b)
  have hR (b : Fin 2 → Fin 4) (m : Fin 2 → JetMultiIndex) (y : Fin 2 → Pt)
      (hb : (∑ i, referenceFlavorCharge (b i)) ≠ q) : R b m y = 0 := by
    have hB : bilinear e U b = 0 := by
      funext m y
      exact hU 2 (fun i => (b i, m i)) _ hb
    unfold R sourceBilinearSpatialRemainder
    rw [hB]
    have hRow (o : remainderOutput ⁻¹' {(m, y)}) :
        @remainderCoefficient D.sampler D.shell k 0 o.val = 0 := by
      rcases o with ⟨o, _⟩
      cases o <;> simp [remainderCoefficient, carried, taylorCoefficient]
    simp only [hRow, tsum_zero]
  unfold KernelChart.sourceR sourceRGRawAdd sourceRGRawSub liftBilinear sourceRGRawSector
  rw [hU n a x ha]
  by_cases hn : n = 2
  · subst n
    simp only [dite_true, bilinear, Prod.eta, hU 2 a _ ha, sub_zero, zero_add]
    unfold sourceBilinearAlternating jetKernelOneStepAlternating
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro π _
    apply mul_eq_zero.mpr
    right
    apply hR
    simpa only [Function.comp_apply, Equiv.sum_comp π (fun i => referenceFlavorCharge (a i).1)] using ha
  · simp only [dite_eq_right hn, sub_self, add_zero]

private theorem basisSource_carriesCharge (e : CoefficientRgEdge) (u v : Fin 2) :
    carriesCharge (referenceFlavorCharge (jetBlackLabel u) + referenceFlavorCharge (jetWhiteLabel v))
      (sourceLocal e (fun a b => if a = u ∧ b = v then 1 else 0)) := by
  intro n a x ha
  unfold sourceLocal liftBilinear sourceRGRawSector
  by_cases hn : n = 2
  · subst n
    simp only [dite_true, sourceBilinearAlternating, jetKernelOneStepAlternating]
    apply mul_eq_zero.mpr
    right
    apply Finset.sum_eq_zero
    intro π _
    apply mul_eq_zero.mpr
    right
    have hπ : (∑ i, referenceFlavorCharge (a (π i)).1) ≠
        referenceFlavorCharge (jetBlackLabel u) + referenceFlavorCharge (jetWhiteLabel v) := by
      simpa only [Equiv.sum_comp π (fun i => referenceFlavorCharge (a i).1)] using ha
    simp only [Function.comp_apply]
    split_ifs with h hu
    · exfalso
      apply hπ
      rw [Fin.sum_univ_two]
      congr 1
      · have hEq : (a (π 0)).1 = jetBlackLabel u := by
          have h0 := h.1
          have h1 := hu.1
          generalize (a (π 0)).1 = l at h0 h1 ⊢
          fin_cases u <;> fin_cases l <;> simp_all [infraredLabelFlavor, jetBlackLabel]
        rw [hEq]
      · have hEq : (a (π 1)).1 = jetWhiteLabel v := by
          have h0 := h.2.1
          have h1 := hu.2
          generalize (a (π 1)).1 = l at h0 h1 ⊢
          fin_cases v <;> fin_cases l <;> simp_all [infraredLabelFlavor, jetWhiteLabel]
        rw [hEq]
    · simp
    · rfl
  · exact dite_eq_right hn

/-- A mixed-flavor insertion into separately neutral ordinary shells
cannot contribute to a diagonal output, at birth or after transport. -/
theorem Item5PrimitivePrefix.unitMatrix_diagonal_eq_zero_of_mixedInput
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (hOrd : ∀ t n (a : Fin n → JetLeg) x,
      (∑ i, referenceFlavorCharge (a i).1) ≠ 0 → B.sourcePrepared t [] n a x = 0)
    (hPair : ∀ t l m, (B.paired t).value l m ≠ 0 →
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0)
    (j k : ℕ) (hk : k ≤ j) (e : CoefficientRgEdge) (u v i : Fin 2) (huv : u ≠ v) :
    B.unitMatrix j k e (i, i) (u, v) = 0 := by
  let X := B.withUnitSource k e u v
  let q := referenceFlavorCharge (jetBlackLabel u) + referenceFlavorCharge (jetWhiteLabel v)
  have hStep (t : ℕ) (hX : carriesCharge q (X.sourcePrepared t [e])) :
      carriesCharge q (orderedField (B.paired t) (X.sourcePrepared t) [e]) := by
    rw [orderedField_singleton_eq_carry_add_marked, B.withUnitSource_sourcePrepared_nil]
    have hM := markedContraction_carriesCharge (B.paired t) (hPair t) _ _ (hOrd t) hX
    intro n a x h
    simp only [sourceRGRawAdd, hX n a x h, hM n a x h, add_zero]
  have hX (t : ℕ) (ht : k ≤ t) : carriesCharge q (X.sourcePrepared t [e]) := by
    induction t with
    | zero =>
      have h : k = 0 := by omega
      subst k
      rw [B.withUnitSource_sourcePrepared_birth hz]
      exact basisSource_carriesCharge _ _ _
    | succ t ih =>
      by_cases h : t + 1 = k
      · subst k
        rw [B.withUnitSource_sourcePrepared_birth hz]
        exact basisSource_carriesCharge _ _ _
      · have hs : k ≤ t := by omega
        rw [B.withUnitSource_sourcePrepared_succ_after_birth hs]
        change carriesCharge q (sourceRGRawNormalize _ (D.sourceR (t+1) e
          (orderedField (B.paired t) (X.sourcePrepared t) [e])))
        have hTrim := sourceTrim_carriesCharge D (t+1) e _ (hStep t (ih hs))
        intro n a x ha
        simp only [sourceRGRawNormalize, hTrim n a x ha, mul_zero]
  have hNeutral : (∑ l, referenceFlavorCharge (![jetBlackLabel i, jetWhiteLabel i] l)) ≠ q := by
    fin_cases i <;> fin_cases u <;> fin_cases v <;> first | exact (huv rfl).elim | decide
  have hRead : X.bilinearRead j e i i = 0 := by
    rw [bilinearRead, item5_bilinearSymbol_zero]
    trans ∑' _ : Fin 2 → Pt, (0 : ℂ)
    · apply tsum_congr
      intro x
      exact hStep j (hX j hk) 2 _ _ hNeutral
    · exact tsum_zero
  rw [B.unitMatrix_apply]
  change (X.bilinearRead j e i i - _) / _ = 0
  have hNot : ¬ (j = k ∧ i = u ∧ i = v) :=
    fun h => huv (h.2.1.symm.trans h.2.2)
  simp [hRead, hNot]

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- On the oriented restored reference run, the mixed input slots satisfy the signed limit by separate flavor conservation. -/
theorem routeBRestoredUnit_mixedInput_tendsto
    (A : AdaptedInfraredCutoffData) (b g : ℝ) (c : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin)
    (hSupport : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0)
    (hGuard : ∀ t, 1 + routeBReferenceIncoming (physicalNativeShellChart A) g t ≠ 0)
    (r : Fin 3) (j k : ℕ) (hk : k ≤ j) (i u v : Fin 2) (huv : u ≠ v) :
    let D := physicalNativeShellChart A
    let B := (routeBRestoreInitialOrdinaryQuartic A g
      (routeBOrientedTaylorRun A b g c V hfin)).toPrimitive
    let w := packet7C3Chirality (referenceLatticeOrientedFlavor D i)
    Tendsto (fun L : ℝ => if (u,v) = (i,i) then nativeBirthColumn D g w L j k else 0)
      atTop (𝓝 (B.unitMatrix j k (0,r) (i,i) (u,v))) := by
  intro D B w
  have hOrd t n a x ha := routeBRestoredInitialOrdinaryQuartic_prepared_neutral_of_orderSupport
    A b g c V hfin hSupport hGuard t [] n a x ha
  have hPair t l m (hm : (B.paired t).value l m ≠ 0) :
      referenceFlavorCharge l.1.1 + referenceFlavorCharge m.1.1 = 0 := by
    change ((routeBOrientedTaylorRun A b g c V hfin).toPrimitive.paired t).value l m ≠ 0 at hm
    rw [(routeBOrientedTaylorRun_paired_eq_nativeShell A b g c V hfin t (hGuard t)).1] at hm
    exact sourceRGShellPairing_referenceFlavorCharge D _ l m hm
  have hNe : (u,v) ≠ (i,i) := fun h => huv ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm)
  rw [B.unitMatrix_diagonal_eq_zero_of_mixedInput rfl hOrd hPair j k hk (0,r) u v i huv]
  simpa only [ite_eq_right hNe] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
