-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentQuarticVertex
public import TiltedIsing.Impl.Reference.GMT17NativeChartNormalization
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFastEntry
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFast
import all TiltedIsing.Impl.Reference.GMT17NativeChartPacketFourier
import TiltedIsing.Impl.Reference.GMT17PrintedSecondLocalTadpole
import all TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarrySymbol
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFreshFibreNormalization
import TiltedIsing.Impl.RG.JetKernelCanonicalLocal
import TiltedIsing.Impl.RG.JetKernelOneStepWickDatumClasses
import all TiltedIsing.Impl.RG.CoefficientRgShellControlGeneric
import TiltedIsing.Impl.RG.JetKernelLowTranslation
import Mathlib.Tactic

/-! # The same-site cancellation in the sampled fresh unary row -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem freshQuartic_degree (D : InfraredShellData) (j : ℕ) (w : ℂ)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Position) (hn : n ≠ 4) :
    (preparedParentPrintedQuarticKernel D j w).value n α x = 0 := by
  have hE : (preparedParentCarryKernel (chartCellSamplingRadius D j) w).value n α x = 0 := by
    apply JetKernel.ofRelative_support_pred _ _ (fun {m} _ => m = 4) (by intros; rfl) ?_
      n α x hn
    intro m a u hm
    have h : m ≠ 3 := by omega
    simp [preparedParentCarryRelative, h]
  change (jetLocalQuartic chartCellFermi (w / 2)).value n α x + _ = 0
  rw [hE, add_zero]
  simp [jetLocalQuartic, JetKernel.onsite, hn]

/-- Every genuine fresh unary address is zero outside degree two. If
its selected input degree is different from four, it is zero also in
degree two. Thus the only signed spatial sum to perform has one fast pair. -/
theorem printedPreparedFreshSelf_value_zero_of_degree_ne
    (D : InfraredShellData) (j : ℕ) (h : Hist j) (w : ℂ)
    (i : JetKernelOneStepCanonicalSelfIndex)
    (n : ℕ) (α : Fin n → JetLeg) (x : Fin n → Position)
    (hn : n ≠ 2 ∨ (i.datum.family.words 0).length ≠ 4) :
    (JetKernel.oneStepCanonicalSelf ((chartTwoStartUnitCandidate D).pair h)
      i (preparedParentPrintedQuarticKernel D j w)).value n α x = 0 := by
  let g : JetKernelOneStepPairingData chartCellFermi := (chartTwoStartUnitCandidate D).pair h
  let K := preparedParentPrintedQuarticKernel D j w
  let d := i.datum
  by_cases he : n = d.external
  swap
  · exact jetCanonicalSelf_value_eq_zero_of_ne g i K n α x he
  subst n
  change (JetKernel.oneStepColorContraction g 1 d (fun _ => K)).value _ α x = 0
  rw [JetKernel.oneStepColorContraction_value]
  have ht := jetKernelOneStep_single_word_length d.family
  change (d.family.words 0).length = d.pairs + d.pairs + d.external at ht
  have hpair := i.pairs_pos
  have hret := d.nonconstant
  change 0 < d.pairs at hpair
  change 2 ≤ d.external at hret
  have hlen : (d.family.words 0).length ≠ 4 := by
    rcases hn with hn | hn
    · omega
    · exact hn
  have hinput (z) :
      jetKernelOneStepInputProduct d.family
        (jetKernelOneStepMaskedInput d.family d.mask (fun _ => K)) z = 0 := by
    rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
    unfold jetKernelOneStepMaskedInput
    split
    · exact freshQuartic_degree D j w _ _ _ hlen
    · rfl
  simp [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
    jetKernelOneStepNormalizedContraction, jetKernelOneStepContraction, hinput]

/-- The sampled fast line of a same-site native pair has zero signed
sum, with the two original sampling occurrences still distinct. -/
theorem printedPreparedPhysicalFastEntry_sameSite_hasSum_zero (D : InfraredShellData)
    {j : ℕ} (hj : 1 ≤ j) (h : Hist j) (z : ℝ) (hr : KernelChart.z h = (z : ℂ))
    (hz : ‖(z : ℂ)‖ < 1) (α β : Fin 4) (ha : α.val % 2 = 0) (hb : β.val % 2 = 1)
    (x : Position) :
    let d := chartCellSamplingRadius D j
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    HasSum (fun a : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      preparedParentCellSample d (preparedParentChargeCellSite α x) a.1 *
        preparedParentCellSample d (preparedParentChargeCellSite β x) a.2 *
        g ((α, JetMultiIndex.zero), (a.1 0, a.1 1))
          ((β, JetMultiIndex.zero), (a.2 0, a.2 1))) 0 := by
  intro d g
  have hh : ‖KernelChart.z h‖ < 1 := hr ▸ hz
  have hs := preparedParentPhysicalFastEntry_hasSum D hj h hh α β ha hb x x
  dsimp only at hs
  rw [hr, chartChargeFourierLine_eq_plane_of_norm_lt_one j hz, chartChargeCovariance_eq] at hs
  have hzero (γ : Fin 4) : planeCovariance j (z : ℂ) (x, γ) (x, γ) = 0 :=
    dressedLine_sameSite_eq_zero j hz x γ γ
  simp only [hzero, mul_zero, ite_self] at hs
  exact hs

/-- For the actual sampled fresh quartic, perform the signed sum over
the two white offsets with the fast line already inserted. The fast
white leg is evaluated at the original black site, so either choice of
white slot has zero contraction. -/
theorem printedPreparedFreshSelf_whiteRow_hasSum_zero (D : InfraredShellData)
    (j : ℕ) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (w : ℂ) (t : Position) (ω : Fin 2)
    (φ : JetLowFunction (chartCellSamplingRadius D j) (jetWhiteLabel (1 - ω))) :
    let K := preparedParentPrintedQuarticKernel D j w
    let g := (chartTwoStartUnitCandidate D).pair h
    let f (x : Position) :=
      g.value (chartZeroJetSite (jetBlackLabel ω) t) (chartZeroJetSite (jetWhiteLabel ω) (t - x))
    HasSum (fun xy : Position × Position =>
      K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
        (if ω = 0 then f xy.1 * φ.value (jetShellSite (t - xy.2))
         else φ.value (jetShellSite (t - xy.1)) * f xy.2)) 0 := by
  intro K g f
  let z := KernelChart.z h
  let v := preparedParentCarryWhiteOffset
  let W := fastLow D j hj z hz ω (jetWhiteLabel ω)
  let L := W.translate (-jetShellSite t)
  have hvalue (u : ℂ) : L.value u = chartOrientedFourierLine j z ω
      ((jetShellSite t).re - u.re, (jetShellSite t).im - u.im) := by
    have hsign : jetLabelSign (jetWhiteLabel ω) = -1 := by fin_cases ω <;> rfl
    rw [show L = W.translate (-jetShellSite t) from rfl, JetLowFunction.translate_value]
    change (fastLow D j hj z hz ω (jetWhiteLabel ω)).value (-jetShellSite t + u) = _
    rw [fastLow_value, hsign]
    congr 1
    apply Prod.ext <;> simp <;> ring
  have hline (x : Position) : f x = L.value (jetShellSite (t - x)) := by
    rw [hvalue]
    have ha : (jetBlackLabel ω).val % 2 = 0 := by fin_cases ω <;> rfl
    have hb : (jetWhiteLabel ω).val % 2 = 1 := by fin_cases ω <;> rfl
    have hc : infraredLabelFlavor (jetBlackLabel ω) = ω := by fin_cases ω <;> rfl
    have hd : infraredLabelFlavor (jetWhiteLabel ω) = ω := by fin_cases ω <;> rfl
    change ((chartCellCandidate D).pair h).value ((jetBlackLabel ω, JetMultiIndex.zero), t)
      ((jetWhiteLabel ω, JetMultiIndex.zero), t - x) = _
    rw [preparedParentCellFastPairing_eq D h hz _ _ ha hb, hc, hd, ite_eq_left rfl]
    rfl
  have hc : ((jetShellSite t).re - (jetShellSite t + v).re,
      (jetShellSite t).im - (jetShellSite t + v).im) =
      chartChargeCoordinate (jetBlackLabel ω) 0 - chartChargeCoordinate (jetWhiteLabel ω) 0 := by
    fin_cases ω <;> apply Prod.ext <;>
      simp [v, preparedParentCarryWhiteOffset, chartChargeCoordinate, chartCellMomentum,
        jetBlackLabel, jetWhiteLabel]
  have hcov : planeCovariance j z (0, chartFirstMajorana ω) (0, chartFirstMajorana ω) = 0 := by
    have hskew := planeCovariance_skew_of_norm_lt_one j hz (0, chartFirstMajorana ω)
      (0, chartFirstMajorana ω)
    change planeCovariance j z (0, chartFirstMajorana ω) (0, chartFirstMajorana ω) =
      -planeCovariance j z (0, chartFirstMajorana ω) (0, chartFirstMajorana ω) at hskew
    linear_combination hskew / 2
  have hzero : L.value (jetShellSite t + v) = 0 := by
    rw [hvalue, hc, chartOrientedFourierLine_eq_plane, hcov, mul_zero]
  by_cases hω : ω = 0
  · subst ω
    simp only [hline, ite_true]
    have hs := preparedParentPrintedQuarticKernel_hasSum_whitePair D j le_rfl w t L φ
    change HasSum (fun xy : Position × Position =>
      K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
        (L.value (jetShellSite (t - xy.1)) * φ.value (jetShellSite (t - xy.2))))
      (w / 2 * (L.value (jetShellSite t + v) * φ.value (jetShellSite t + v))) at hs
    rw [hzero, zero_mul, mul_zero] at hs
    exact hs
  · have hω' : ω = 1 := by
      apply Fin.ext
      have hpos : ω.val ≠ 0 := fun he => hω (Fin.ext he)
      have hlt := ω.isLt
      change ω.val = 1
      omega
    subst ω
    simp only [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), hline]
    have hs := preparedParentPrintedQuarticKernel_hasSum_whitePair D j le_rfl w t φ L
    change HasSum (fun xy : Position × Position =>
      K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
        (φ.value (jetShellSite (t - xy.1)) * L.value (jetShellSite (t - xy.2))))
      (w / 2 * (φ.value (jetShellSite t + v) * L.value (jetShellSite t + v))) at hs
    rw [hzero, mul_zero, mul_zero] at hs
    exact hs

/-- The fresh unary spatial sum on the canonical word, with both
retained packets and the actual same-flavor fast line in the summand.
The complete spatial sum retains the common black anchor until the
signed white-offset pairing is evaluated. -/
theorem printedPreparedFreshSelf_spatial_hasSum_zero_of_summable (D : InfraredShellData)
    (j : ℕ) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (w : ℂ) (ω : Fin 2)
    (φ : JetLowFunction (chartCellSamplingRadius D j) (jetWhiteLabel (1 - ω)))
    (ψ : JetLowFunction (chartCellSamplingRadius D j) (jetBlackLabel (1 - ω))) :
    let K := preparedParentPrintedQuarticKernel D j w
    let g := (chartTwoStartUnitCandidate D).pair h
    let F (x : Fin 4 → Position) := K.value 4 jetQuarticWord x *
      (if ω = 0 then
        g.value (chartZeroJetSite (jetBlackLabel ω) (x 0))
          (chartZeroJetSite (jetWhiteLabel ω) (x 1)) * φ.value (jetShellSite (x 3))
       else
         φ.value (jetShellSite (x 1)) *
           g.value (chartZeroJetSite (jetBlackLabel ω) (x 2))
             (chartZeroJetSite (jetWhiteLabel ω) (x 3))) *
      ψ.value (jetShellSite (x 0))
    Summable F → HasSum F 0 := by
  intro K g F hF
  let e (u : Position × (Position × Position)) (i : Fin 4) :=
    (preparedParentCarryTuple u.2).val i + u.1
  have he : Function.Injective e := by
    rintro ⟨t, x, y⟩ ⟨t', x', y'⟩ h
    have ht : t = t' := by simpa [e, preparedParentCarryTuple] using congrFun h 0
    subst t'
    have hx : x = x' := by simpa [e, preparedParentCarryTuple] using congrFun h 1
    have hy : y = y' := by simpa [e, preparedParentCarryTuple] using congrFun h 3
    simp [hx, hy]
  have hr : Function.support F ⊆ Set.range e := by
    intro x hx
    have hh : x 2 = x 0 := by
      by_contra hn
      exact hx (by simp [F, K, freshQuartic_value_zero_of_black_ne D j w x hn])
    refine ⟨(x 0, x 0 - x 1, x 0 - x 3), funext fun i => ?_⟩
    fin_cases i <;> simp [e, preparedParentCarryTuple, hh, sub_eq_add_neg, add_comm]
  have hs : Summable (fun u => F (e u)) := hF.comp_injective he
  have hrow (t : Position) : (∑' xy : Position × Position, F (e (t, xy))) = 0 := by
    let f (x : Position) := g.value (chartZeroJetSite (jetBlackLabel ω) t)
      (chartZeroJetSite (jetWhiteLabel ω) (t - x))
    have h := printedPreparedFreshSelf_whiteRow_hasSum_zero D j hj h hz w t ω φ
    change HasSum (fun xy : Position × Position =>
      K.value 4 jetQuarticWord (preparedParentCarryTuple xy).val *
        (if ω = 0 then f xy.1 * φ.value (jetShellSite (t - xy.2))
         else φ.value (jetShellSite (t - xy.1)) * f xy.2)) 0 at h
    have hrow := h.mul_right (ψ.value (jetShellSite t))
    rw [zero_mul] at hrow
    exact (hrow.congr_fun fun xy => by
      have hk := K.translate 4 jetQuarticWord (preparedParentCarryTuple xy).val t
      rw [jetQuarticWord_momentum] at hk
      simp only [renormalizedLatticeCharacter, sourceMomentumDot,
        Prod.fst_zero, Prod.snd_zero, zero_mul, zero_add, Complex.ofReal_zero,
        mul_zero, Complex.exp_zero, mul_one] at hk
      change K.value 4 jetQuarticWord (e (t, xy)) = _ at hk
      have h₀ : e (t, xy) 0 = t := by simp [e, preparedParentCarryTuple]
      have h₁ : e (t, xy) 1 = t - xy.1 := by
        change -xy.1 + t = t - xy.1
        abel
      have h₂ : e (t, xy) 2 = t := by simp [e, preparedParentCarryTuple]
      have h₃ : e (t, xy) 3 = t - xy.2 := by
        change -xy.2 + t = t - xy.2
        abel
      simp only [F, f, hk, h₀, h₁, h₂, h₃]).tsum_eq
  have hsum : (∑' x, F x) = 0 := by
    rw [← he.tsum_eq hr, hs.tsum_prod' (fun t => hs.prod_factor t)]
    simp only [hrow, tsum_zero]
  exact hsum ▸ hF.hasSum

private theorem freshQuartic_value_eq_zero_of_no_perm
    (D : InfraredShellData) (j : ℕ) (w : ℂ) (a : Fin 4 → JetLeg)
    (x : Fin 4 → Position) (hn : ∀ π : Equiv.Perm (Fin 4), a ∘ π ≠ jetQuarticWord) :
    (preparedParentPrintedQuarticKernel D j w).value 4 a x = 0 := by
  have hδ : jetWordDelta jetQuarticWord a = 0 := by
    by_contra h
    obtain ⟨π, hπ⟩ := jetWordDelta_nonzero _ _ h
    exact hn π hπ
  have hc : (preparedParentCarryKernel (chartCellSamplingRadius D j) w).value 4 a x = 0 := by
    change jetAntisymmetrize
      (jetRestoreRelative chartCellFermi
        (preparedParentCarryRelative (chartCellSamplingRadius D j) w)) 4 a x = 0
    unfold jetAntisymmetrize
    simp [jetRestoreRelative, preparedParentCarryRelative, hn]
  change (jetLocalQuartic chartCellFermi (w / 2)).value 4 a x + _ = 0
  rw [hc, add_zero, jetLocalQuartic, JetKernel.onsite_value]
  simp [hδ]

private theorem remainingFreshLabels (ρ : Equiv.Perm (Fin 4)) (ω : Fin 2)
    (h₀ : ρ 0 = jetBlackLabel ω) (h₁ : ρ 1 = jetWhiteLabel ω) :
    (ρ 2 = jetBlackLabel (1 - ω) ∧ ρ 3 = jetWhiteLabel (1 - ω)) ∨
      (ρ 2 = jetWhiteLabel (1 - ω) ∧ ρ 3 = jetBlackLabel (1 - ω)) := by
  have neq (i j : Fin 4) (h : i ≠ j) : ρ i ≠ ρ j := fun e => h (ρ.injective e)
  have h20 := neq 2 0 (by decide)
  have h21 := neq 2 1 (by decide)
  have h30 := neq 3 0 (by decide)
  have h31 := neq 3 1 (by decide)
  have h23 := neq 2 3 (by decide)
  rw [h₀] at h20 h30
  rw [h₁] at h21 h31
  fin_cases ω <;>
    simp only [jetBlackLabel, jetWhiteLabel] at * <;>
    have h2 : (ρ 2).val < 4 := (ρ 2).isLt
  all_goals
    have h3 : (ρ 3).val < 4 := (ρ 3).isLt
    revert h20 h21 h30 h31 h23 h2 h3
    generalize ρ 2 = a
    generalize ρ 3 = b
    fin_cases a <;> fin_cases b <;> decide

/-- The signed one-pair spatial sum vanishes in every ordering of the
four original labelled occurrences. The first two slots are the
canonical fast slots and the last two are the retained slots. -/
theorem printedPreparedFreshSelf_orderedSpatial_hasSum_zero_of_summable
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j)
    (hz : ‖KernelChart.z h‖ < 1) (w : ℂ)
    (a : Fin 4 → JetLeg) (σ : Equiv.Perm (Fin 4)) (π : Equiv.Perm (Fin 2))
    (φ : JetLowFamily (chartCellSamplingRadius D j) 2) :
    let K := preparedParentPrintedQuarticKernel D j w
    let g := (chartTwoStartUnitCandidate D).pair h
    let F (x : Fin 4 → Position) :=
      K.value 4 (a ∘ σ) (x ∘ σ) * g.value (a 0, x 0) (a 1, x 1) *
        (φ.jetValue (π 0) (a 2) (x 2) * φ.jetValue (π 1) (a 3) (x 3))
    Summable F → HasSum F 0 := by
  classical
  intro K g F hF
  by_cases ha : ∃ e : Equiv.Perm (Fin 4), a ∘ e = jetQuarticWord
  swap
  · apply (hasSum_zero : HasSum (fun _ : Fin 4 → Position => (0 : ℂ)) 0).congr_fun
    intro x
    have hv : K.value 4 (a ∘ σ) (x ∘ σ) = 0 :=
      freshQuartic_value_eq_zero_of_no_perm D j w _ _
        (fun e he => ha ⟨e.trans σ, he⟩)
    simp only [F, hv, zero_mul]
  obtain ⟨e, he⟩ := ha
  let ρ := e.symm
  have halabel (i : Fin 4) : a i = (ρ i, JetMultiIndex.zero) := by
    have h := congrFun he (e.symm i)
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, jetQuarticWord, ρ] using h
  by_cases hmask : (ρ 0).val % 2 = 0 ∧ (ρ 1).val % 2 = 1 ∧
    infraredLabelFlavor (ρ 0) = infraredLabelFlavor (ρ 1)
  swap
  · apply (hasSum_zero : HasSum (fun _ : Fin 4 → Position => (0 : ℂ)) 0).congr_fun
    intro x
    have hg : g.value (a 0, x 0) (a 1, x 1) = 0 := by
      rw [halabel, halabel]
      change jetKernelOneStepShellPairing _ ((ρ 0, JetMultiIndex.zero), x 0)
        ((ρ 1, JetMultiIndex.zero), x 1) = 0
      exact ite_eq_right hmask
    simp only [F, hg, mul_zero, zero_mul]
  let ω := infraredLabelFlavor (ρ 0)
  have h₀ : ρ 0 = jetBlackLabel ω := jetLabel_even_eq_black _ hmask.1
  have h₁ : ρ 1 = jetWhiteLabel ω :=
    (jetLabel_odd_eq_white _ hmask.2.1).trans (congrArg _ hmask.2.2.symm)
  let E := Equiv.arrowCongr e (Equiv.refl Position)
  let θ := σ.trans ρ
  have hX (y : Fin 4 → Position) (i : Fin 4) : E y i = y (ρ i) := rfl
  have hK (y : Fin 4 → Position) :
      K.value 4 (a ∘ σ) ((E y) ∘ σ) =
        (Equiv.Perm.sign θ : ℂ) * K.value 4 jetQuarticWord y := by
    have hk := K.antisymmetric 4 jetQuarticWord y θ
    rw [show jetQuarticWord ∘ θ = a ∘ σ by
      funext i
      exact (halabel (σ i)).symm, show y ∘ θ = E y ∘ σ by rfl] at hk
    exact hk
  apply E.hasSum_iff.mp
  let c : ℂ := Equiv.Perm.sign θ
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact_mod_cast (Equiv.Perm.sign θ).ne_zero
  have htest (i : Fin 2) (l : Fin 4) (x : Position) :
      φ.jetValue i (l, JetMultiIndex.zero) x = (φ i l).value (jetShellSite x) := by
    simp [JetLowFamily.jetValue, JetLowFunction.jet_zero, jetShellSite]
  have hω : ω = 0 ∨ ω = 1 := (by decide : ∀ o : Fin 2, o = 0 ∨ o = 1) ω
  have hf (u v : Fin 2) (huv : u ≠ v)
      (hb : ρ (if u = 0 then 2 else 3) = jetBlackLabel (1 - ω))
      (hw : ρ (if v = 0 then 2 else 3) = jetWhiteLabel (1 - ω)) :
      HasSum (F ∘ E) 0 := by
    let B := φ (π u) (jetBlackLabel (1 - ω))
    let W := φ (π v) (jetWhiteLabel (1 - ω))
    let G (y : Fin 4 → Position) := K.value 4 jetQuarticWord y *
      (if ω = 0 then
        g.value (chartZeroJetSite (jetBlackLabel ω) (y 0))
          (chartZeroJetSite (jetWhiteLabel ω) (y 1)) * W.value (jetShellSite (y 3))
       else
         W.value (jetShellSite (y 1)) *
           g.value (chartZeroJetSite (jetBlackLabel ω) (y 2))
             (chartZeroJetSite (jetWhiteLabel ω) (y 3))) *
      B.value (jetShellSite (y 0))
    have hrow (y : Fin 4 → Position) : (F ∘ E) y = c * G y := by
      by_cases hblk : y 2 = y 0
      swap
      · have H := freshQuartic_value_zero_of_black_ne D j w y hblk
        simp only [Function.comp_apply, F, hK, G, K, H, mul_zero, zero_mul]
      simp only [Function.comp_apply, F, hK, hX, halabel, h₀, h₁, htest, G, chartZeroJetSite]
      fin_cases u <;> fin_cases v
      · exact False.elim (huv rfl)
      · change ρ 2 = jetBlackLabel (1 - ω) at hb
        change ρ 3 = jetWhiteLabel (1 - ω) at hw
        rw [hb, hw]
        rcases hω with ho | ho <;>
          norm_num [B, W, ho, jetBlackLabel, jetWhiteLabel, hblk, c] <;> ring
      · change ρ 3 = jetBlackLabel (1 - ω) at hb
        change ρ 2 = jetWhiteLabel (1 - ω) at hw
        rw [hb, hw]
        rcases hω with ho | ho <;>
          norm_num [B, W, ho, jetBlackLabel, jetWhiteLabel, hblk, c] <;> ring
      · exact False.elim (huv rfl)
    have hm : Summable (fun y => c * G y) :=
      (hF.comp_injective E.injective).congr hrow
    have hG : Summable G := (summable_mul_left_iff hc).mp hm
    have hZ := printedPreparedFreshSelf_spatial_hasSum_zero_of_summable D j hj h hz w ω W B hG
    have hscaled : HasSum (fun y => c * G y) 0 := by
      simpa only [mul_zero] using hZ.mul_left c
    exact hscaled.congr_fun hrow
  rcases remainingFreshLabels ρ ω h₀ h₁ with ⟨hb, hw⟩ | ⟨hw, hb⟩
  · exact hf 0 1 (by decide) (by simpa using hb) (by simpa using hw)
  · exact hf 1 0 (by decide) (by simpa using hb) (by simpa using hw)

private theorem freshOnePair_wickTerm_tsum_eq_zero
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j)
    (hz : ‖KernelChart.z h‖ < 1) (w : ℂ)
    (a : GaussianOccurrenceFamily (Fin 1) (1 + 1 + 2))
    (mask : (i : Fin 1) → (Fin (a.words i).length → JetLeg) → Prop)
    (ω : Equiv.Perm (Fin 1)) (π : Equiv.Perm (Fin 2))
    (φ : JetLowFamily (chartCellSamplingRadius D j) 2) :
    let K := preparedParentPrintedQuarticKernel D j w
    let g := (chartTwoStartUnitCandidate D).pair h
    let f (v : Fin 4 → JetLeg × Position) :=
      jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask (fun _ => K)) ω v *
        ∏ i : Fin 2, φ.jetValue (π i) (v (Fin.natAdd 2 i)).1 (v (Fin.natAdd 2 i)).2
    Summable f → (∑' v, f v) = 0 := by
  classical
  intro K g f hf
  have hperm : (a.words 0).Perm (List.finRange 4) := by
    simpa [Fin.sort_univ, List.finRange] using a.partition
  let σ := gaussianOccurrencePermutation (a.words 0) hperm
  have hlen : (a.words 0).length = 4 := jetKernelOneStep_single_word_length a
  have hslot (i : Fin (a.words 0).length) : (a.words 0).get i = σ (Fin.cast hlen i) := by
    change _ = (a.words 0).get (Fin.cast hlen.symm (Fin.cast hlen i))
    simp
  let E : ((Fin 4 → JetLeg) × (Fin 4 → Position)) ≃ (Fin 4 → JetLeg × Position) :=
    { toFun := fun u i => (u.1 i, u.2 i)
      invFun := fun v => ((fun i => (v i).1), fun i => (v i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hconn : (diracWickContractionGraph a.blackVertex a.whiteVertex ω).reachableSetoid = ⊤ := by
    ext u v
    have h : u = v := Subsingleton.elim _ _
    subst v
    simp
  have hwick (v : Fin 4 → JetLeg × Position) :
      gaussianMomentCoefficient (jetKernelOneStepCovariance g.value
        (fun i => v (Fin.castAdd 2 i))) ω = g.value (v 0) (v 1) := by
    have hω : ω = 1 := Subsingleton.elim _ _
    subst ω
    simp only [gaussianMomentCoefficient, Equiv.Perm.sign_one, Units.val_one,
      Int.cast_one, Fin.prod_univ_one, one_mul]
    rfl
  have hcast {n : ℕ} (hn : n = 4) (α : Fin 4 → JetLeg) (x : Fin 4 → Position) :
      K.value n (α ∘ Fin.cast hn) (x ∘ Fin.cast hn) = K.value 4 α x := by
    subst n
    rfl
  let Q (α : Fin 4 → JetLeg) (x : Fin 4 → Position) :=
    K.value 4 (α ∘ σ) (x ∘ σ) *
      g.value (α 0, x 0) (α 1, x 1) *
        (φ.jetValue (π 0) (α 2) (x 2) * φ.jetValue (π 1) (α 3) (x 3))
  have hrow (α : Fin 4 → JetLeg) (x : Fin 4 → Position) :
      f (E (α, x)) = if mask 0 ((α ∘ σ) ∘ Fin.cast hlen) then Q α x else 0 := by
    have hinput :
        jetKernelOneStepInputProduct a (jetKernelOneStepMaskedInput a mask (fun _ => K))
          (E (α, x)) =
          if mask 0 ((α ∘ σ) ∘ Fin.cast hlen) then K.value 4 (α ∘ σ) (x ∘ σ) else 0 := by
      rw [jetKernelOneStepInputProduct, Fin.prod_univ_one]
      unfold jetKernelOneStepMaskedInput
      change (if mask 0 (fun i => α ((a.words 0).get i)) then
        K.value (a.words 0).length (fun i => α ((a.words 0).get i))
          (fun i => x ((a.words 0).get i)) else 0) = _
      simp only [hslot]
      change (if mask 0 ((α ∘ σ) ∘ Fin.cast hlen) then
        K.value (a.words 0).length ((α ∘ σ) ∘ Fin.cast hlen)
          ((x ∘ σ) ∘ Fin.cast hlen) else 0) = _
      rw [hcast]
    change jetWickMatchingTerm a g.value (jetKernelOneStepMaskedInput a mask (fun _ => K)) ω
      (E (α, x)) * (∏ i : Fin 2, φ.jetValue (π i)
        (α (Fin.natAdd 2 i)) (x (Fin.natAdd 2 i))) = _
    rw [Fin.prod_univ_two]
    unfold jetWickMatchingTerm
    rw [hinput, ite_eq_left hconn, hwick]
    split <;> simp only [Q, E, Equiv.coe_fn_mk, zero_mul] <;> rfl
  have hs : Summable (fun u => f (E u)) := hf.comp_injective E.injective
  have hzero (α : Fin 4 → JetLeg) : (∑' x, f (E (α, x))) = 0 := by
    by_cases hm : mask 0 ((α ∘ σ) ∘ Fin.cast hlen)
    · have hQ : Summable (Q α) := (hs.prod_factor α).congr (fun x => by rw [hrow, ite_eq_left hm])
      have h := printedPreparedFreshSelf_orderedSpatial_hasSum_zero_of_summable D j hj h hz
        w α σ π φ hQ
      exact (h.congr_fun fun x =>
        (by rw [hrow, ite_eq_left hm] : f (E (α, x)) = Q α x)).tsum_eq
    · simp only [hrow, hm, ite_false, tsum_zero]
  rw [← E.tsum_eq f, hs.tsum_prod' (fun α => hs.prod_factor α)]
  simp only [hzero, tsum_zero]

end TiltedIsing.Impl.Reference.GMT17Printed
