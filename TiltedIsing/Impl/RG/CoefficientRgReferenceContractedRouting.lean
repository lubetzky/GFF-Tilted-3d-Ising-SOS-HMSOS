-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceContractedSpectralWeights
public import TiltedIsing.Impl.RG.JetKernelSymbolPermutation
public import TiltedIsing.Impl.RG.JetKernelSymbolClasses
import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Tactic

/-! # Momentum routing through a signed inherited endpoint -/

public section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG

private theorem shellPhase_eq_occurrencePhase (a : Fin 4) (q : ℂ) (x : ℤ × ℤ) :
    jetShellPhase a q (jetShellSite x) = Complex.exp
      (Complex.I * ((jetLabelSign a * momentumPairing (q.re, q.im) (rgIntegerDisplacement x) : ℝ) : ℂ)) := by
  simp [jetShellPhase, jetShellSite, momentumPairing, rgIntegerDisplacement, Complex.mul_re, mul_comm]

/-- Route each contraction momentum into its original black and white
occurrences. The signed shell phases combine with the retained external
phase to give the ordinary Fourier phase of the full ordered word.
The occurrence equivalence records positions and carries no additional
fermionic sign (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem jetSymbolPhase_wickRouting {T E : Type*} [Fintype T] [Fintype E] {n : ℕ}
    (π : (T ⊕ (E ⊕ E)) ≃ Fin n) (a : Fin n → Fin 4)
    (w : E → Fin 2) (p : T → ℝ × ℝ) (q : E → ℂ) (x : Fin n → ℤ × ℤ)
    (hb : ∀ e, a (π (Sum.inr (Sum.inl e))) = jetBlackLabel (w e))
    (hw : ∀ e, a (π (Sum.inr (Sum.inr e))) = jetWhiteLabel (w e)) :
    let k := Sum.elim p (Sum.elim (fun e => ((q e).re, (q e).im))
      (fun e => ((q e).re, (q e).im))) ∘ π.symm
    jetSymbolPhase a k x =
      (∏ t, Complex.exp (Complex.I * ((jetLabelSign (a (π (Sum.inl t))) *
        momentumPairing (p t) (rgIntegerDisplacement (x (π (Sum.inl t)))) : ℝ) : ℂ))) *
      ∏ e, jetShellPhase (jetBlackLabel (w e)) (q e)
        (jetShellSite (x (π (Sum.inr (Sum.inl e))) - x (π (Sum.inr (Sum.inr e))))) := by
  intro k
  unfold jetSymbolPhase
  push_cast
  rw [Finset.mul_sum, Complex.exp_sum]
  rw [← Equiv.prod_comp π (fun i => Complex.exp (Complex.I *
    ((jetLabelSign (a i) : ℂ) * (momentumPairing (k i) (rgIntegerDisplacement (x i)) : ℂ))))]
  simp only [Fintype.prod_sum_type, k, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, hb, hw]
  rw [← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro e _
  simp only [← Complex.ofReal_mul, ← shellPhase_eq_occurrencePhase]
  apply jetShellPhase_black_white

/-- Route the retained and paired momenta in a specified derivative
word of an inherited endpoint. The spectral integral uses the actual
pinned coefficient Fourier series and both differentiated shell factors.
The incoming norm budget gives its absolute summability, with no
restriction on the order of the retained legs (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.FiniteAt.contractedWord_tsum_eq_routedIntegral
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {T E : Type*} [Fintype T] [Fintype E] (n : ℕ) (a : Fin (n + 2) → JetLeg)
    (π : (T ⊕ (E ⊕ E)) ≃ Fin (n + 2))
    (u : T → ℝ × ℝ) (f : E → Fin 2 → ℂ → ℂ) (w : E → Fin 2)
    (hb : ∀ e, (a (π (Sum.inr (Sum.inl e)))).1 = jetBlackLabel (w e))
    (hw : ∀ e, (a (π (Sum.inr (Sum.inr e)))).1 = jetWhiteLabel (w e)) :
    let b (e : E) := π (Sum.inr (Sum.inl e))
    let c (e : E) := π (Sum.inr (Sum.inr e))
    let F (e : E) (q : ℂ) :=
      jetLegMultiplier (jetBlackLabel (w e)) (a (b e)).2 (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel (w e)) (a (c e)).2 (q.re, q.im) * f e (w e) q
    let k (q : E → ℂ) := Sum.elim u (Sum.elim (fun e => ((q e).re, (q e).im))
      (fun e => ((q e).re, (q e).im))) ∘ π.symm
    let P (x : RGAnchoredPositionTuple (n + 1)) := ∏ t, Complex.exp (Complex.I *
      ((jetLabelSign (a (π (Sum.inl t))).1 *
        momentumPairing (u t) (rgIntegerDisplacement (x.val (π (Sum.inl t)))) : ℝ) : ℂ))
    (∀ e, Integrable (F e)) →
    (∑' x, (K.value (n + 2) a x.val * P x) *
      ∏ e, jetShellMultiplierJets (f e) (a (b e)).2 (a (c e)).2 (w e) (x.val (b e) - x.val (c e))) =
      ∫ q : E → ℂ, (∏ e, F e (q e)) *
        ∑' x : RGAnchoredPositionTuple (n + 1),
          K.value (n + 2) a x.val * jetSymbolPhase (fun i => (a i).1) (k q) x.val := by
  intro b c F k P hF
  have hP (x : RGAnchoredPositionTuple (n + 1)) : ‖P x‖ = 1 := by
    simp [P, norm_prod, Complex.norm_exp]
  have hsum : Summable (fun x : RGAnchoredPositionTuple (n + 1) =>
      ‖K.value (n + 2) a x.val * P x‖) := by
    simpa only [norm_mul, hP, mul_one] using hK.pinned_summable hκ hρ hs n a
  rw [coefficientRgReferenceContractedWeight_tsum_eq_integral (fun x => K.value (n + 2) a x.val * P x)
    hsum f w (fun e => (a (b e)).2) (fun e => (a (c e)).2) (fun x e => x.val (b e) - x.val (c e)) hF]
  apply integral_congr_ae
  filter_upwards with q
  congr 1
  apply tsum_congr
  intro x
  rw [jetSymbolPhase_wickRouting π (fun i => (a i).1) w u q x.val hb hw]
  exact mul_assoc _ _ _

/-- Sum over the derivative labels of a fixed signed pairing on an
inherited endpoint. The integrand is the full ordered symbol, with
one shared physical momentum for each black-white shell pair. The
retained legs use their prescribed momenta and derivative factors.
This is the contraction before summing matching signs and branching
weights (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem JetKernel.FiniteAt.contractedSymbol_eq_routedIntegral
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ} (hK : K.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {T E : Type*} [Fintype T] [Fintype E] (n : ℕ) (α : Fin (n + 2) → Fin 4)
    (π : (T ⊕ (E ⊕ E)) ≃ Fin (n + 2))
    (u : T → ℝ × ℝ) (f : E → Fin 2 → ℂ → ℂ) (w : E → Fin 2)
    (hb : ∀ e, α (π (Sum.inr (Sum.inl e))) = jetBlackLabel (w e))
    (hw : ∀ e, α (π (Sum.inr (Sum.inr e))) = jetWhiteLabel (w e)) :
    let b (e : E) := π (Sum.inr (Sum.inl e))
    let c (e : E) := π (Sum.inr (Sum.inr e))
    let F (m : Fin (n + 2) → JetMultiIndex) (e : E) (q : ℂ) :=
      jetLegMultiplier (jetBlackLabel (w e)) (m (b e)) (q.re, q.im) *
        jetLegMultiplier (jetWhiteLabel (w e)) (m (c e)) (q.re, q.im) * f e (w e) q
    let k (q : E → ℂ) := Sum.elim u (Sum.elim (fun e => ((q e).re, (q e).im))
      (fun e => ((q e).re, (q e).im))) ∘ π.symm
    let P (x : RGAnchoredPositionTuple (n + 1)) := ∏ t, Complex.exp (Complex.I *
      ((jetLabelSign (α (π (Sum.inl t))) *
        momentumPairing (u t) (rgIntegerDisplacement (x.val (π (Sum.inl t)))) : ℝ) : ℂ))
    let ext (m : Fin (n + 2) → JetMultiIndex) :=
      ∏ t, jetLegMultiplier (α (π (Sum.inl t))) (m (π (Sum.inl t))) (u t)
    (∀ m e, Integrable (F m e)) →
    (∑ m, ext m * ∑' x, (K.value (n + 2) (fun i => (α i, m i)) x.val * P x) *
      ∏ e, jetShellMultiplierJets (f e) (m (b e)) (m (c e)) (w e) (x.val (b e) - x.val (c e))) =
      ∫ q : E → ℂ, (∏ e, f e (w e) (q e)) * K.symbol (n + 1) α (k q) := by
  classical
  intro b c F k P ext hF
  let a (m : Fin (n + 2) → JetMultiIndex) (x : RGAnchoredPositionTuple (n + 1)) :=
    K.value (n + 2) (fun i => (α i, m i)) x.val
  let S (m : Fin (n + 2) → JetMultiIndex) (q : E → ℂ) :=
    ∑' x, a m x * jetSymbolPhase α (k q) x.val
  have ha (m : Fin (n + 2) → JetMultiIndex) : Summable (fun x => ‖a m x‖) :=
    hK.pinned_summable hκ hρ hs n _
  have hphase (q : E → ℂ) (x : RGAnchoredPositionTuple (n + 1)) :
      ‖jetSymbolPhase α (k q) x.val‖ = 1 := by
    simp [jetSymbolPhase, Complex.norm_exp]
  have hS (m : Fin (n + 2) → JetMultiIndex) (q : E → ℂ) : ‖S m q‖ ≤ ∑' x, ‖a m x‖ := by
    have hn : ∀ x, ‖a m x * jetSymbolPhase α (k q) x.val‖ = ‖a m x‖ := by
      intro x
      rw [norm_mul, hphase, mul_one]
    exact (norm_tsum_le_tsum_norm ((ha m).congr fun x => (hn x).symm)).trans_eq (tsum_congr hn)
  have hSc (m : Fin (n + 2) → JetMultiIndex) : Continuous (S m) := by
    refine continuous_tsum (u := fun x => ‖a m x‖) (fun x => ?_) (ha m) ?_
    · unfold jetSymbolPhase
      apply continuous_const.mul
      apply Complex.continuous_exp.comp
      apply continuous_const.mul
      apply continuous_finsetSum
      intro i _
      have hqi (e : E) : Continuous (fun q : E → ℂ => ((q e).re, (q e).im)) :=
        (Complex.continuous_re.comp (continuous_apply e)).prodMk
          (Complex.continuous_im.comp (continuous_apply e))
      have hki : Continuous (fun q => k q i) := by
        cases hπ : π.symm i with
        | inl t => simpa only [k, Function.comp_apply, hπ, Sum.elim_inl] using
            (continuous_const : Continuous (fun _ : E → ℂ => u t))
        | inr l =>
          cases l with
          | inl e => simpa only [k, Function.comp_apply, hπ, Sum.elim_inr, Sum.elim_inl] using
              (hqi e)
          | inr e => simpa only [k, Function.comp_apply, hπ, Sum.elim_inr] using
              (hqi e)
      exact continuous_const.mul (Complex.continuous_ofReal.comp
        ((hki.fst.mul continuous_const).add (hki.snd.mul continuous_const)))
    · intro x q
      rw [norm_mul, hphase, mul_one]
  have hInt (m : Fin (n + 2) → JetMultiIndex) :
      Integrable (fun q => (∏ e, F m e (q e)) * S m q) := by
    have hPint := Integrable.fintype_prod (hF m)
    apply (hPint.norm.mul_const (∑' x, ‖a m x‖)).mono'
      (hPint.aestronglyMeasurable.mul (hSc m).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun q => by
      change ‖(∏ e, F m e (q e)) * S m q‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hS m q) (norm_nonneg _)
  have hword (m : Fin (n + 2) → JetMultiIndex) (q : E → ℂ) :
      (ext m * ∏ e, F m e (q e)) =
        (∏ e, f e (w e) (q e)) * jetWordMultiplier α m (k q) := by
    unfold jetWordMultiplier
    rw [← Equiv.prod_comp π (fun i => jetLegMultiplier (α i) (m i) (k q i))]
    simp only [Fintype.prod_sum_type, k, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr, hb, hw, F, Finset.prod_mul_distrib, b, c, ext]
    ring
  have hstep (m : Fin (n + 2) → JetMultiIndex) :
      (∑' x, (a m x * P x) * ∏ e, jetShellMultiplierJets (f e) (m (b e)) (m (c e))
        (w e) (x.val (b e) - x.val (c e))) = ∫ q, (∏ e, F m e (q e)) * S m q :=
    hK.contractedWord_tsum_eq_routedIntegral hκ hρ hs n (fun i => (α i, m i)) π u f w hb hw (hF m)
  simp_rw [show ∀ m x, K.value (n + 2) (fun i => (α i, m i)) x.val = a m x from fun _ _ => rfl,
    hstep, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun m _ => (hInt m).const_mul (ext m))]
  apply integral_congr_ae
  filter_upwards with q
  unfold JetKernel.symbol
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  change ext m * ((∏ e, F m e (q e)) * S m q) =
    (∏ e, f e (w e) (q e)) * (S m q * jetWordMultiplier α m (k q))
  rw [← mul_assoc, hword]
  ring

/-- Matching black and white occurrences contribute opposite full
physical momenta, including the flavor-dependent Fermi point. Thus
conservation is checked on the retained legs, while all paired shell
momenta must be in the same low ball (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem jetPhysicalCarrier_wickRouting
    {T E : Type*} [Fintype T] [Fintype E] {n : ℕ}
    (π : (T ⊕ (E ⊕ E)) ≃ Fin n) (α : Fin n → Fin 4)
    (p : Fin 2 → ℝ × ℝ) (R : ℝ) (w : E → Fin 2)
    (u : T → ℝ × ℝ) (q : E → ℂ)
    (hb : ∀ e, α (π (Sum.inr (Sum.inl e))) = jetBlackLabel (w e))
    (hw : ∀ e, α (π (Sum.inr (Sum.inr e))) = jetWhiteLabel (w e))
    (hu : ∀ t, momentumNorm (u t) ≤ R)
    (hq : ∀ e, momentumNorm ((q e).re, (q e).im) ≤ R)
    (hc : InfraredReciprocalMomentum (∑ t, infraredSignedMomentum (α (π (Sum.inl t)))
      (p (infraredLabelFlavor (α (π (Sum.inl t)))) + u t))) :
    let k := Sum.elim u (Sum.elim (fun e => ((q e).re, (q e).im))
      (fun e => ((q e).re, (q e).im))) ∘ π.symm
    JetPhysicalCarrier p R α k := by
  intro k
  constructor
  · intro i
    cases hπ : π.symm i with
    | inl t => simpa only [k, Function.comp_apply, hπ, Sum.elim_inl] using hu t
    | inr pair =>
      cases pair with
      | inl e => simpa only [k, Function.comp_apply, hπ, Sum.elim_inr, Sum.elim_inl] using hq e
      | inr e => simpa only [k, Function.comp_apply, hπ, Sum.elim_inr] using hq e
  · rw [← Equiv.sum_comp π (infraredPhysicalMomenta p α k)]
    simp only [Fintype.sum_sum_type, infraredPhysicalMomenta, k, Function.comp_apply,
      Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, hb, hw]
    rw [← Finset.sum_add_distrib]
    have hpair (e : E) :
        infraredSignedMomentum (jetBlackLabel (w e))
          (p (infraredLabelFlavor (jetBlackLabel (w e))) + ((q e).re, (q e).im)) +
        infraredSignedMomentum (jetWhiteLabel (w e))
          (p (infraredLabelFlavor (jetWhiteLabel (w e))) + ((q e).re, (q e).im)) = 0 := by
      generalize w e = v
      fin_cases v <;> change _ + -_ = _ <;> exact add_neg_cancel _
    simpa only [hpair, Finset.sum_const_zero, add_zero] using hc

/-- The one-endpoint spectral contraction depends only on the
physical symbol class if the retained momenta and the actual line
supports are in that class. Outside the line supports the entire
integrand vanishes (§5.4.1 [`sec:infrared-scales`]). -/
theorem JetKernel.SymbolEquivalent.contractedIntegral_eq_of_support
    {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p} {R : ℝ} (h : K.SymbolEquivalent R L)
    {T E : Type*} [Fintype T] [Fintype E] (n : ℕ) (α : Fin (n + 1) → Fin 4)
    (π : (T ⊕ (E ⊕ E)) ≃ Fin (n + 1))
    (u : T → ℝ × ℝ) (f : E → Fin 2 → ℂ → ℂ) (w : E → Fin 2)
    (hb : ∀ e, α (π (Sum.inr (Sum.inl e))) = jetBlackLabel (w e))
    (hw : ∀ e, α (π (Sum.inr (Sum.inr e))) = jetWhiteLabel (w e))
    (hu : ∀ t, momentumNorm (u t) ≤ R)
    (hf : ∀ e q, f e (w e) q ≠ 0 → momentumNorm (q.re, q.im) ≤ R)
    (hc : InfraredReciprocalMomentum (∑ t, infraredSignedMomentum (α (π (Sum.inl t)))
      (p (infraredLabelFlavor (α (π (Sum.inl t)))) + u t))) :
    let k (q : E → ℂ) := Sum.elim u (Sum.elim (fun e => ((q e).re, (q e).im))
      (fun e => ((q e).re, (q e).im))) ∘ π.symm
    (∫ q : E → ℂ, (∏ e, f e (w e) (q e)) * K.symbol n α (k q)) =
      ∫ q : E → ℂ, (∏ e, f e (w e) (q e)) * L.symbol n α (k q) := by
  intro k
  apply integral_congr_ae
  filter_upwards with q
  by_cases hz : ∏ e, f e (w e) (q e) = 0
  · simp only [hz, zero_mul]
  · have hq (e : E) : momentumNorm ((q e).re, (q e).im) ≤ R :=
      hf e (q e) (fun he => hz (Finset.prod_eq_zero (Finset.mem_univ e) he))
    rw [h n α (k q) (jetPhysicalCarrier_wickRouting π α p R w u q hb hw hu hq hc)]

end TiltedIsing.Impl.RG
