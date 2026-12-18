-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4InheritedAddress
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalBirth

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4CovarianceLinear
import TiltedIsing.Impl.RG.CommonSignedTreeMarksAffineEndpoint
import TiltedIsing.Impl.RG.CommonSignedTreeMarksSuffixAmplitude
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositivePreparedEnvelope

/-! # Normal mass of the fresh prescribed local replacement -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators

private theorem item4_normalize_joinedPretrim_le_of_degree_four {p : Fin 2 → ℝ × ℝ}
    (K : JetKernel p) {κ b s : ℝ} (hb : 0 < b) (hs : 0 < s) (ζ : ℂ)
    (hζ : (1 / 2 : ℝ) ≤ ‖ζ‖) (hK : ∀ d : ℕ, 4 < d → ∀ a x, K.value d a x = 0) :
    (wickJoinedReweight (K.normalize ζ) κ s).pretrimNorm κ b s ≤ 8 * wickJoinedNormAt K κ b s := by
  let f (m : ℕ) : ℂ := if m ≤ 2 then ζ⁻¹ ^ m else 0
  have hE : wickJoinedReweight (K.normalize ζ) κ s = (wickJoinedReweight K κ s).degreeMultiply f := by
    apply JetKernel.ext_value
    funext d a x
    simp only [wickJoinedReweight, JetKernel.normalize, JetKernel.degreeMultiply, f]
    split_ifs with h
    · ring
    · have hd : 4 < d := by omega
      rw [hK d hd, mul_zero, mul_zero, mul_zero]
  have hf (m : ℕ) : ‖f m‖ ≤ 4 := by
    dsimp only [f]
    split_ifs with hm
    · rw [norm_pow, norm_inv]
      have hz : ‖ζ‖⁻¹ ≤ 2 := by
        have h := inv_anti₀ (by norm_num : 0 < (1 / 2 : ℝ)) hζ
        norm_num at h
        exact h
      exact (pow_le_pow_left₀ (by positivity) hz m).trans
        ((pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num))
    · simp
  refine ((wickJoinedReweight (K.normalize ζ) κ s).pretrimNorm_le_twice_normAt κ b s hb hs).trans ?_
  rw [hE, ← wickJoinedReweight_normAt _ _ _ _ hs.le]
  refine (mul_le_mul_right ((wickJoinedReweight K κ s).degreeMultiply_normAt_le f 4
    (by norm_num) hf κ b s hs.le) _).trans_eq ?_
  norm_num [← mul_assoc]

/-- The fresh local replacement has a normal envelope on the original
ordered addresses. A finite observation-scale input bound is sufficient
for normal convergence. The relative coordinate radius is unchanged. -/
theorem KernelChart.item4_localReplacementEnvelope_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M₀ : ℝ), 1 ≤ b → 1 ≤ M₀ →
      ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {j : ℕ} {I M Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
        (K : I → Y → JetKernel D.p) (L : M → Y → JetKernel D.p)
        (tag : Y → I → Bool) (g : Y → JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ radius ε x : ℝ},
        0 < c₁ → 0 < cΓ → 0 ≤ radius → 0 ≤ ε → ε ≤ 1 → 0 < x →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let ζ (y : Y) := 1 + KernelChart.z (H y)
        (∀ y ∈ U, ‖(H y (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z (H y)‖ ≤ ε ∧
          ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
        (∀ y ∈ U, ∃ S : JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M₀ * s ∧
          ∀ y ∈ U, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let G (u : Pt) := ‖sineWickCovariance (g y).value a b (l, u) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s u
            Summable G ∧ (∑' u, G u) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ m : I → ℝ, Summable m → (∀ i, 0 ≤ m i) → (∑' i, m i) ≤ x →
        ∀ n : M → ℝ, Summable n → (∀ i, 0 ≤ n i) →
        (∀ y ∈ U, ∀ i, wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) →
        (∀ y ∈ U, ∀ i, wickJoinedNormAt (L i y) κ b s ≤ ENNReal.ofReal (n i)) →
        (∀ y ∈ U, ∀ i d, 4 < d → ∀ a x, (L i y).value d a x = 0) →
        (c₁ / cΓ) * ((∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)) * (2 * x + L₀ * ε)) ≤ 1 →
        let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag y⟩
        let V (y : Y) := D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))
        let W (i : SingleMarkStepIx I M) (y : Y) :=
          (V y).endpointMarkedContract (rescalePairing (g y) (ζ y)) (fun l => (L l y).normalize (ζ y)) i
        ∃ v r : SingleMarkStepIx I M → ℝ, Summable v ∧ Summable r ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ r i) ∧
          ∀ y ∈ U, ∀ i, (W i y).normAt κ b t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (j + 2) (W i y)) κ b t ≤ ENNReal.ofReal (r i) := by
  obtain ⟨cp, hp, hcount⟩ := D.item4_positivePreparedEnvelope_of_joined
  obtain ⟨ct, ht, htrim⟩ := D.item4_rootEnvelope_of_joinedPretrim
  refine ⟨min cp ct, lt_min hp ht, fun κ hκ hκcap b M₀ hb hM₀ => ?_⟩
  obtain ⟨L₀, hL₀, hcount⟩ := hcount κ hκ (hκcap.trans (min_le_left _ _)) b M₀ hb hM₀
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ (hκcap.trans (min_le_right _ _))
  refine ⟨L₀, hL₀, ?_⟩
  intro j I M Y U H K L tag g hv c₁ cΓ radius ε x hc₁ hcΓ hr hε hε₁ hx hτ s t ζ hH hS hLine
    m hm hm₀ hmx n hn hn₀ hK hL hDegree hsmall R V W
  let c := x / (1 + ∑' i, n i)
  have hN : 0 ≤ ∑' i, n i := tsum_nonneg hn₀
  have hden : 0 < 1 + ∑' i, n i := by linarith
  have hc : 0 < c := div_pos hx hden
  have hcn : c * (∑' i, n i) ≤ x := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc.le).trans_eq ?_
    exact div_mul_cancel₀ _ hden.ne'
  let L' (i : M) (y : Y) := (L i y).smul (c : ℂ)
  let K' (i : I ⊕ M) (y : Y) := Sum.elim (fun i => K i y) (fun i => L' i y) i
  let m' : I ⊕ M → ℝ := Sum.elim m (fun i => c * n i)
  have hm' : Summable m' := Summable.sum m' hm (hn.mul_left c)
  have hm'₀ (i : I ⊕ M) : 0 ≤ m' i := by
    rcases i with i | i
    · exact hm₀ i
    · exact mul_nonneg hc.le (hn₀ i)
  have hmx' : (∑' i, m' i) ≤ 2 * x := by
    rw [Summable.tsum_sum (f := m') hm (hn.mul_left c)]
    change (∑' i, m i) + (∑' i, c * n i) ≤ 2 * x
    rw [tsum_mul_left]
    linarith only [hmx, hcn]
  have hK' (y : Y) (hy : y ∈ U) (i : I ⊕ M) : wickJoinedNormAt (K' i y) κ b s ≤ ENNReal.ofReal (m' i) := by
    rcases i with i | i
    · exact hK y hy i
    · change wickJoinedNormAt ((L i y).smul (c : ℂ)) κ b s ≤ ENNReal.ofReal (c * n i)
      rw [wickJoinedNormAt_smul, Complex.norm_real, Real.norm_of_nonneg hc.le, ENNReal.ofReal_mul hc.le]
      exact mul_le_mul_right (hL y hy i) _
  obtain ⟨w, hw, hw₀, _, hOut⟩ := hcount U H K' (fun _ => false) g hv hc₁ hcΓ hr hε hε₁
    (show 0 ≤ 2 * x by positivity) hτ hH hS hLine m' hm' hm'₀ hmx' hK' hsmall
  let S := Unit ⊕ Unit ⊕ Unit ⊕ (I ⊕ M)
  let B := (JetKernelOneStepCanonicalSelfIndex × S) ⊕
    ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → S))
  let f : SingleMarkStepIx I M → ContractIx S := item4InheritedAddress
  have hf : Function.Injective f := item4InheritedAddress_injective
  let v : ContractIx S → ℝ := Sum.elim (fun _ => 0) (fun i => c⁻¹ * w i)
  have hvS : Summable v := Summable.sum v summable_zero (hw.mul_left c⁻¹)
  have hv₀ i : 0 ≤ v i := by
    rcases i with i | i
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr hc.le) (hw₀ i)
  let wCarry (i : M) := 8 * n i
  let out : SingleMarkStepIx I M → ℝ := Sum.elim wCarry (fun i => v (f (.inr i)))
  have hout : Summable out := Summable.sum out (hn.mul_left 8)
    (hvS.comp_injective (hf.comp Sum.inr_injective))
  have hout₀ i : 0 ≤ out i := by
    rcases i with i | i
    · exact mul_nonneg (by norm_num) (hn₀ i)
    · exact hv₀ _
  have hpre y (hy : y ∈ U) i :
      (wickJoinedReweight (W i y) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (out i) := by
    rcases i with i | i
    · have hz : (1 / 2 : ℝ) ≤ ‖ζ y‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (ζ y)
        rw [norm_one, norm_sub_rev, show ζ y - 1 = KernelChart.z (H y) by simp only [ζ, add_sub_cancel_left]] at h
        linarith only [h, (hH y hy).2.2]
      have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
      change (wickJoinedReweight ((L i y).normalize (ζ y)) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (8 * n i)
      refine (item4_normalize_joinedPretrim_le_of_degree_four (L i y)
        (zero_lt_one.trans_le hb) hs (ζ y) hz (hDegree y hy i)).trans ?_
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_ofNat]
      exact mul_le_mul_right (hL y hy i) _
    · have he := D.item4InheritedAddress_term (H y) (fun i => K i y) (fun i => L' i y) (tag y)
        (rescalePairing (g y) (ζ y)) (.inr i)
      have he' : (V y).endpointMarkedContract (rescalePairing (g y) (ζ y))
          (fun l => (L' l y).normalize (ζ y)) (.inr i) = (W (.inr i) y).smul (c : ℂ) := by
        have hm : (fun l => (L' l y).normalize (ζ y)) =
            fun l => ((L l y).normalize (ζ y)).smul (c : ℂ) := by
          funext l
          apply JetKernel.ext_value
          funext n a x
          simp only [L', JetKernel.normalize, JetKernel.smul]
          ring
        refine (congrArg (fun F => (V y).endpointMarkedContract (rescalePairing (g y) (ζ y)) F (.inr i)) hm).trans ?_
        exact (V y).item4_endpointMarkedContract_smul (rescalePairing (g y) (ζ y))
          (fun l => (L l y).normalize (ζ y)) (c : ℂ) (.inr i)
      -- Restrict the contracted ordinary envelope along the injection.
      have hidx : ∃ z : B, f (.inr i) = .inr z := item4InheritedAddress_is_contract i
      obtain ⟨z, hz⟩ := hidx
      have hval := hOut y hy z
      have hsc : (wickJoinedReweight ((W (.inr i) y).smul (c : ℂ)) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w z) := by
        have h := he.trans he'
        rw [show item4InheritedAddress (.inr i) = Sum.inr z from hz] at h
        exact (congrArg (fun Z : JetKernel D.p => (wickJoinedReweight Z κ s).pretrimNorm κ b s) h) ▸ hval
      have hweight : (wickJoinedReweight ((W (.inr i) y).smul (c : ℂ)) κ s).pretrimNorm κ b s =
          ENNReal.ofReal c * (wickJoinedReweight (W (.inr i) y) κ s).pretrimNorm κ b s := by
        rw [JetKernel.pretrimNorm_eq_normAt_sqrt_two, JetKernel.pretrimNorm_eq_normAt_sqrt_two]
        have he : wickJoinedReweight ((W (.inr i) y).smul (c : ℂ)) κ s =
            (wickJoinedReweight (W (.inr i) y) κ s).smul (c : ℂ) := by
          apply JetKernel.ext_value
          funext n a x
          simp only [wickJoinedReweight, JetKernel.smul]
          ring
        rw [he, JetKernel.smul_normAt, Complex.norm_real, Real.norm_of_nonneg hc.le]
      rw [hweight] at hsc
      have h := mul_le_mul_right hsc (ENNReal.ofReal c)⁻¹
      rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hc) ENNReal.ofReal_ne_top,
        one_mul, ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)] at h
      change _ ≤ ENNReal.ofReal (v (f (.inr i)))
      rw [hz]
      exact h
  refine ⟨out, fun i => C * out i, hout, hout.mul_left C,
    fun i => ⟨hout₀ i, mul_nonneg hC.le (hout₀ i)⟩, ?_⟩
  exact htrim b hb (j + 1) hv U W out hout₀ hpre

/-- The field-unit normalization commutes with a single selected child
replacement. The sibling factorial stays outside the same contraction. -/
theorem KernelRoots.item4_endpointMarkedContract_fieldUnits {p : Fin 2 → ℝ × ℝ} {I : Type}
    (U : KernelRoots p) (g : JetKernelOneStepPairingData p) (L : I → JetKernel p)
    (ζ : ℂ) (hζ : ζ ≠ 0) (a : EndpointMarkStepIx U.Ix I) :
    (U.map (JetKernel.normalize ζ)).endpointMarkedContract (rescalePairing g ζ)
      (fun l => (L l).normalize ζ) a = (U.endpointMarkedContract g L a).normalize ζ := by
  rcases a with i | (⟨d, i⟩ | ⟨n, d, slot, i, ch⟩)
  · rfl
  · exact JetKernel.oneStepColorContraction_fieldUnits g d.datum (fun _ => L i) ζ hζ
  · let K := singleMarkChildren U.term L slot i ch
    let A := singleMarkChildren (fun i => (U.term i).normalize ζ) (fun i => (L i).normalize ζ) slot i ch
    have he : A = fun i => (K i).normalize ζ := by
      funext j
      refine Fin.succAboveCases slot ?_ (fun k => ?_) j <;>
        simp only [A, K, singleMarkChildren, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    change ((JetKernel.oneStepColorContraction (rescalePairing g ζ) (n + 2) d A).smul
      ((n + 2).factorial : ℂ)⁻¹) =
      ((JetKernel.oneStepColorContraction g (n + 2) d K).smul ((n + 2).factorial : ℂ)⁻¹).normalize ζ
    rw [he, JetKernel.oneStepColorContraction_fieldUnits _ _ _ _ hζ]
    apply JetKernel.ext_value
    funext n α x
    simp only [JetKernel.smul, JetKernel.normalize]
    ring

private theorem item4_normalizedLocalReplacement_eq_prepared
    (D : KernelChart) {k : ℕ} {I : Type} (H : Hist (k + 1)) (R : KernelRoots D.p)
    (g : JetKernelOneStepPairingData D.p) (L : I → JetKernel D.p)
    (i : EndpointMarkStepIx (Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) I) (hζ : 1 + KernelChart.z H ≠ 0) :
    let ζ := 1 + KernelChart.z H
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let W := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    (W.endpointMarkedContract g L i).normalize ζ =
      U.endpointMarkedContract (rescalePairing g ζ) (fun l => (L l).normalize ζ) i := by
  intro ζ U W
  have hTerm (l : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix) : U.term l = (W.term l).normalize ζ := by
    rcases l with l | l | l | l
    · change _ = ((jetLocalQuartic D.p (H (Fin.last (k + 1))).1.2.2).normalize ζ⁻¹).normalize ζ
      apply JetKernel.ext_value
      funext n α x
      simp only [JetKernel.normalize, inv_inv, ← mul_assoc, ← mul_pow]
      rw [inv_mul_cancel₀ (show ζ ≠ 0 from hζ), one_pow, one_mul]
      rfl
    · rfl
    · rfl
    · rfl
  have he := (W.item4_endpointMarkedContract_fieldUnits g L ζ hζ i).symm
  let T := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
  let A (f : T → JetKernel D.p) :=
    (KernelRoots.mk T f (fun _ => false)).endpointMarkedContract
      (rescalePairing g ζ) (fun l => (L l).normalize ζ) i
  exact he.trans (congrArg A (funext hTerm).symm)

/-- The actual fresh prescribed local address agrees with the selected
child replacement in the prepared units on the moving pencil. -/
theorem Item4Pencil.item4_localBirth_eq_prepared {D : KernelChart} {J : ℕ}
    {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q J)
    (k : ℕ) (i : SingleMarkStepIx (Item4RootIx k) Bool) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let H : Hist (k + 1) := fun j => u j.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut (P.V.add (x.endpoint.smul (P.activity : ℂ))) u g k).map (D.rem (k + 1))
    let U := D.rootInput H (R.insert (D.oldLocal H))
    ζ ≠ 0 →
    (P.seed x v (k + 1) .endpoint).term (.inl i) =
      U.endpointMarkedContract (g (k + 1)) (fun l => (P.localInputVariation k x v l).normalize ζ) i := by
  intro a u g H ζ R U hζ
  let gOld := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) (a.1.covariance (k + 1))
  let W := D.oldUnitRootInput H (R.insert (D.oldLocal H))
  have hG : g (k + 1) = rescalePairing gOld ζ := rfl
  have he : rescalePairing (g (k + 1)) ζ⁻¹ = gOld :=
    (congrArg (fun G => rescalePairing G ζ⁻¹) hG).trans (item4_rescalePairing_cancel gOld ζ hζ)
  have hv : (P.seed x v (k + 1) .endpoint).term (.inl i) =
      (W.endpointMarkedContract (rescalePairing (g (k + 1)) ζ⁻¹) (P.localInputVariation k x v) i).normalize ζ := rfl
  let L := P.localInputVariation k x v
  refine (hv.trans (congrArg (fun G => (W.endpointMarkedContract G L i).normalize ζ) he)).trans ?_
  have h := item4_normalizedLocalReplacement_eq_prepared D H R gOld L i hζ
  exact h.trans (congrArg (fun G => U.endpointMarkedContract G (fun l => (L l).normalize ζ) i) hG.symm)

end TiltedIsing.Impl.RG.Packet3
