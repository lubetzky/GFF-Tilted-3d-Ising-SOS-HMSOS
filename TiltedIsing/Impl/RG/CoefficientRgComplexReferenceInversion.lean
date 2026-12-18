-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexMarkedComparison
import all TiltedIsing.Impl.RG.CoefficientRgReferenceMassVanishing
import TiltedIsing.Impl.RG.InfraredCovarianceFourier
import Mathlib.Tactic

/-! # Reference mass vanishing on the actual complex sampled recursion -/

public section

namespace TiltedIsing.Impl.RG

open Classical MeasureTheory
open scoped BigOperators

private def anchoredPositionNeg (n : ℕ) : RGAnchoredPositionTuple n ≃ RGAnchoredPositionTuple n where
  toFun x := ⟨fun i => -x.val i, by simpa using congrArg Neg.neg x.property⟩
  invFun x := ⟨fun i => -x.val i, by simpa using congrArg Neg.neg x.property⟩
  left_inv x := Subtype.ext (by funext i; simp)
  right_inv x := Subtype.ext (by funext i; simp)

private theorem f54_taylorSampling_neg (D : AdaptedInfraredCutoffData)
    (k r : ℕ) (z y : ℤ × ℤ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    jetTaylorSampling D.shell k r (-z) (-y) = jetTaylorSampling D.shell k r z y := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  have hm (d : ℝ) (q : ℝ × ℝ) :
      jetCircularSamplingCutoff d (-q) = jetCircularSamplingCutoff d q := by
    simp [jetCircularSamplingCutoff, smul_neg, infraredExternalCutoffProfile_even]
  have h (v : ℝ × ℝ) : JetSamplingKernel.kernel D.shell k (-v) =
      JetSamplingKernel.kernel D.shell k v := by
    change shellInverseFourierInterpolation (jetCircularSamplingCutoff _) (-v) =
      shellInverseFourierInterpolation (jetCircularSamplingCutoff _) v
    unfold shellInverseFourierInterpolation
    congr 1
    rw [← integral_neg_eq_self (f := fun q : ℝ × ℝ =>
      jetCircularSamplingCutoff _ q * Complex.exp (Complex.I * (momentumPairing q (-v) : ℂ)))]
    simp [hm, momentumPairing]
  have hd (x : ℤ × ℤ) : rgIntegerDisplacement (-x) = -rgIntegerDisplacement x := by
    ext <;> simp [rgIntegerDisplacement]
  unfold jetTaylorSampling
  congr 1
  funext t
  have harg : t • rgIntegerDisplacement (-z) - rgIntegerDisplacement (-y) =
      -(t • rgIntegerDisplacement z - rgIntegerDisplacement y) := by
    rw [hd, hd, smul_neg]
    abel
  rw [harg, h]

private theorem jetTaylorMonomial_neg (z : ℤ × ℤ) (m : JetMultiIndex) :
    jetTaylorMonomial (-z) m = (-1 : ℂ) ^ m.order * jetTaylorMonomial z m := by
  have h (e : Fin 2) :
      jetMomentumCoordinate (rgIntegerDisplacement (-z)) e =
        -jetMomentumCoordinate (rgIntegerDisplacement z) e := by
    fin_cases e <;> simp [rgIntegerDisplacement, jetMomentumCoordinate]
  have hc (e : Fin 2) :
      (jetMomentumCoordinate (rgIntegerDisplacement (-z)) e : ℂ) =
        (-1 : ℂ) * (jetMomentumCoordinate (rgIntegerDisplacement z) e : ℂ) := by
    rw [h, Complex.ofReal_neg, neg_one_mul]
  simp only [jetTaylorMonomial, hc, mul_pow, mul_div_assoc,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, JetMultiIndex.order]

private theorem inversionPhase_word (n : ℕ) (a : Fin n → JetLeg) :
    (∏ i, coefficientRgInversionPhase (a i)) =
      (∏ i, (jetLabelSign (a i).1 : ℂ)) * (-1 : ℂ) ^ jetWordOrder a := by
  simp only [coefficientRgInversionPhase, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, jetWordOrder]

private theorem referenceInversion_character
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (hK : K.HasReferenceInversion)
    {n : ℕ} (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (z : ℤ × ℤ)
    (hx : K.value n a x ≠ 0) :
    renormalizedLatticeCharacter (jetWordMomentum p a) (-z) =
      renormalizedLatticeCharacter (jetWordMomentum p a) z := by
  have hphase : (∏ i, coefficientRgInversionPhase (a i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simp only [coefficientRgInversionPhase, jetLabelSign, ne_eq,
      mul_eq_zero, Complex.ofReal_eq_zero, pow_eq_zero_iff']
    split_ifs <;> norm_num
  have h := hK n a (fun i => x i + z)
  simp only [neg_add] at h
  rw [K.translate n a (fun i => -x i) (-z), hK n a x, K.translate n a x z, ← mul_assoc] at h
  exact mul_left_cancel₀ (mul_ne_zero hphase hx) h

private theorem quadraticTrimCoefficient_inversion
    (D : AdaptedInfraredCutoffData) {K : JetKernel D.shell.p} (hK : K.HasReferenceInversion)
    (k : ℕ) (a : Fin 2 → JetLeg) (y : ℤ × ℤ) (ha : jetWordOrder a = 2) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    K.quadraticTrimCoefficient D.shell k a (-y) =
      (∏ i, coefficientRgInversionPhase (a i)) * K.quadraticTrimCoefficient D.shell k a y := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  simp only [JetKernel.quadraticTrimCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro m _
  split_ifs with h
  · let term (u z : ℤ × ℤ) :=
      K.value 2 (fun i => ((a i).1, b i)) ![0, z] * jetTaylorMonomial z m *
        (Nat.factorial m.order : ℂ) * jetTaylorSampling D.shell k m.order z u
    change (∑' z, term (-y) z) = _
    rw [← (Equiv.neg (ℤ × ℤ)).tsum_eq (term (-y)), ← tsum_mul_left]
    apply tsum_congr
    intro z
    have hval := hK 2 (fun i => ((a i).1, b i)) ![0, z]
    have hx : (fun i : Fin 2 => -(![0, z] : Fin 2 → ℤ × ℤ) i) = ![0, -z] := by
      funext i
      fin_cases i <;> simp
    rw [hx] at hval
    simp only [term, Equiv.neg_apply]
    rw [hval, jetTaylorMonomial_neg, f54_taylorSampling_neg]
    simp only [inversionPhase_word]
    have hm : jetWordOrder (fun i => ((a i).1, b i)) + m.order = jetWordOrder a := by
      rw [ha]
      change (∑ i, (b i).order) + m.order = 2
      omega
    rw [← hm, pow_add]
    ring
  · simp

private theorem quarticTrimCoefficient_inversion
    (D : AdaptedInfraredCutoffData) {K : JetKernel D.shell.p} (hK : K.HasReferenceInversion)
    (k : ℕ) (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) (ha : jetWordOrder a = 1) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    K.quarticTrimCoefficient D.shell k a (fun i => -x i) =
      (∏ i, coefficientRgInversionPhase (a i)) * K.quarticTrimCoefficient D.shell k a x := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  simp only [JetKernel.quarticTrimCoefficient, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro e _
  split_ifs
  · let term (u : Fin 4 → ℤ × ℤ) (z : RGAnchoredPositionTuple 3) :=
      if jetQuarticTelescopeSupport j u z then
        K.value 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val *
          jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          jetTaylorSampling D.shell k 1 (z.val j.succ) (u j.succ)
      else 0
    change (∑' z, term (fun i => -x i) z) = _
    rw [← (anchoredPositionNeg 3).tsum_eq (term (fun i => -x i)), ← tsum_mul_left]
    apply tsum_congr
    intro z
    have hsupport : jetQuarticTelescopeSupport j (fun i => -x i) (anchoredPositionNeg 3 z) ↔
        jetQuarticTelescopeSupport j x z := by
      simp only [anchoredPositionNeg, Equiv.coe_fn_mk, jetQuarticTelescopeSupport, neg_eq_zero, neg_inj]
    by_cases hs : jetQuarticTelescopeSupport j x z
    · have hsneg := hsupport.mpr hs
      dsimp only [term]
      rw [ite_eq_left hsneg, ite_eq_left hs]
      simp only [anchoredPositionNeg, Equiv.coe_fn_mk]
      rw [hK 4 (fun i => ((a i).1, JetMultiIndex.zero)) z.val, jetTaylorMonomial_neg,
        f54_taylorSampling_neg]
      have hm : (JetMultiIndex.unit e).order = 1 := by
        fin_cases e <;> norm_num [JetMultiIndex.unit, JetMultiIndex.order, Fin.sum_univ_two]
      have hzero : jetWordOrder (fun i : Fin 4 => ((a i).1, JetMultiIndex.zero)) = 0 := by
        simp [jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
      rw [inversionPhase_word, inversionPhase_word, hm, hzero, ha]
      simp only [pow_zero, pow_one, mul_one]
      ring
    · have hsneg : ¬ jetQuarticTelescopeSupport j (fun i => -x i) (anchoredPositionNeg 3 z) :=
        fun hn => hs (hsupport.mp hn)
      dsimp only [term]
      rw [ite_eq_right hsneg, ite_eq_right hs, mul_zero]
  · simp

private theorem referenceInversion_trim_f54
    (D : AdaptedInfraredCutoffData) {K : JetKernel D.shell.p} (hK : K.HasReferenceInversion)
    (k : ℕ) :
    let _ : JetSamplingKernel := jetF54SamplingKernel D
    (K.trim D.shell k).HasReferenceInversion := by
  change (@JetKernel.trim (jetF54SamplingKernel D) _ K D.shell k).HasReferenceInversion
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let f := K.trimRelativeCoefficients D.shell k
  have hf (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n) :
      f n a (anchoredPositionNeg n x) = (∏ i, coefficientRgInversionPhase (a i)) * f n a x := by
    rcases n with _ | _ | _ | _ | n <;> simp only [f, JetKernel.trimRelativeCoefficients, mul_zero]
    · split_ifs with h
      · exact quadraticTrimCoefficient_inversion D hK k a (x.val 1) h.2
      · simp
    · split_ifs with h
      · exact quarticTrimCoefficient_inversion D hK k a x.val h.2
      · simp
  have hchar (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : RGAnchoredPositionTuple n)
      (z : ℤ × ℤ) (hx : f n a x ≠ 0) :
      renormalizedLatticeCharacter (jetWordMomentum D.shell.p a) (-z) =
        renormalizedLatticeCharacter (jetWordMomentum D.shell.p a) z := by
    by_contra h
    have hz (b : Fin (n + 1) → JetMultiIndex) (u : Fin (n + 1) → ℤ × ℤ) :
        K.value (n + 1) (fun i => ((a i).1, b i)) u = 0 := by
      by_contra hu
      exact h (referenceInversion_character hK (fun i => ((a i).1, b i)) u z hu)
    exact hx (by
      rcases n with _ | _ | _ | _ | n <;>
        simp [f, JetKernel.trimRelativeCoefficients, JetKernel.quadraticTrimCoefficient,
          JetKernel.quarticTrimCoefficient, hz])
  have hr (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      jetRestoreRelative D.shell.p f n a (fun i => -x i) =
        (∏ i, coefficientRgInversionPhase (a i)) * jetRestoreRelative D.shell.p f n a x := by
    cases n with
    | zero => simp [jetRestoreRelative]
    | succ n =>
      simp only [jetRestoreRelative]
      split_ifs
      · let u : RGAnchoredPositionTuple n := ⟨fun i => x i - x 0, by ext <;> simp⟩
        have hu : (⟨fun i => -x i - -x 0, by ext <;> simp⟩ : RGAnchoredPositionTuple n) =
            anchoredPositionNeg n u := by
          apply Subtype.ext
          funext i
          dsimp [anchoredPositionNeg, u]
          abel
        rw [hu, hf, mul_assoc]
        by_cases h : f n a u = 0
        · simp [u, h]
        · rw [hchar n a u (x 0) h]
      · simp
  intro n a x
  simp only [JetKernel.trim, JetKernel.add, JetKernel.retainIrrelevant]
  have hkeep : (if jetIrrelevantWord a then K.value n a (fun i => -x i) else 0) =
      (∏ i, coefficientRgInversionPhase (a i)) *
        (if jetIrrelevantWord a then K.value n a x else 0) := by
    split_ifs <;> simp [hK n a x]
  rw [hkeep, mul_add]
  congr 1
  change jetAntisymmetrize (jetRestoreRelative D.shell.p f) n a (fun i => -x i) =
    (∏ i, coefficientRgInversionPhase (a i)) * jetAntisymmetrize (jetRestoreRelative D.shell.p f) n a x
  simp only [jetAntisymmetrize, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro π _
  rw [show (fun i => -x i) ∘ π = (fun i => -(x ∘ π) i) from rfl, hr]
  rw [show (∏ i, coefficientRgInversionPhase ((a ∘ π) i)) =
    (∏ i, coefficientRgInversionPhase (a i)) from Equiv.prod_comp π (fun i => coefficientRgInversionPhase (a i))]
  ring

private theorem criticalComplexReferenceShells_odd (D : AdaptedInfraredCutoffData)
    (z : ℕ → ℂ) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells D z true j w (-q) = -criticalComplexShells D z true j w q := by
  have hlin : linearDispersion D.shell w (-q) = -linearDispersion D.shell w q :=
    (D.shell.differential w).map_neg q
  simp only [criticalComplexShells, jetWickAdaptedRunningMultiplier,
    adaptedInfraredShellCutoff, adaptedInfraredCutoff_even, hlin, ite_true, mul_neg, div_neg]

/-- The sampled pure-reference mass vanishes on the complex scalar
history at every scale (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]; §5.4.1 [`sec:infrared-scales`]). The 
trim commutes with spatial inversion on the same signed flow. -/
theorem criticalComplexReferenceOutputReadout_mass_eq_zero
    (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ) :
    (criticalComplexOutputReadout D (criticalComplexPureHistory l)
      (JetKernel.zero D.shell.p) z true j).1 = 0 := by
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let g := criticalComplexShells D z true
  let G := sourceRGIntegration D g
  let E := JetKernel.zero D.shell.p
  let T : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨fun w => (criticalComplexPureHistory l |>.q k).1 w / 2, 0, l k⟩,
      fun k => if k < j then 1 + z (k + 1) else 1⟩
  have hinput (k : ℕ) (hI : (G.irrelevantFlow D.shell T E k).HasReferenceInversion) :
      (G.flowInput D.shell T E k).HasReferenceInversion := by
    intro n a x
    have hL := localize_referenceInversion D.shell.p (infraredScale D.shell k)
      (T.localCoefficients k) (fun _ => zero_div _)
    simp only [JetKernelIntegration.flowInput, JetKernel.add, hL n a x, hI n a x, mul_add]
  have hstep k (hI : (G.irrelevantFlow D.shell T E k).HasReferenceInversion) :
      (G.integration k (G.flowInput D.shell T E k)).HasReferenceInversion :=
    sourceRGGaussianStep_referenceInversion_of_odd D k g (criticalComplexReferenceShells_odd D z k)
      _ (hinput k hI)
  have hnorm (U : JetKernel D.shell.p) (hU : U.HasReferenceInversion) (ζ : ℂ) :
      (U.normalize ζ).HasReferenceInversion := by
    intro n a x
    simp only [JetKernel.normalize, hU n a x]
    ring
  have hI (k : ℕ) : (G.irrelevantFlow D.shell T E k).HasReferenceInversion := by
    induction k with
    | zero =>
      have hE : E.trim D.shell 0 = E :=
        E.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
          (fun _ _ _ h => absurd rfl h) D.shell 0
      change (E.trim D.shell 0).HasReferenceInversion
      rw [hE]
      intro n a x
      simp [E, JetKernel.zero]
    | succ k ih =>
      exact referenceInversion_trim_f54 D
        (hnorm _ (hstep k ih) (T.normalization k)) (k + 1)
  funext w
  change (((G.integration j (G.flowInput D.shell T E j)).normalize (1 + z (j + 1))).localReadout
    (infraredScale D.shell (j + 1))).nu w = 0
  exact (hnorm _ (hstep j (hI j)) _).localReadout_nu
    (div_pos D.shell.dStar.property (by positivity)) w

end TiltedIsing.Impl.RG
