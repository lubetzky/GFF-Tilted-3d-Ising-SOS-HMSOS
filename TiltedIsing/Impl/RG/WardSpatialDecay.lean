-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module
public import TiltedIsing.Impl.RG.WardUVStemMeasuredIdentity
public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.Reference.C3QuarticFirstOrder
import TiltedIsing.Impl.Reference.NativeUVInputC3ShellUnarySum
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.Reference.C3WardDressedStep
import all TiltedIsing.Impl.Reference.C3FixedStopGaussian
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

@[expose] public section
open Filter MeasureTheory
open scoped ENNReal
open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters Packet7R1
namespace TiltedIsing.Impl.RG.Weak51.WardMerger
noncomputable section

variable (D : AdaptedInfraredCutoffData) (g L : ℝ)

/-- Relative slots of one marked block, before Haar restoration. -/
abbrev Slots (f m : ℕ) := (Fin f ⊕ Fin m) → ℝ × ℝ

/-- The positive-degree exterior word, without source profiles or activities. -/
def pointWord {f m : ℕ} (β : Fin f → Bool × Bool) (y : Slots f m) : Field D L :=
  let s := packet7InitialRadius D / 2
  let d : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  ExteriorAlgebra.ιMulti ℂ f (fun i =>
    packet7C3RetainedPositionProbe (packet7InitialRadius D) L (s*L) d (β i) (y (.inl i)))

def profileProduct {m : ℕ} (T : ℝ) (J : Fin m → ReferenceUVSquareTorus T → ℂ)
    {f : ℕ} (y : Slots f m) : ℂ :=
  ∏ i, J i (referenceUV_toSquareTorus T (y (.inr i)))

private theorem haar_le {f m : ℕ} [NeZero m] (T : ℝ) [Fact (0 < T)]
    (μ : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure μ.variation]
    (F : Slots f m → ℂ) (hm : Measurable F) (κ : ℝ) (K : ℝ≥0∞)
    (h : ∀ x : Slots f m, (∫⁻ a : ReferenceUVSquareTorus T,
      ‖F (referenceUV_restoreLift T (a,x))‖ₑ) ≤ K * referenceUV_torusSteinerWeight T κ x) :
    ‖∫ᵛ y, F y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]‖ₑ ≤
      K * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  have hmul : ‖ContinuousLinearMap.mul ℝ ℂ‖ₑ ≤ 1 := by
    simpa only [← ofReal_norm, ← ENNReal.ofReal_one] using
      ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
  refine VectorMeasure.enorm_integral_le_lintegral_enorm.trans
    ((mul_le_of_le_one_left' hmul).trans ?_)
  refine (lintegral_mono' (referenceUV_restoreCoefficient_variation_le T μ) le_rfl).trans ?_
  rw [lintegral_map hm.enorm (referenceUV_restoreLift_measurable T)]
  refine (lintegral_prod_symm' (μ := volume) (ν := μ.variation)
    (fun p : ReferenceUVSquareTorus T × Slots f m => ‖F (referenceUV_restoreLift T p)‖ₑ)
    (hm.enorm.comp (referenceUV_restoreLift_measurable T))).trans_le ?_
  exact (lintegral_mono h).trans_eq (lintegral_const_mul K
    (referenceUV_torusSteinerWeight_measurable (I := Fin f ⊕ Fin m) T κ))

private theorem pointWord_sum {f m : ℕ} (β : Fin f → Bool × Bool) (y : Slots f m)
    (E : Field D L →ₗ[ℂ] ℂ) :
    ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      E (basis _ u) * (basis _).coord u (pointWord D L β y) = E (pointWord D L β y) := by
  let X := pointWord D L β y
  have hz (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (h : u.card ≠ f) :
      (basis _).coord u X = 0 := by
    unfold X pointWord
    dsimp only
    let s := packet7InitialRadius D / 2
    let d : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let v (i : Fin f) := packet7C3RetainedPositionProbe (packet7InitialRadius D) L
      (s*L) d (β i) (y (.inl i))
    simpa only [ExteriorAlgebra.map_apply_ιMulti, Function.comp_def, LinearMap.id_apply] using
      firstQuartic_coord_ιMulti_eq_zero v LinearMap.id u h
  rw [Finset.sum_filter]
  have he := congrArg E ((basis _).sum_repr X)
  simp only [map_sum, map_smul, smul_eq_mul] at he
  refine Eq.trans (Finset.sum_congr rfl fun u _ => ?_) he
  by_cases hu : u.card = f
  · rw [ite_eq_left hu, mul_comm, Module.Basis.coord_apply]
  · rw [ite_eq_right hu, ← Module.Basis.coord_apply, hz u hu, zero_mul]

section Endpoint
variable {m : ℕ} [NeZero m] [Fact (0 < (packet7InitialRadius D / 2)*L)]

private theorem color_le {f : ℕ} (β : Fin f → Bool × Bool)
    (μ : VectorMeasure (Slots f m) ℂ) [IsFiniteMeasure μ.variation]
    (J : Fin m → ReferenceUVSquareTorus ((packet7InitialRadius D / 2)*L) → ℂ)
    (hJ : ∀ i, Continuous (J i)) (κ : ℝ) (K P : ℝ≥0∞)
    (E : Field D L →ₗ[ℂ] ℂ) :
    let T := (packet7InitialRadius D / 2)*L
    let F (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) (y : Slots f m) :=
      profileProduct T J y * (basis _).coord u (pointWord D L β y)
    (∀ x : Slots f m, (∫⁻ a : ReferenceUVSquareTorus T,
      ‖profileProduct T J (referenceUV_restoreLift T (a,x))‖ₑ) ≤ P) →
    (∀ y : Slots f m, ‖E (pointWord D L β y)‖ₑ ≤ K * referenceUV_torusSteinerWeight T κ y) →
    ‖∑ u with u.card = f, E (basis _ u) *
      ∫ᵛ y, F u y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T μ]‖ₑ ≤
        P * K * ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation := by
  intro T F hP hE
  let ν := referenceUV_restoreCoefficient T μ
  have : IsFiniteMeasure ν.variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T μ)
  let U := (Finset.univ : Finset (Finset (Fin (4 * irDim (packet7InitialRadius D) L)))).filter
    (fun u => u.card = f)
  have hF (u) (hu : u ∈ U) : Measurable (F u) ∧ ν.Integrable (F u) := by
    have h := (Finset.mem_filter.mp hu).2
    unfold U at hu
    subst f
    let d : ℂ := (Real.sqrt ((packet7InitialRadius D / 2)^3 *
      (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    obtain ⟨hm,B,hB⟩ := packet7C3WardRetainedTest_measurable_bounded
      (packet7InitialRadius D) L T d u β J hJ
    exact ⟨hm, Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hB)⟩
  let G (u) (y : Slots f m) := E (basis _ u) * F u y
  simp_rw [← referenceTorus_vectorIntegral_const_mul]
  rw [← VectorMeasure.integral_finsetSum U (f := G) (fun u hu => (hF u hu).2.const_mul _)]
  refine haar_le T μ _ (Finset.measurable_sum U fun u hu =>
    measurable_const.mul (hF u hu).1) κ (P*K) ?_
  intro x
  let R (a : ReferenceUVSquareTorus T) := referenceUV_restoreLift T (a,x)
  have hm : Measurable (fun a => profileProduct T J (R a)) := by
    have hr : Measurable R := (referenceUV_restoreLift_measurable T).comp
      (measurable_id.prodMk measurable_const)
    exact Finset.measurable_prod _ fun i _ => (hJ i).measurable.comp
      ((referenceUV_toSquareTorus_measurable T).comp ((measurable_pi_apply _).comp hr))
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul' (hP x) le_rfl)
  rw [← lintegral_mul_const _ hm.enorm]
  apply lintegral_mono
  intro a
  have he (y : Slots f m) : (∑ u ∈ U, G u y) = profileProduct T J y * E (pointWord D L β y) := by
    rw [← pointWord_sum D L β y E, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ => mul_left_comm _ _ _
  change ‖∑ u ∈ U, G u (R a)‖ₑ ≤ ‖profileProduct T J (R a)‖ₑ * _
  rw [he, enorm_mul]
  exact mul_le_mul' le_rfl ((hE (R a)).trans_eq (by unfold R; rw [referenceUV_torusSteinerWeight_restore]))

/-- Activity and density normalization of the full labelled endpoint. -/
def wordFactor (ω : Fin m → ℤˣ) (r : ℕ) : ℂ :=
  let s := packet7InitialRadius D / 2
  let T := s*L
  let P := packet7C3Parameters D
  let A i := (s : ℂ) * (L : ℂ)^2 /
    ((P.sqrtDisc : ℂ) * (T : ℂ)^2 * packet7C3WardInitialDensity D g (ω i))
  (((g : ℂ) / (P.discriminant : ℂ))^r * ∏ i, A i) * (m.factorial : ℂ)

variable (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)

omit [NeZero m] in
private theorem pinnedWord_off (r : ℕ)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)))
    (h : ¬ (2 ≤ u.card ∧ Even u.card)) :
    pinnedWord D g L hL hs top M ω S a r u = 0 := by
  unfold pinnedWord
  split
  · rename_i hu
    have ho : Odd u.card := Nat.not_even_iff_odd.mp fun he => by
      obtain ⟨k,hk⟩ := he
      exact h ⟨by omega, k, hk⟩
    have hz {b : ℕ} (T : ℝ) [Fact (0 < T)] :
        referenceUV_restoreCoefficient T (0 : VectorMeasure (Slots b m) ℂ) = 0 := by
      have : IsFiniteMeasure (0 : VectorMeasure (Slots b m) ℂ).variation := by
        rw [VectorMeasure.variation_zero]
        infer_instance
      simpa using referenceUV_restoreCoefficient_smul T (0 : ℂ) (0 : VectorMeasure (Slots b m) ℂ)
    simp only [nativeUVC3TopCoefficient_eq_zero_of_odd ho, hz, VectorMeasure.integral_zero_vectorMeasure,
      Finset.sum_const_zero, mul_zero]
  · rfl

/-- Pass a bound on unsummed position words to the signed degree response. -/
theorem pinnedWord_degree_le_of_pointWord (r f : ℕ) (G Z B P K : ℝ≥0∞) (κ ε : ℝ)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) (E : Field D L →ₗ[ℂ] ℂ) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    ‖wordFactor D g L ω r‖ₑ * P ≤ B * (G^r * Z^m) →
    (∀ x : Slots f m, (∫⁻ b : ReferenceUVSquareTorus T,
      ‖profileProduct T J (referenceUV_restoreLift T (b,x))‖ₑ) ≤ P) →
    (2 ≤ f ∧ Even f → ∀ β : Fin f → Bool × Bool, ∀ y : Slots f m,
      ‖E (pointWord D L β y)‖ₑ ≤
        K * ENNReal.ofReal (ε⁻¹^f) * referenceUV_torusSteinerWeight T κ y) →
    ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      pinnedWord D g L hL hs top M ω S a r u * E (basis _ u)‖ₑ ≤
        (B * K) * (G^r * Z^m * W r m f) := by
  intro s T J W hB hP hE
  let U := (Finset.univ : Finset (Finset (Fin (4 * irDim (packet7InitialRadius D) L)))).filter
    (fun u => u.card = f)
  by_cases hf : 2 ≤ f ∧ Even f
  · let χ i := decide (ω i = 1)
    let j : Fin f ⊕ Fin m := .inl ⟨0,by omega⟩
    let μ (β : Fin f → Bool × Bool) := nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r χ β j
    let C := wordFactor D g L ω r
    let F (β : Fin f → Bool × Bool) (u : Finset (Fin (4 * irDim (packet7InitialRadius D) L))) :=
      ∫ᵛ y, profileProduct T J y * (basis _).coord u (pointWord D L β y)
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (μ β)]
    have he (u) (hu : u ∈ U) : pinnedWord D g L hL hs top M ω S a r u * E (basis _ u) =
        C * ∑ β, E (basis _ u) * F β u := by
      have h := (Finset.mem_filter.mp hu).2
      subst f
      rw [pinnedWord, dite_eq_left (by omega : 0 < u.card), mul_comm _ (E _), mul_left_comm,
        ← Finset.mul_sum]
      rfl
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum, Finset.sum_comm, enorm_mul]
    let V (c : Fin m → Bool) (β : Fin f → Bool × Bool) :=
      ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂
        (nativeUVC3TopCoefficient T s (mul_pos hs hL) hs top 0 M r c β j).variation
    let R := ENNReal.ofReal (ε⁻¹^f)
    have hsum : ‖∑ β, ∑ u ∈ U, E (basis _ u) * F β u‖ₑ ≤ P * (K * R) * ∑ c, ∑ β, V c β := by
      refine (enorm_sum_le _ _).trans ?_
      refine le_trans ?_ (mul_le_mul' le_rfl
        (Finset.single_le_sum (f := fun c => ∑ β, V c β) (fun _ _ => zero_le) (Finset.mem_univ χ)))
      rw [Finset.mul_sum]
      obtain ⟨_,_,_,_,_,_,H⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
      apply Finset.sum_le_sum
      intro β _
      have : Nonempty (Fin (r+m)) := ⟨⟨0, by have := NeZero.pos m; omega⟩⟩
      have : IsFiniteMeasure (μ β).variation :=
        topCoefficient_finiteVariation T (mul_pos hs hL) s hs
          (H T (mul_pos hs hL) hside).continuous top 0 M χ β j
      exact color_le D L β (μ β) J (fun i => packet7C3WardSpatialProfile_continuous _ _ _)
        κ (K*R) P E hP (hE hf β)
    have hp : (finSumFinEquiv.symm (⟨0,by omega⟩ : Fin (f+m)) : Fin f ⊕ Fin m) = j := by
      apply finSumFinEquiv.injective
      exact (finSumFinEquiv.apply_symm_apply _).trans (Fin.ext rfl)
    have hw : W r m f = R * ∑ c, ∑ β, V c β := by
      unfold W nativeUVC3TopSteinerInputMass
      rw [dite_eq_left hf]
      simp only [hp]
      rfl
    rw [hw]
    refine (mul_le_mul' le_rfl hsum).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_mul' (mul_le_mul' hB le_rfl) le_rfl).trans_eq (by ac_rfl)
  · rw [Finset.sum_eq_zero (fun u hu => ?_), enorm_zero]
    · exact zero_le
    · rw [pinnedWord_off D g L hL hs top M ω S a r u (by rw [(Finset.mem_filter.mp hu).2]; exact hf),
        zero_mul]

end Endpoint

/-- The dressed split for free choices of the three even incoming marks. -/
theorem read_step_of_guards
    (G : AdaptedInfraredCutoffData) (g : ℝ) (L : ℝ) (hL : 0 < L)
    (j : ℕ) (A : Marks G L) :
    let P := packet7C3Parameters G
    let c := packet7InitialRadius G
    let V := gmt20NativePotential P packet7C3UVProfile c packet7Gaussian g
    let z := P.scalarRatio (limitLocalValues c (V j))
    let K := localQuadratic c L (fun _ => 0) (fun w =>
      (z * Complex.I * P.sqrtDisc, -z * ((w : ℤ) : ℂ) * P.sqrtDisc))
    let W := packet7C3WardAbsorbedWeight G g L j A
    let T := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L j) (V j L) A
    let N := packet7C3IntegrateMarks (packet7C3RetainedCovariance G L (j+1))
      (V (j+1) L) W.normalizedMarks
    ‖z‖ < 1 → scalarPart (V j L) = 0 →
    (∀ S : Finset (Fin (4 * irDim c L)), ¬ Even S.card →
      (basis _).repr (V j L - K) S = 0 ∧ (basis _).repr A.1 S = 0 ∧
      (basis _).repr A.2.1 S = 0 ∧ (basis _).repr A.2.2 S = 0) →
    scalarPart W.ordinary ≠ 0 → scalarPart T.ordinary ≠ 0 →
    scalarPart N.ordinary ≠ 0 →
      scalarPart (read G g L true j A.1 A.2.1 A.2.2) =
        scalarPart (read G g L false j A.1 A.2.1 A.2.2) +
          scalarPart (read G g L true (j+1) (nativeReceivingTransfer G g L j A.1)
            (nativeReceivingTransfer G g L j A.2.1) (advance G g L j A.1 A.2.1 A.2.2)) := by
  intro P c V z K W T N hz hV hEven hW hT hT'
  let C := P.shellCovariance c L j z
  let D := packet7C3RetainedCovariance G L (j+1)
  let χ i := (P.irCutoff c j (adaptedMode L ((irEquiv c L).symm i).1.val) : ℂ)
  let δ := ∏ i, (1 + z * χ i)
  have hδ : δ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => packet7C3_ratioGuard P c j z hz _
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq ((1+z)⁻¹) (n := 2) (by decide)
  let R := torus (fun _ : Fin (4*irDim c L) => a)
  let Y := R (V j L - K)
  let B := (R A.1, R A.2.1, R A.2.2)
  let Q := packet7C3IntegrateMarks (C + D) Y B
  have hRescale (X : Alg (irDim c L))
      (he : ∀ S, ¬ Even S.card → (basis _).repr X S = 0) :
      rescaleEven (1+z)⁻¹ X = R X := by
    rw [← ha]
    exact packet7C3Ward_rescaleEven_eq_substitution a X he
  have hW' : W = packet7C3IntegrateMarks C Y B := by
    change packet7C3IntegrateMarks C (rescaleEven (1+z)⁻¹ (V j L-K))
      (rescaleEven (1+z)⁻¹ A.1, rescaleEven (1+z)⁻¹ A.2.1,
        rescaleEven (1+z)⁻¹ A.2.2) = _
    rw [hRescale _ (fun S h => (hEven S h).1),
      hRescale _ (fun S h => (hEven S h).2.1),
      hRescale _ (fun S h => (hEven S h).2.2.1),
      hRescale _ (fun S h => (hEven S h).2.2.2)]
  have hTNext : N = packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks := by
    change packet7C3IntegrateMarks D (V (j+1) L) W.normalizedMarks =
      packet7C3IntegrateMarks D (logNormalized W.ordinary) W.normalizedMarks
    rw [packet7C3WardAbsorbedWeight_ordinary G g L j A]
  have hMoment (X : Alg (irDim c L)) :
      scalarPart (partialWick (packet7C3RetainedCovariance G L j)
        (expTrunc (substitute (V j L)) * substitute X)) =
        δ * scalarPart (partialWick (C+D) (expTrunc (substitute Y) * substitute (R X))) :=
    packet7C3WardDressedMoment_eq_of_fieldSubstitution G L hL j z a hz ha (V j L) X hV
  have h₀ : scalarPart T.ordinary = δ * scalarPart Q.ordinary := by
    simpa only [T, Q, packet7C3IntegrateMarks, map_one, mul_one] using hMoment 1
  have h₁ : scalarPart T.left = δ * scalarPart Q.left := by
    exact hMoment A.1
  have h₂ : scalarPart T.right = δ * scalarPart Q.right := by
    exact hMoment A.2.1
  have h₁₂ : scalarPart T.mixed = δ * scalarPart Q.mixed := by
    simpa only [T, Q, packet7C3IntegrateMarks, B, map_add, map_mul] using
      hMoment (A.2.2 + A.1 * A.2.1)
  have hQ : scalarPart Q.ordinary ≠ 0 := by
    intro h
    exact hT (h₀.trans (by rw [h, mul_zero]))
  have h₁ := T.scalarPart_mixedLog_eq_of_sharedFactor Q δ hδ hQ h₀ h₁ h₂ h₁₂
  have h₂ := packet7C3WardIntegrateMarks_mixedLog_add_of_guards C D Y B
  have hA := singleton_step G g L j A
  rw [← hA.1, ← hA.2]
  change scalarPart T.mixedLog = scalarPart W.mixedLog + scalarPart N.mixedLog
  rw [h₁, hTNext, hW'] at ⊢
  rw [hTNext, hW'] at hT'
  rw [hW'] at hW
  exact h₂ hW hT' hQ

/-- A local estimate on representatives of even insertions. The index N
is the scale of the joint last integral. -/
structure ShellDecay (N : ℕ) (R : ℕ → Field D L → ℝ≥0∞ → Prop) : Prop where
  zero : ∀ k ≤ N, R k 0 0
  step : ∀ k < N, ∀ x a, R k x a →
    R (k+1) (nativeReceivingTransfer D g L k x) (ENNReal.ofReal q * a) ∧
    ‖scalarPart (read D g L false k 0 0 x)‖ₑ + ENNReal.ofReal q * a ≤ a
  join : ∀ k < N, ∀ x a y b, R k x a → R k y b →
    ∃ c, R (k+1) (advance D g L k x y 0) c ∧
      ‖scalarPart (read D g L false k x y 0)‖ₑ +
        (c + (ENNReal.ofReal q * a) * (ENNReal.ofReal q * b)) ≤ a*b
  lastOne : ∀ x a, R N x a → ‖scalarPart (read D g L true N 0 0 x)‖ₑ ≤ a
  lastTwo : ∀ x a y b, R N x a → R N y b →
    ‖scalarPart (read D g L true N x y 0)‖ₑ ≤ a*b
  decompose : ∀ k < N, ∀ x a y b z c, R k x a → R k y b → R k z c →
    scalarPart (read D g L true k x y z) = scalarPart (read D g L false k x y z) +
      scalarPart (read D g L true (k+1) (nativeReceivingTransfer D g L k x)
        (nativeReceivingTransfer D g L k y) (advance D g L k x y z))

section Shell
variable {D g L} {N : ℕ}
    {R : ℕ → Field D L → ℝ≥0∞ → Prop} (h : ShellDecay D g L N R)
include h

theorem ShellDecay.evolve {k n : ℕ} (hn : k+n ≤ N) {x a} (hx : R k x a) :
    R (k+n) (sourceRemainderEvolution (nativeReceivingTransfer D g L) k (k+n) x)
      (ENNReal.ofReal q ^ n * a) := by
  induction n with
  | zero => simpa only [Nat.add_zero, sourceRemainderEvolution_self, LinearMap.id_apply,
      pow_zero, one_mul] using hx
  | succ n ih =>
    rw [← Nat.add_assoc, sourceRemainderEvolution, ite_eq_left (Nat.le_add_right k n),
      LinearMap.comp_apply, pow_succ', mul_assoc]
    exact (h.step _ hn _ _ (ih (by omega))).1

theorem ShellDecay.single {k : ℕ} (hk : k ≤ N) {x a} (hx : R k x a) :
    ‖scalarPart (read D g L true k 0 0 x)‖ₑ ≤ a := by
  induction e : N-k generalizing k x a with
  | zero =>
    have he : k = N := by omega
    subst k
    exact h.lastOne _ _ hx
  | succ n ih =>
    have lt : k < N := by omega
    have hz := h.zero k hk
    rw [h.decompose k lt _ _ _ _ _ _ hz hz hx, map_zero, advance_eq_transfer]
    obtain ⟨hnext,hnow⟩ := h.step k lt _ _ hx
    exact (enorm_add_le _ _).trans ((add_le_add le_rfl
      (ih (k := k+1) lt hnext (by omega))).trans hnow)

theorem ShellDecay.pair {k : ℕ} (hk : k ≤ N) {x a y b} (hx : R k x a) (hy : R k y b) :
    ‖scalarPart (read D g L true k x y 0)‖ₑ ≤ a*b := by
  induction e : N-k generalizing k x a y b with
  | zero =>
    have he : k = N := by omega
    subst k
    exact h.lastTwo _ _ _ _ hx hy
  | succ n ih =>
    have lt : k < N := by omega
    have hs := split D g L true (k+1) (nativeReceivingTransfer D g L k x)
      (nativeReceivingTransfer D g L k y) (advance D g L k x y 0) 0
    rw [add_zero] at hs
    rw [h.decompose k lt _ _ _ _ _ _ hx hy (h.zero k hk), hs, map_add]
    obtain ⟨c,hc,hnow⟩ := h.join k lt _ _ _ _ hx hy
    have hpair := ih (k := k+1) lt (h.step k lt _ _ hx).1 (h.step k lt _ _ hy).1 (by omega)
    exact (enorm_add_le _ _).trans ((add_le_add le_rfl ((enorm_add_le _ _).trans
      (add_le_add (h.single lt hc) hpair))).trans hnow)

theorem ShellDecay.stem_le {k n : ℕ} (hn : k+n ≤ N) {x a} (hx : R k x a) :
    ‖stem D g L true n k x‖ₑ ≤ ENNReal.ofReal q ^ n * a := by
  rw [stem_eq_evolution]
  exact h.single hn (h.evolve hn hx)

theorem ShellDecay.merger_le (j : ℕ) (n : Option ℕ)
    (hn : (match n with | none => j | some i => j+1+i) ≤ N)
    {x a y b} (hx : R 0 x a) (hy : R 0 y b) :
    ‖merger D g L j n x y‖ₑ ≤
      ((ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0) * a) * b := by
  have hj : j ≤ N := by
    cases n with
    | none => exact hn
    | some i => change j+1+i ≤ N at hn; omega
  let U := sourceRemainderEvolution (nativeReceivingTransfer D g L) 0 j
  have up {z d} (hz : R 0 z d) : R j (U z) (ENNReal.ofReal q ^ j * d) := by
    simpa only [zero_add] using h.evolve (n := j) (by omega) hz
  rw [two_mul, pow_add]
  cases n with
  | none =>
    simp only [merger, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
      fresh_apply, Option.getD, pow_zero, mul_one]
    exact (h.pair hj (up hx) (up hy)).trans_eq (by ac_rfl)
  | some i =>
    change j+1+i ≤ N at hn
    obtain ⟨c,hc,he⟩ := h.join j (by omega) _ _ _ _ (up hx) (up hy)
    have hle : c ≤ (ENNReal.ofReal q ^ j * a) * (ENNReal.ofReal q ^ j * b) :=
      le_trans (le_add_left (le_add_right le_rfl)) he
    simp only [merger, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, fresh_apply,
      LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Algebra.linearMap_apply, stemLinear_apply, Option.getD]
    exact (h.stem_le hn hc).trans ((mul_le_mul' le_rfl hle).trans_eq (by ac_rfl))

end Shell

/-- Dual estimate on one signed exterior degree. -/
def DegreeControl (R : ℕ → Field D L → ℝ≥0∞ → Prop)
    (C : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) → ℂ)
    (f : ℕ) (w : ℝ≥0∞) : Prop :=
  ∀ (K : ℝ≥0∞) (E : Field D L →ₗ[ℂ] ℂ), (∀ x a, R 0 x a → ‖E x‖ₑ ≤ K*a) →
    ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      C u * E (basis _ u)‖ₑ ≤ K*w

theorem degreeControl_of_pointWord {m : ℕ} [NeZero m]
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin m → ℤˣ)
    (S : Fin m → Finset (ℤ × ℤ)) (a : Fin m → (ℤ × ℤ) → ℂ)
    (R : ℕ → Field D L → ℝ≥0∞ → Prop) (r f : ℕ) (G Z B P : ℝ≥0∞) (κ ε : ℝ)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    ‖wordFactor D g L ω r‖ₑ * P ≤ B * (G^r * Z^m) →
    (∀ x : Slots f m, (∫⁻ b : ReferenceUVSquareTorus T,
      ‖profileProduct T J (referenceUV_restoreLift T (b,x))‖ₑ) ≤ P) →
    (2 ≤ f ∧ Even f → ∀ β : Fin f → Bool × Bool, ∀ y : Slots f m,
      R 0 (pointWord D L β y) (ENNReal.ofReal (ε⁻¹^f) * referenceUV_torusSteinerWeight T κ y)) →
    DegreeControl D L R (pinnedWord D g L hL hs top M ω S a r) f
      (B * (G^r * Z^m * W r m f)) := by
  intro s T J W hB hP hr K E hE
  rw [← mul_assoc, mul_comm K B]
  apply pinnedWord_degree_le_of_pointWord D g L hL hs top M ω S a r f G Z B P K κ ε
    hside E hB hP
  intro hf β y
  rw [mul_assoc]
  exact hE _ _ (hr hf β y)

section Responses
variable {D g L} {N : ℕ} {R : ℕ → Field D L → ℝ≥0∞ → Prop}
  {C F : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) → ℂ}
  {f d : ℕ} {w v : ℝ≥0∞}

theorem stem_degree_of_shellDecay (h : ShellDecay D g L N R) (hc : DegreeControl D L R C f w)
    (H : ℕ) (hH : H ≤ N) :
    ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      C u * stem D g L true H 0 (basis _ u)‖ₑ ≤ ENNReal.ofReal q ^ H * w :=
  hc _ (stemLinear D g L true H 0) (fun _ _ hx => h.stem_le (by omega) hx)

theorem pair_degree_of_shellDecay (h : ShellDecay D g L N R) (hc : DegreeControl D L R C f w)
    (hf : DegreeControl D L R F d v) (j : ℕ) (n : Option ℕ)
    (hn : (match n with | none => j | some i => j+1+i) ≤ N) :
    ‖∑ t : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with t.card = d,
      F t * ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
        C u * merger D g L j n (basis _ u) (basis _ t)‖ₑ ≤
        ((ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0) * w) * v := by
  let E := merger D g L j n
  let K := ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0
  let B := ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f, C u • E (basis _ u)
  have hb (y b) (hy : R 0 y b) : ‖B y‖ₑ ≤ K*w*b := by
    rw [mul_right_comm]
    have hh (x a) (hx : R 0 x a) : ‖E.flip y x‖ₑ ≤ K*b*a :=
      (h.merger_le j n hn hx hy).trans_eq (mul_right_comm _ _ _)
    simpa only [B, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.flip_apply] using hc (K*b) (E.flip y) hh
  simpa only [B, E, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hf (K*w) B hb

end Responses

theorem profileProduct_one {f : ℕ} (T : ℝ) [Fact (0 < T)]
    (J : Fin 1 → ReferenceUVSquareTorus T → ℂ) (x : Slots f 1) :
    (∫⁻ b : ReferenceUVSquareTorus T,
      ‖profileProduct T J (referenceUV_restoreLift T (b,x))‖ₑ) =
      ∫⁻ z, ‖J 0 z‖ₑ := by
  have : (volume : Measure (ReferenceUVSquareTorus T)).IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle T)).prod volume).IsAddLeftInvariant
    infer_instance
  simp only [profileProduct, Fin.prod_univ_one, referenceUV_restoreLift,
    referenceUV_squareCellLift_quotient]
  exact lintegral_add_left_eq_self (μ := (volume : Measure (ReferenceUVSquareTorus T)))
    (fun z => ‖J 0 z‖ₑ) (referenceUV_toSquareTorus T (x (.inr 0)))

theorem profileProduct_two {f : ℕ} (T : ℝ) [Fact (0 < T)]
    (J : Fin 2 → ReferenceUVSquareTorus T → ℂ) (hm : Measurable (J 0))
    (B : ℝ≥0∞) (hb : ∀ z, ‖J 1 z‖ₑ ≤ B) (x : Slots f 2) :
    (∫⁻ b : ReferenceUVSquareTorus T,
      ‖profileProduct T J (referenceUV_restoreLift T (b,x))‖ₑ) ≤
      (∫⁻ z, ‖J 0 z‖ₑ) * B := by
  have : (volume : Measure (ReferenceUVSquareTorus T)).IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle T)).prod volume).IsAddLeftInvariant
    infer_instance
  simp only [profileProduct, Fin.prod_univ_two, referenceUV_restoreLift,
    referenceUV_squareCellLift_quotient, enorm_mul]
  let v := referenceUV_toSquareTorus T (x (.inr 0))
  have h : Measurable (fun b => ‖J 0 (v+b)‖ₑ) := (hm.comp (measurable_const.add measurable_id)).enorm
  refine le_trans (b := ∫⁻ b, ‖J 0 (v+b)‖ₑ * B) ?_ ?_
  · exact lintegral_mono fun b => mul_le_mul' le_rfl (hb _)
  refine (lintegral_mul_const B h).trans_le ?_
  exact (congrArg (fun p : ℝ≥0∞ => p * B) (lintegral_add_left_eq_self
    (μ := (volume : Measure (ReferenceUVSquareTorus T))) (fun z => ‖J 0 z‖ₑ) v)).le

theorem wordFactor_le {m : ℕ} (ω : Fin m → ℤˣ) (r : ℕ) (G Z B P : ℝ≥0∞)
    (hg : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G)
    (hB : ‖wordFactor D g L ω 0‖ₑ * P ≤ B * Z^m) :
    ‖wordFactor D g L ω r‖ₑ * P ≤ B * (G^r * Z^m) := by
  have he : wordFactor D g L ω r =
      ((g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ))^r * wordFactor D g L ω 0 := by
    simp only [wordFactor, pow_zero, one_mul, mul_assoc]
  rw [he, enorm_mul, enorm_pow, mul_assoc]
  exact (mul_le_mul' (pow_le_pow_left' hg r) hB).trans_eq (mul_left_comm _ _ _)

/-- Local spatial input at a period permitting a run through H. The
terminal scale and representatives are common to both types of endpoint. -/
def PointShellDecay [Fact (0 < (packet7InitialRadius D / 2)*L)] (κ ε : ℝ) (H : ℕ) : Prop :=
  ∃ N ≥ H, ∃ R : ℕ → Field D L → ℝ≥0∞ → Prop, ShellDecay D g L N R ∧
    ∀ m : ℕ, 1 ≤ m → m ≤ 2 → ∀ f : ℕ, 2 ≤ f ∧ Even f →
      ∀ β : Fin f → Bool × Bool, ∀ y : Slots f m,
        R 0 (pointWord D L β y) (ENNReal.ofReal (ε⁻¹^f) *
          referenceUV_torusSteinerWeight ((packet7InitialRadius D / 2)*L) κ y)

/-- The mixed UV degree premise with the same fugacities and field reserve. -/
theorem pinnedWord_stem_degree_of_pointShellDecay
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin 2 → ℤˣ)
    (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (G Z B : ℝ≥0∞) (κ ε A : ℝ) (hA : 0 ≤ A)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) (H : ℕ)
    (hloc : PointShellDecay D g L κ ε H)
    (hg : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    (∀ z, ‖J 1 z‖ₑ ≤ B) →
    ‖wordFactor D g L ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ) * B) ≤ ENNReal.ofReal A * Z^2 →
    ∀ r f, ‖∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
      pinnedWord D g L hL hs top M ω S a r u * stem D g L true H 0 (basis _ u)‖ₑ ≤
        ENNReal.ofReal (A * q^H) * (G^r * Z^2 * W r 2 f) := by
  intro s T J W hb ha r f
  obtain ⟨N,hN,R,h,hr⟩ := hloc
  let P := (∫⁻ z, ‖J 0 z‖ₑ) * B
  have hJ : Continuous (J 0) := packet7C3WardSpatialProfile_continuous _ _ _
  have hc := degreeControl_of_pointWord D g L hL hs top M ω S a R r f G Z (ENNReal.ofReal A)
    P κ ε hside (wordFactor_le D g L ω r G Z (ENNReal.ofReal A) P hg ha)
    (profileProduct_two T J hJ.measurable B hb) (hr 2 (by decide) le_rfl f)
  have hq : 0 < q := two_rpow_neg_pos _
  rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hq.le,
    mul_comm (ENNReal.ofReal A), mul_assoc]
  exact stem_degree_of_shellDecay h hc H hN

/-- The two singletons share the same run through the prescribed depth. -/
theorem pinnedWord_pair_degree_of_pointShellDecay
    [Fact (0 < (packet7InitialRadius D / 2)*L)]
    (hL : 0 < L) (hs : 0 < packet7InitialRadius D / 2)
    (top : NativeUVC3TopDilation) (M : ℕ) (ω : Fin 2 → ℤˣ)
    (S : Fin 2 → Finset (ℤ × ℤ)) (a : Fin 2 → (ℤ × ℤ) → ℂ)
    (G Z : ℝ≥0∞) (B : Fin 2 → ℝ≥0∞) (κ ε : ℝ)
    (hside : 1 ≤ (packet7InitialRadius D / 2)*L) (j : ℕ) (n : Option ℕ)
    (hloc : PointShellDecay D g L κ ε (match n with | none => j | some k => j+1+k))
    (hg : ‖(g : ℂ) / ((packet7C3Parameters D).discriminant : ℂ)‖ₑ ≤ G) :
    let s := packet7InitialRadius D / 2
    let T := s*L
    let J i := packet7C3WardSpatialProfile T (S i) (a i)
    let W := nativeUVC3TopSteinerInputMass T s (mul_pos hs hL) hs top M 0 κ ε⁻¹
    let C i := pinnedWord D g L hL hs top M (fun _ : Fin 1 => ω i) (fun _ => S i) (fun _ => a i)
    (∀ i, ‖wordFactor D g L (fun _ : Fin 1 => ω i) 0‖ₑ * (∫⁻ z, ‖J i z‖ₑ) ≤ B i * Z^1) →
    ∀ r f l d, ‖∑ v : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with v.card = d,
      C 1 l v * ∑ u : Finset (Fin (4 * irDim (packet7InitialRadius D) L)) with u.card = f,
        C 0 r u * merger D g L j n (basis _ u) (basis _ v)‖ₑ ≤
      ((B 0 * B 1 * (ENNReal.ofReal q ^ (2*j) * ENNReal.ofReal q ^ n.getD 0)) *
        (G^r * Z^1 * W r 1 f)) * (G^l * Z^1 * W l 1 d) := by
  intro s T J W C hB r f l d
  obtain ⟨N,hN,R,h,hr⟩ := hloc
  have hc (i : Fin 2) (p e : ℕ) :
      DegreeControl D L R (C i p) e (B i * (G^p * Z^1 * W p 1 e)) := by
    apply degreeControl_of_pointWord D g L hL hs top M (fun _ : Fin 1 => ω i)
      (fun _ => S i) (fun _ => a i) R p e G Z (B i) (∫⁻ z, ‖J i z‖ₑ) κ ε hside
    · exact wordFactor_le D g L (fun _ : Fin 1 => ω i) p G Z _ _ hg (hB i)
    · intro x
      exact (profileProduct_one T (fun _ => J i) x).le
    · exact hr 1 le_rfl (by decide) e
  exact (pair_degree_of_shellDecay h (hc 0 r f) (hc 1 l d) j n hN).trans_eq (by ac_rfl)

end
end TiltedIsing.Impl.RG.Weak51.WardMerger
end
