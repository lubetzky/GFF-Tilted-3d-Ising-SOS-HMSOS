-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledTaylor
public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledQuarticMass
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusProbe
import TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledReadSmooth
import TiltedIsing.Impl.RG.ReferenceUVTorusWrappedMeasure
import TiltedIsing.Impl.RG.ReferencePlanarFirstOrderJetRealization
import Mathlib.Tactic

/-! # Native quartic readout on the coherent Taylor chart -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Replacing the representatives of an ordered field word applies
its antiperiodic image character to each occurrence. The coherent
chart and the native readout use the same relative torus tuple. -/
theorem nativeRetainedRead_eq_coherent_atPin
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin f → Bool × Bool)
    (pin : Fin f ⊕ Fin m) (x u : (Fin f ⊕ Fin m) → ℝ × ℝ)
    (hq : ∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i) :
    let img i := referenceUV_liftImageIndex T (x i - x pin) (u i)
    nativeCenteredRetainedRead c L T a read f β (fun i => x (.inl i) - x pin) =
      referenceUV_liftSign img * nativeCenteredRetainedRead c L T a read f β (u ∘ Sum.inl) := by
  intro img
  let y (i : Fin f) := x (.inl i) - x pin
  let sign (i : Fin f) := referenceDensityTorusImageSign (img (.inl i))
  have hprod : referenceUV_liftSign img = ∏ i, sign i := by
    simp [referenceUV_liftSign, sign]
  have he (i : Fin f) :
      u (.inl i) = y i + referenceUV_imageDisplacement T (img (.inl i)) :=
    referenceUV_add_image_of_quotient_eq T _ _ (hq (.inl i))
  have hlift : nativeCenteredRetainedRead c L T a read f β (u ∘ Sum.inl) =
      (∏ i, sign i) * nativeCenteredRetainedRead c L T a read f β y := by
    unfold nativeCenteredRetainedRead
    simp only [Function.comp_apply, he, nativeCenteredRetainedProbe_add_image c L T
      (Fact.out : 0 < T)]
    change read (ExteriorAlgebra.ιMulti ℂ f (fun l => sign l •
      packet7C3RetainedPositionProbe c L T a (β l) (y l))) = _
    rw [AlternatingMap.map_smul_univ, map_smul, smul_eq_mul]
  rw [hprod, hlift, ← mul_assoc, ← pow_two, ← Finset.prod_pow]
  rw [Finset.prod_eq_one (fun i _ => referenceUV_imageSign_sq _), one_mul]

/-- The sign of the coherent lift is inserted before transporting a
Taylor coefficient. Restricting to its two signs preserves the
variation bound in the incoming coordinates. -/
theorem nativeRetainedRead_coherent_pair_atPin
    {f m : ℕ} (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin f → Bool × Bool)
    (pin : Fin f ⊕ Fin m)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : ((Fin f ⊕ Fin m) → ℝ × ℝ) → (Fin f ⊕ Fin m) → ℝ × ℝ) (hu : Measurable u)
    (hq : ∀ x i, referenceUV_toSquareTorus T (u x i) = referenceUV_relativeTorusPositions T pin x i) :
    let X := (Fin f ⊕ Fin m) → ℝ × ℝ
    let img (x : X) (i : Fin f ⊕ Fin m) := referenceUV_liftImageIndex T (x i - x pin) (u x i)
    let S := {x | referenceUV_liftSign (img x) = 1}
    let η := μ.restrict S - μ.restrict Sᶜ
    let B := ContinuousLinearMap.mul ℝ ℂ
    let F (y : X) := nativeCenteredRetainedRead c L T a read f β (y ∘ Sum.inl)
    η.variation ≤ μ.variation ∧
      (∫ᵛ x, F (fun i => x i - x pin) ∂[B; μ]) = ∫ᵛ x, F (u x) ∂[B; η] := by
  classical
  intro X img S η B F
  have himg : Measurable img := Measurable.of_eval fun i =>
    (referenceUV_liftImageIndex_measurable T).comp
      (((measurable_pi_apply i).sub (measurable_pi_apply pin)).prodMk
        ((measurable_pi_apply i).comp hu))
  have hS : MeasurableSet S :=
    ((measurable_of_countable referenceUV_liftSign).comp himg) (measurableSet_singleton 1)
  have hη : η.variation ≤ μ.variation := by
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [VectorMeasure.variation_restrict hS, VectorMeasure.variation_restrict hS.compl,
      Measure.restrict_add_restrict_compl hS]
  refine ⟨hη, ?_⟩
  obtain ⟨hF, C, hC⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a read f β
  have hFm : Measurable F :=
    hF.comp (Measurable.of_eval fun i => measurable_pi_apply (Sum.inl i))
  have hrel : Measurable (fun x : X => fun i => x i - x pin) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).sub (measurable_pi_apply pin)
  have hFi : μ.Integrable (fun x => F (fun i => x i - x pin)) :=
    Integrable.of_bound (hFm.comp hrel).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC _)
  have hUi : μ.Integrable (F ∘ u) :=
    Integrable.of_bound (hFm.comp hu).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun x => hC _)
  have hp : ∀ x, F (fun i => x i - x pin) = referenceUV_liftSign (img x) * F (u x) :=
    fun x => nativeRetainedRead_eq_coherent_atPin c L T a read β pin x (u x) (hq x)
  have hleft := VectorMeasure.setIntegral_congr_fun (μ := μ) (B := B)
    (show EqOn (fun x => F (fun i => x i - x pin)) (F ∘ u) S from fun x hx => by
      change F (fun i => x i - x pin) = F (u x)
      simpa only [(show referenceUV_liftSign (img x) = 1 from hx), one_mul] using hp x)
  have hright := VectorMeasure.setIntegral_congr_fun (μ := μ) (B := B)
    (show EqOn (fun x => F (fun i => x i - x pin)) (-(F ∘ u)) Sᶜ from fun x hx => by
      have hsign := (referenceUV_wrapSign_one_or_neg_one (img x)).resolve_left hx
      change F (fun i => x i - x pin) = -F (u x)
      simpa only [hsign, neg_one_mul] using hp x)
  calc
    _ = (∫ᵛ x in S, F (fun i => x i - x pin) ∂[B; μ]) + ∫ᵛ x in Sᶜ, F (fun i => x i - x pin) ∂[B; μ] := by
      rw [← VectorMeasure.integral_add_vectorMeasure
        (hFi.integrableOn (s := S)) (hFi.integrableOn (s := Sᶜ)),
        VectorMeasure.restrict_add_restrict_compl hS]
    _ = _ := by
      rw [hleft, hright, VectorMeasure.integral_neg, ← sub_eq_add_neg]
      exact (VectorMeasure.integral_sub_vectorMeasure
        (hUi.integrableOn (s := S)) (hUi.integrableOn (s := Sᶜ))).symm

/-- Replacing the representatives of an ordered quartic word applies
its antiperiodic image character to each occurrence. The coherent
chart and the native readout use the same relative torus tuple. -/
theorem nativeOrdinaryQuarticRead_eq_coherent_of_translate
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin 4 → Bool × Bool)
    (hshift : ∀ (y : Fin 4 → ℝ × ℝ) (z : ℝ × ℝ),
      nativeCenteredRetainedRead c L T a read 4 β (fun i => y i+z) =
        nativeCenteredRetainedRead c L T a read 4 β y)
    (pin : Fin 4 ⊕ Fin 0) (x u : (Fin 4 ⊕ Fin 0) → ℝ × ℝ)
    (hq : ∀ i, referenceUV_toSquareTorus T (u i) = referenceUV_relativeTorusPositions T pin x i) :
    let img i := referenceUV_liftImageIndex T (x i - x pin) (u i)
    nativeCenteredRetainedRead c L T a read 4 β (x ∘ Sum.inl) =
      referenceUV_liftSign img * nativeCenteredRetainedRead c L T a read 4 β (u ∘ Sum.inl) := by
  intro img
  have hrel := hshift (x ∘ Sum.inl) (-x pin)
  change nativeCenteredRetainedRead c L T a read 4 β (fun i => x (.inl i) - x pin) = _ at hrel
  rw [← hrel]
  exact nativeRetainedRead_eq_coherent_atPin c L T a read β pin x u hq

/-- The sign of the coherent lift is inserted before transporting a
Taylor coefficient. Restricting to its two signs preserves the
variation bound in the incoming coordinates. -/
theorem nativeOrdinaryQuarticRead_coherent_pair_of_translate
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin 4 → Bool × Bool)
    (hshift : ∀ (y : Fin 4 → ℝ × ℝ) (z : ℝ × ℝ),
      nativeCenteredRetainedRead c L T a read 4 β (fun i => y i+z) =
        nativeCenteredRetainedRead c L T a read 4 β y)
    (pin : Fin 4 ⊕ Fin 0)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (u : ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) → (Fin 4 ⊕ Fin 0) → ℝ × ℝ) (hu : Measurable u)
    (hq : ∀ x i, referenceUV_toSquareTorus T (u x i) = referenceUV_relativeTorusPositions T pin x i) :
    let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
    let img (x : X) (i : Fin 4 ⊕ Fin 0) := referenceUV_liftImageIndex T (x i - x pin) (u x i)
    let S := {x | referenceUV_liftSign (img x) = 1}
    let η := μ.restrict S - μ.restrict Sᶜ
    let B := ContinuousLinearMap.mul ℝ ℂ
    let F (y : X) := nativeCenteredRetainedRead c L T a read 4 β (y ∘ Sum.inl)
    η.variation ≤ μ.variation ∧
      (∫ᵛ x, F x ∂[B; μ]) = ∫ᵛ x, F (u x) ∂[B; η] := by
  intro X img S η B F
  have hrel (x : X) : F (fun i => x i - x pin) = F x := by
    change nativeCenteredRetainedRead c L T a read 4 β
      (fun i => x (.inl i) - x pin) = _
    exact hshift (x ∘ Sum.inl) (-x pin)
  have hp := nativeRetainedRead_coherent_pair_atPin c L T a read β pin μ u hu hq
  dsimp only at hp
  refine ⟨hp.1, ?_⟩
  have hpair := hp.2
  change (∫ᵛ x, F (fun i => x i - x pin) ∂[B; μ]) = ∫ᵛ x, F (u x) ∂[B; η] at hpair
  simp only [hrel] at hpair
  exact hpair

/-- The partial derivative appearing in a Taylor test is
exactly the derivative-labelled native readout at that occurrence. -/
theorem nativeRetainedRead_fderiv_single
    {f q : ℕ} (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin f → Bool × Bool) (y : (Fin f ⊕ Fin q) → ℝ × ℝ) (i : Fin f) (v : ℝ × ℝ) :
    let F (z : (Fin f ⊕ Fin q) → ℝ × ℝ) :=
      nativeCenteredRetainedRead c L T a read f β (z ∘ Sum.inl)
    DifferentiableAt ℝ F y →
      fderiv ℝ F y (Pi.single (.inl i) v) =
        read (ExteriorAlgebra.ιMulti ℂ f (fun l =>
          nativeOrdinaryOccurrenceJet c L T a (β l) (if l = i then [v] else []) (y (.inl l)))) := by
  classical
  intro F hF
  let dir : (Fin f ⊕ Fin q) → ℝ × ℝ := Pi.single (.inl i) v
  let Y (l : Fin f) := packet7C3RetainedPositionProbe c L T a (β l) (y (.inl l))
  have hpath : HasDerivAt (fun t : ℝ => y + t • dir) dir 0 :=
    by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const dir).const_add y
  have hFpath : HasDerivAt (fun t : ℝ => F (y + t • dir)) (fderiv ℝ F y dir) 0 := by
    have hd : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • dir) := by
      simpa only [zero_smul, add_zero] using hF.hasFDerivAt
    exact hd.comp_hasDerivAt 0 hpath
  have hjet := nativeOrdinaryOccurrenceJet_word_hasDerivAt c L T a read Y i (β i)
    [] (y (.inl i)) v 0
  dsimp only at hjet
  have hFn : (fun t : ℝ =>
      read (ExteriorAlgebra.ιMulti ℂ f (Function.update Y i (nativeOrdinaryOccurrenceJet
        c L T a (β i) [] (y (.inl i) + t • v))))) = fun t => F (y + t • dir) := by
    funext t
    unfold F nativeCenteredRetainedRead
    apply congrArg (fun Y => read (ExteriorAlgebra.ιMulti ℂ f Y))
    funext l
    by_cases hl : l = i
    · subst l
      simp [dir, nativeOrdinaryOccurrenceJet_nil]
    · simp [dir, hl, Y]
  have hdjet : Function.update Y i
      (nativeOrdinaryOccurrenceJet c L T a (β i) [v] (y (.inl i) + (0 : ℝ) • v)) =
      fun l => nativeOrdinaryOccurrenceJet c L T a (β l) (if l = i then [v] else []) (y (.inl l)) := by
    funext l
    by_cases hl : l = i
    · subst l
      simp
    · simp [hl, Y, nativeOrdinaryOccurrenceJet_nil]
  rw [hFn, hdjet] at hjet
  exact hFpath.unique hjet

/-- The finite-coefficient Taylor difference on a coherent chart
uses the unit-coordinate densities on the field occurrences. The
source coordinates are held fixed in the native readout. -/
theorem nativeRetainedRead_coherent_taylor_of_contDiff
    {f q : ℕ} (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin f → Bool × Bool)
    (η : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure η.variation]
    (pin : Fin f ⊕ Fin q)
    (u : ((Fin f ⊕ Fin q) → ℝ × ℝ) → (Fin f ⊕ Fin q) → ℝ × ℝ)
    (hu : Measurable u) (hpin : ∀ x, u x pin = 0)
    (hInt : ∀ i, Integrable (fun x => ‖u x i‖) η.variation) :
    let I := Fin f ⊕ Fin q
    let B := ContinuousLinearMap.mul ℝ ℂ
    let F (y : I → ℝ × ℝ) := nativeCenteredRetainedRead c L T a read f β (y ∘ Sum.inl)
    let e : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let m (i : I × Fin 2) (x : I → ℝ × ℝ) := ![(u x i.1).1,(u x i.1).2] i.2
    let J (i : I × Fin 2) := referencePlanar_p115_taylorJetMeasure 0 η u (m i)
    ∀ (_ : ContDiff ℝ 1 F) (K : ℝ), (∀ y, ‖fderiv ℝ F y‖ ≤ K) →
      (∫ᵛ x, (F (u x) - F 0) ∂[B; η]) =
        ∑ i : Fin f × Fin 2, ∫ᵛ y, read (ExteriorAlgebra.ιMulti ℂ f (fun l =>
          nativeOrdinaryOccurrenceJet c L T a (β l) (if l = i.1 then [e i.2] else []) (y (.inl l))))
          ∂[B; J (.inl i.1,i.2)] ∧
      ∀ j, J (pin,j) = 0 := by
  classical
  intro I B F e m J hF K hK
  let E (i : I × Fin 2) : I → ℝ × ℝ := Pi.single i.1 (e i.2)
  have hE (i : I × Fin 2) : ‖E i‖ ≤ 1 := by
    dsimp only [E]
    rw [Pi.norm_single]
    generalize i.2 = j
    fin_cases j <;> norm_num [e, Prod.norm_def]
  have hm (i : I × Fin 2) : Measurable (m i) := by
    have hi := (measurable_pi_apply i.1).comp hu
    obtain ⟨i,j⟩ := i
    fin_cases j
    · exact hi.fst
    · exact hi.snd
  have hmi (i : I × Fin 2) : Integrable (m i) η.variation := by
    refine (hInt i.1).mono' (hm i).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨i,j⟩ := i
    fin_cases j
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hcoords (x : I → ℝ × ℝ) : ∑ i, m i x • E i = u x := by
    rw [Fintype.sum_prod_type]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single i]
    · rw [Fin.sum_univ_two]
      simp [m, E, e]
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro b _
      simp [E, Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  refine ⟨?_, ?_⟩
  · rw [referencePlanar_p115_firstOrderRemainder_eq_jetPairings_of_coordinates
      η u hu E hE m hm hmi hcoords F hF K hK, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_sum_type]
    have hsource : (∑ i : Fin q, ∑ j : Fin 2,
        ∫ᵛ y, fderiv ℝ F y (E (.inr i,j)) ∂[B; J (.inr i,j)]) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      have hd (y : I → ℝ × ℝ) : fderiv ℝ F y (E (.inr i,j)) = 0 := by
        have hp : HasDerivAt (fun t : ℝ => y + t • E (.inr i,j)) (E (.inr i,j)) 0 :=
          by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (E (.inr i,j))).const_add y
        have hy : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • E (.inr i,j)) := by
          simpa using (hF.differentiable (by norm_num) y).hasFDerivAt
        have hc : (fun t : ℝ => F (y + t • E (.inr i,j))) = fun _ => F y := by
          funext t
          apply congrArg (nativeCenteredRetainedRead c L T a read f β)
          funext l
          simp [E]
        have hh := hy.comp_hasDerivAt 0 hp
        change HasDerivAt (fun t : ℝ => F (y + t • E (.inr i,j))) _ 0 at hh
        rw [hc] at hh
        exact hh.unique (hasDerivAt_const 0 (F y))
      simp only [hd, VectorMeasure.integral_zero]
    rw [hsource, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun G : (I → ℝ × ℝ) → ℂ => ∫ᵛ y, G y ∂[B; J (.inl i,j)])
    funext y
    exact nativeRetainedRead_fderiv_single c L T a read β y i (e j)
      (hF.differentiable (by norm_num) y)
  · intro j
    have hz : m (pin,j) = 0 := by
      funext x
      fin_cases j <;> simp [m, hpin x]
    simp [J, hz, referencePlanar_p115_taylorJetMeasure]

/-- The partial derivative appearing in a quartic Taylor test is
exactly the derivative-labelled native readout at that occurrence. -/
theorem nativeOrdinaryQuarticRead_fderiv_single
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (β : Fin 4 → Bool × Bool) (y : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) (i : Fin 4) (v : ℝ × ℝ) :
    let F (z : (Fin 4 ⊕ Fin 0) → ℝ × ℝ) :=
      nativeCenteredRetainedRead c L T a read 4 β (z ∘ Sum.inl)
    DifferentiableAt ℝ F y →
      fderiv ℝ F y (Pi.single (.inl i) v) =
        read (ExteriorAlgebra.ιMulti ℂ 4 (fun l =>
          nativeOrdinaryOccurrenceJet c L T a (β l) (if l = i then [v] else []) (y (.inl l)))) :=
  nativeRetainedRead_fderiv_single c L T a read β y i v

/-- The finite-coefficient Taylor difference on a coherent chart
uses the six unit-coordinate densities of the quartic trim. This is
the Taylor identity after inserting the chart character in `η`. -/
theorem nativeOrdinaryQuarticRead_coherent_taylor_of_contDiff
    (c L T : ℝ) (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin 4 → Bool × Bool)
    (η : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure η.variation]
    (pin : Fin 4 ⊕ Fin 0)
    (u : ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) → (Fin 4 ⊕ Fin 0) → ℝ × ℝ)
    (hu : Measurable u) (hpin : ∀ x, u x pin = 0)
    (hInt : ∀ i, Integrable (fun x => ‖u x i‖) η.variation) :
    let I := Fin 4 ⊕ Fin 0
    let B := ContinuousLinearMap.mul ℝ ℂ
    let F (y : I → ℝ × ℝ) := nativeCenteredRetainedRead c L T a read 4 β (y ∘ Sum.inl)
    let e : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let m (i : I × Fin 2) (x : I → ℝ × ℝ) := ![(u x i.1).1,(u x i.1).2] i.2
    let J (i : I × Fin 2) := referencePlanar_p115_taylorJetMeasure 0 η u (m i)
    ∀ (_ : ContDiff ℝ 1 F) (K : ℝ), (∀ y, ‖fderiv ℝ F y‖ ≤ K) →
      (∫ᵛ x, (F (u x) - F 0) ∂[B; η]) =
        ∑ i : Fin 4 × Fin 2, ∫ᵛ y, read (ExteriorAlgebra.ιMulti ℂ 4 (fun l =>
          nativeOrdinaryOccurrenceJet c L T a (β l) (if l = i.1 then [e i.2] else []) (y (.inl l))))
          ∂[B; J (.inl i.1,i.2)] ∧
      ∀ j, J (pin,j) = 0 :=
  nativeRetainedRead_coherent_taylor_of_contDiff c L T a read β η pin u hu hpin hInt

/-- Finite first-order subtraction at a chosen pin. For a quadratic
with one source, the pin can be the source occurrence. Each output
coefficient retains the source coordinate and has one field derivative.
The contact is bounded in the same incoming spatial budget. -/
theorem nativeRetainedRead_finiteTrim_atPin_withContactBound
    {f q : ℕ} (c L T κ : ℝ) [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (a : ℂ) (β : Fin f → Bool × Bool) (pin : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) < ⊤) :
    let X := (Fin f ⊕ Fin q) → ℝ × ℝ
    let B := ContinuousLinearMap.mul ℝ ℂ
    ∃ h : ℂ, ‖h‖ₑ ≤ (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) ∧
      ∃ J : Fin f × Fin 2 → VectorMeasure X ℂ,
      (∀ i, (∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂(J i).variation) ≤
        ENNReal.ofReal (8 * 720 / (κ/2)^6 * Real.exp (2*κ)) *
          ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) ∧
      (∀ i, Sum.inl i.1 = pin → J i = 0) ∧
      ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let F (y : X) := nativeCenteredRetainedRead c L T a read f β (y ∘ Sum.inl)
        (∫ᵛ x, F (fun i => x i - x pin) ∂[B; μ]) - F 0 * h =
          ∑ i : Fin f × Fin 2, ∫ᵛ y, read (ExteriorAlgebra.ιMulti ℂ f (fun l =>
            nativeOrdinaryOccurrenceJet c L T a (β l)
              (if l = i.1 then [(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i.2] else [])
              (y (.inl l)))) ∂[B; J i] := by
  classical
  intro X B
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨pin⟩
  obtain ⟨u, hu, hpin, hq, hℓ, _⟩ := exists_measurableOrdinarySteinerTuple_lift T pin 1 zero_lt_one
  let img (x : X) (i : Fin f ⊕ Fin q) := referenceUV_liftImageIndex T (x i - x pin) (u x i)
  let S := {x | referenceUV_liftSign (img x) = 1}
  let η := μ.restrict S - μ.restrict Sᶜ
  let m (i : (Fin f ⊕ Fin q) × Fin 2) (x : X) := ![(u x i.1).1,(u x i.1).2] i.2
  let J (i : (Fin f ⊕ Fin q) × Fin 2) := referencePlanar_p115_taylorJetMeasure 0 η u (m i)
  have himg : Measurable img := Measurable.of_eval fun i =>
    (referenceUV_liftImageIndex_measurable T).comp
      (((measurable_pi_apply i).sub (measurable_pi_apply pin)).prodMk
        ((measurable_pi_apply i).comp hu))
  have hS : MeasurableSet S :=
    ((measurable_of_countable referenceUV_liftSign).comp himg) (measurableSet_singleton 1)
  have hη : η.variation ≤ μ.variation := by
    refine VectorMeasure.variation_sub_le.trans_eq ?_
    rw [VectorMeasure.variation_restrict hS, VectorMeasure.variation_restrict hS.compl,
      Measure.restrict_add_restrict_compl hS]
  letI : IsFiniteMeasure η.variation := isFiniteMeasure_of_le _ hη
  have hm (i : (Fin f ⊕ Fin q) × Fin 2) : Measurable (m i) := by
    have hi := (measurable_pi_apply i.1).comp hu
    obtain ⟨i,j⟩ := i
    fin_cases j
    · exact hi.fst
    · exact hi.snd
  have hmnorm (i : (Fin f ⊕ Fin q) × Fin 2) (x : X) : ‖m i x‖ ≤ ‖u x i.1‖ := by
    obtain ⟨i,j⟩ := i
    fin_cases j
    · exact norm_fst_le _
    · exact norm_snd_le _
  have hmom (i : Fin f ⊕ Fin q) : Integrable (fun x => ‖u x i‖) η.variation := by
    refine ⟨((measurable_pi_apply i).comp hu).norm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let C : ℝ := 4/(2*κ)^2 + 2
    have hpt (x : X) : ‖‖u x i‖‖ₑ ≤
        ENNReal.ofReal C * referenceUV_torusSteinerWeight T κ x := by
      let A := Finset.univ.image (referenceUV_relativeTorusPositions T pin x)
      let N := referenceUV_steinerLength A
      have hN : 0 ≤ N := referenceUV_steinerLength_nonneg _ (Finset.univ_nonempty.image _)
      have huN : ‖u x i‖ ≤ (N+1)^2 := by
        have hi := referenceUV_sqrt_dist_le_steinerLength
          (Finset.mem_image_of_mem (u x) (Finset.mem_univ i))
          (Finset.mem_image_of_mem (u x) (Finset.mem_univ pin))
        rw [hpin x, dist_zero_right] at hi
        exact (Real.sq_sqrt (norm_nonneg _)).symm.le.trans
          (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hi.trans (hℓ x).le) 2)
      have hp : N^2 ≤ (2/(2*κ)^2) * Real.exp (2*κ*N) := by
        have h := Real.pow_div_factorial_le_exp (x := 2*κ*N) (by positivity) 2
        norm_num [mul_pow] at h
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ (show 0 < (2*κ)^2 by positivity)).mpr
        nlinarith only [h]
      rw [← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _),
        ← referenceUV_torusSteinerWeight_wrap T κ pin x]
      have he : referenceUV_torusSteinerWeight T κ (referenceUV_wrapReanchor T pin x) =
          ENNReal.ofReal (referenceUV_steinerWeight κ A) := by
        unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
        simp only [A, referenceUV_wrapReanchor, Function.comp_apply, referenceUV_squareCellLift_quotient]
      rw [he, ← ENNReal.ofReal_mul (by dsimp [C]; positivity)]
      apply ENNReal.ofReal_le_ofReal
      refine huN.trans ?_
      unfold referenceUV_steinerWeight
      have hd : 1 ≤ (1 + Metric.diam (A : Set (ReferenceUVSquareTorus T)))^2 :=
        one_le_pow₀ (by linarith [Metric.diam_nonneg (s := (A : Set (ReferenceUVSquareTorus T)))])
      have hex := Real.one_le_exp (by positivity : 0 ≤ 2*κ*N)
      calc
        _ ≤ 2*N^2 + 2 := by nlinarith [sq_nonneg (N-1)]
        _ ≤ C * Real.exp (2*κ*N) := by
          have htwo := mul_le_mul_of_nonneg_left hex (by norm_num : (0 : ℝ) ≤ 2)
          calc
            _ ≤ 2 * ((2/(2*κ)^2) * Real.exp (2*κ*N)) + 2 * Real.exp (2*κ*N) :=
              add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num))
                (by simpa only [mul_one] using htwo)
            _ = _ := by dsimp only [C]; ring
        _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
          exact le_mul_of_one_le_right (by dsimp [C]; positivity) hd
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal C * referenceUV_torusSteinerWeight T κ x ∂η.variation :=
        lintegral_mono hpt
      _ ≤ ∫⁻ x, ENNReal.ofReal C * referenceUV_torusSteinerWeight T κ x ∂μ.variation :=
        lintegral_mono' hη le_rfl
      _ < ⊤ := by
        rw [lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable T κ)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ
  let C : ℝ := 8 * 720 / (κ/2)^6 * Real.exp (2*κ)
  let M := ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation
  have hj (i : (Fin f ⊕ Fin q) × Fin 2) :
      (∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂(J i).variation) ≤
        ENNReal.ofReal C * M := by
    refine (selectedOrdinaryQuarticJet_coherent_halfRadius_mass_le T κ hκ pin i.1 η u hu
      hpin (fun x => (hℓ x).le) (m i) (hm i) (hmnorm i)).trans ?_
    exact mul_le_mul' le_rfl (lintegral_mono' hη le_rfl)
  have hJpin (j : Fin 2) : J (pin,j) = 0 := by
    have hz : m (pin,j) = 0 := by
      funext x
      fin_cases j <;> simp [m, hpin x]
    simp [J, hz, referencePlanar_p115_taylorJetMeasure]
  have hContact : ‖η univ‖ₑ ≤ M := by
    calc
      _ ≤ η.variation univ := VectorMeasure.enorm_measure_le_variation η univ
      _ ≤ μ.variation univ := Measure.le_iff.mp hη _ MeasurableSet.univ
      _ = ∫⁻ _ : X, 1 ∂μ.variation := lintegral_one.symm
      _ ≤ M := lintegral_mono fun x => referenceUV_torusSteinerWeight_one_le T κ hκ.le x
  refine ⟨η univ, hContact, fun i => J (.inl i.1,i.2), fun i => hj (.inl i.1,i.2), ?_, ?_⟩
  · intro i hi
    change J (.inl i.1,i.2) = 0
    rw [hi]
    exact hJpin i.2
  · intro read F
    have hsmooth := nativeJetRead_contDiff_derivBound (m := q) c L T a read β (fun _ => [])
    rw [show (fun y : X => read (ExteriorAlgebra.ιMulti ℂ f (fun i =>
      nativeOrdinaryOccurrenceJet c L T a (β i) [] (y (.inl i))))) = F by
      simp [F, nativeCenteredRetainedRead, nativeOrdinaryOccurrenceJet_nil]] at hsmooth
    obtain ⟨hF, K, hK⟩ := hsmooth
    have hp := nativeRetainedRead_coherent_pair_atPin c L T a read β
      pin μ u hu hq
    have hp' : (∫ᵛ x, F (fun i => x i - x pin) ∂[B; μ]) = ∫ᵛ x, F (u x) ∂[B; η] := hp.2
    have ht := (nativeRetainedRead_coherent_taylor_of_contDiff
      c L T a read β η pin u hu hpin hmom hF K hK).1
    obtain ⟨_,C₀,hC₀⟩ := nativeCenteredRetainedRead_measurable_bounded c L T a read f β
    have hFi : η.Integrable (fun x => F (u x)) :=
      Integrable.of_bound (hF.continuous.measurable.comp hu).aestronglyMeasurable C₀
        (Filter.Eventually.of_forall fun x => hC₀ _)
    rw [VectorMeasure.integral_fun_sub hFi (integrable_const (F 0)),
      VectorMeasure.integral_const, ContinuousLinearMap.mul_apply'] at ht
    exact (congrArg (· - F 0 * η univ) hp').trans ht

/-- Finite first-order subtraction at a chosen pin. For a quadratic
with one source, the pin can be the source occurrence. Each output
coefficient retains the source coordinate and has one field derivative. -/
theorem nativeRetainedRead_finiteTrim_atPin
    {f q : ℕ} (c L T κ : ℝ) [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (a : ℂ) (β : Fin f → Bool × Bool) (pin : Fin f ⊕ Fin q)
    (μ : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) < ⊤) :
    let X := (Fin f ⊕ Fin q) → ℝ × ℝ
    let B := ContinuousLinearMap.mul ℝ ℂ
    ∃ h : ℂ, ∃ J : Fin f × Fin 2 → VectorMeasure X ℂ,
      (∀ i, (∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂(J i).variation) ≤
        ENNReal.ofReal (8 * 720 / (κ/2)^6 * Real.exp (2*κ)) *
          ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) ∧
      (∀ i, Sum.inl i.1 = pin → J i = 0) ∧
      ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        let F (y : X) := nativeCenteredRetainedRead c L T a read f β (y ∘ Sum.inl)
        (∫ᵛ x, F (fun i => x i - x pin) ∂[B; μ]) - F 0 * h =
          ∑ i : Fin f × Fin 2, ∫ᵛ y, read (ExteriorAlgebra.ιMulti ℂ f (fun l =>
            nativeOrdinaryOccurrenceJet c L T a (β l)
              (if l = i.1 then [(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i.2] else [])
              (y (.inl l)))) ∂[B; J i] := by
  dsimp only
  obtain ⟨h, _, J, hJ, hPin, hRead⟩ :=
    nativeRetainedRead_finiteTrim_atPin_withContactBound c L T κ hκ a β pin μ hμ
  exact ⟨h, J, hJ, hPin, hRead⟩

/-- The signed finite quartic Taylor subtraction produces six
nonzero-candidate derivative coefficients, with the same incoming
spatial reserve for the whole family. The contact amplitude is the
signed mass after passing to the coherent chart. -/
theorem nativeOrdinaryQuarticRead_finiteTrim
    (c L T κ : ℝ) [Fact (0 < T)] [Fact (0 < T/2)] (hκ : 0 < κ)
    (a : ℂ) (β : Fin 4 → Bool × Bool)
    (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hμ : (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) < ⊤) :
    let X := (Fin 4 ⊕ Fin 0) → ℝ × ℝ
    let B := ContinuousLinearMap.mul ℝ ℂ
    ∃ h : ℂ, ∃ J : Fin 4 × Fin 2 → VectorMeasure X ℂ,
      (∑ i, ∫⁻ y, referenceUV_torusSteinerWeight (T/2) κ ((1/2 : ℝ) • y) ∂(J i).variation) ≤
        ENNReal.ofReal (6 * (8 * 720 / (κ/2)^6 * Real.exp (2*κ))) *
          ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation ∧
      ∀ (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
        (∀ (y : Fin 4 → ℝ × ℝ) (z : ℝ × ℝ),
          nativeCenteredRetainedRead c L T a read 4 β (fun i => y i+z) =
            nativeCenteredRetainedRead c L T a read 4 β y) →
        let F (y : X) := nativeCenteredRetainedRead c L T a read 4 β (y ∘ Sum.inl)
        (∫ᵛ x, F x ∂[B; μ]) - F 0 * h =
          ∑ i : Fin 4 × Fin 2, ∫ᵛ y, read (ExteriorAlgebra.ιMulti ℂ 4 (fun l =>
            nativeOrdinaryOccurrenceJet c L T a (β l)
              (if l = i.1 then [(![(1,0),(0,1)] : Fin 2 → ℝ × ℝ) i.2] else [])
              (y (.inl l)))) ∂[B; J i] := by
  classical
  intro X B
  obtain ⟨h,J,hJ,hzero,hread⟩ := nativeRetainedRead_finiteTrim_atPin c L T κ hκ a β (.inl 0) μ hμ
  let C := 8 * 720 / (κ/2)^6 * Real.exp (2*κ)
  let M := ∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation
  refine ⟨h,J,?_,?_⟩
  · calc
      _ ≤ ∑ i : Fin 4 × Fin 2, if i.1 = 0 then 0 else ENNReal.ofReal C * M := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i.1 = 0
        · simp [hi, hzero i (congrArg Sum.inl hi)]
        · simpa only [ite_eq_right hi] using hJ i
      _ = _ := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_four]
        simp only [Fin.sum_univ_two, Fin.isValue, ite_true, ite_false,
          Fin.reduceEq, add_zero, zero_add]
        change _ = ENNReal.ofReal (6*C) * M
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), mul_assoc,
          ENNReal.ofReal_ofNat]
        ring
  · intro read hshift F
    have hrel (x : X) : F (fun i => x i - x (.inl 0)) = F x := by
      change nativeCenteredRetainedRead c L T a read 4 β
        (fun i => x (.inl i) - x (.inl 0)) = _
      exact hshift (x ∘ Sum.inl) (-x (.inl 0))
    have hr := hread read
    dsimp only at hr
    change (∫ᵛ x, F (fun i => x i - x (.inl 0)) ∂[B; μ]) - F 0 * h = _ at hr
    simp only [hrel] at hr
    exact hr

end TiltedIsing.Impl.Reference.Packet7R1
