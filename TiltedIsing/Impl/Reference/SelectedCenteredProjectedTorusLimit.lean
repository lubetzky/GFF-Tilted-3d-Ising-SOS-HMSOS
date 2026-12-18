-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPinnedMass
import TiltedIsing.Impl.Reference.ContinuumTorusPlacementLimit
import TiltedIsing.Impl.RG.ReferencePlanarHistoryTestConvergence
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedPin
import Mathlib.Tactic

/-! # Signed limit of one tested restored history -/

public section

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem squareCellLift_eq_of_norm_lt (L : ℝ) [Fact (0 < L)]
    (x : ℝ × ℝ) (hx : ‖x‖ < L/2) :
    referenceUV_squareCellLift L (referenceUV_toSquareTorus L x) = x := by
  have h (v : ℝ) (hv : ‖v‖ < L/2) :
      referenceUV_circleCellLift L (v : AddCircle L) = v := by
    have hm : v ∈ Ioc (-L/2) (-L/2+L) := by
      rw [Real.norm_eq_abs, abs_lt] at hv
      exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq (p := L) hm)
  exact Prod.ext (h x.1 ((norm_fst_le x).trans_lt hx))
    (h x.2 ((norm_snd_le x).trans_lt hx))

private theorem wrappedRelativeTest_eventually_eq {n : ℕ}
    (s : ℝ) (hs : 0 < s) (a : Fin n ⊕ Fin 0) (y : (Fin n ⊕ Fin 0) → ℝ × ℝ)
    (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ) :
    ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < s*L,
      letI : Fact (0 < s*L) := ⟨hL⟩
      referenceUV_liftSign (referenceUV_wrapImages (s*L) a y) *
        F (referenceUV_wrapReanchor (s*L) a y) = F (fun l => y l - y a) := by
  have hlim : Tendsto (fun L : ℝ => s*L/2) atTop atTop :=
    (Tendsto.const_mul_atTop hs tendsto_id).atTop_div_const (by norm_num)
  have hcoords : ∀ᶠ L : ℝ in atTop, ∀ l, ‖y l - y a‖ < s*L/2 := by
    rw [Filter.eventually_all]
    exact fun l => hlim.eventually (eventually_gt_atTop _)
  filter_upwards [hcoords] with L hL hpos
  letI : Fact (0 < s*L) := ⟨hpos⟩
  have hw : referenceUV_wrapReanchor (s*L) a y = fun l => y l - y a := by
    funext l
    exact squareCellLift_eq_of_norm_lt _ _ (hL l)
  have hi : referenceUV_wrapImages (s*L) a y = 0 := by
    funext l
    change referenceUV_liftImageIndex (s*L) (y l-y a)
      (referenceUV_wrapReanchor (s*L) a y l) = 0
    rw [hw]
    simp [referenceUV_liftImageIndex]
  rw [hw, hi]
  simp [referenceUV_liftSign, referenceDensityTorusImageSign]

/-- The signed limit statement for a normalized restored history, expressed on the oriented plane chart. -/
@[expose] noncomputable def nativeCenteredProjectedRestoredPairLimit
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀)
    (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ)
    {r q n d : ℕ} {f : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → ℤˣ)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (anchor : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    :
    Prop :=
    let D := packet7C3SelectedChart P i
    let Q := packet7C3Parameters D
    let t := packet7InitialRadius D/2
    ‖nativeStepRatio D g j‖ ≤ 1/2 →
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hJ := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J hJ root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let X := Fin S.toList.length → ℝ × ℝ
    let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (y : Y) (z : X) := continuumTreeTranslation root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0 (fun i => t • z (k i)) (off y)
    let pos (y : Y) (z : X) (l : Fin q ⊕ (Fin q ⊕ Fin n)) :=
      y (pick l).1 (.inl (pick l).2) + Z y z (pick l).1
    let out (y : Y) (z : X) : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
      Sum.elim (fun l => pos y z (.inr (.inr l))) Fin.elim0
    let C (y : Y) (z : X) := absorbedPlanarShellCovariance Q (packet7InitialRadius D) j
      (nativeStepRatio D g j) (fun i => (χ i,t⁻¹ • pos y z (.inl i)))
      (fun i => (ψ i,t⁻¹ • pos y z (.inr (.inl i))))
    let c : ℂ := (t : ℂ)^(2*S.toList.length) * (-(Q.sqrtDisc : ℂ)/(t : ℂ))^q
    let G (y : Y) := c * ∫ z : X, F (fun l => out y z l-out y z anchor) *
      referenceUV_markedDensity A id id e (C y z) u S H.2.val ∂Measure.pi (fun _ => volume)
    Tendsto (fun L : ℝ =>
      let T := t*L
      if hT : 0 < T then
        letI : Fact (0 < T) := ⟨hT⟩
        ((T : ℂ)^2)⁻¹ * ∫ᵛ y, nativeCenteredProjectedRestoredWordTest D g j L A e u
          S H.2.val pick χ ψ anchor F y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U L i))]
      else 0) atTop
      (𝓝 (∫ᵛ y, G y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V]))

/-- The normalized restored test equals the integral over oriented
central displacements at each finite period. The retained image character
and the Wick density are multiplied before integration. The single
Haar-root area has been divided out and the displacement dilation
contributes one area factor per selected line. -/
theorem nativeCenteredProjectedRestoredWordTest_pair_eq_oriented
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    {r q n d : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hn : Even n)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → ℤˣ)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (anchor : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (M : ℝ) (hM : ∀ y, ‖F y‖ ≤ M)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D/2*L)] :
    let Q := packet7C3Parameters D
    let t := packet7InitialRadius D/2
    let T := t*L
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hJ := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J hJ root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
    let X := Fin S.toList.length → ℝ × ℝ
    let off (y : Y) (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (y : Y) (z : X) := continuumTreeTranslation root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0 (fun i => t • z (k i)) (off y)
    let pos (y : Y) (z : X) (l : Fin q ⊕ (Fin q ⊕ Fin n)) :=
      y (pick l).1 (.inl (pick l).2) + Z y z (pick l).1
    let out (y : Y) (z : X) : (Fin n ⊕ Fin 0) → ℝ × ℝ :=
      Sum.elim (fun l => pos y z (.inr (.inr l))) Fin.elim0
    let weight (y : Y) (z : X) :=
      referenceUV_liftSign (referenceUV_wrapImages T anchor (out y z)) *
        F (referenceUV_wrapReanchor T anchor (out y z))
    let density (y : Y) (z : X) := referenceUV_markedDensity A id id e
      (nativeReceivingPlacementCovariance D g j L
        (fun i => (χ i,t⁻¹ • pos y z (.inl i)))
        (fun i => (ψ i,t⁻¹ • pos y z (.inr (.inl i))))) u S H.2.val
    let c : ℂ := (t : ℂ)^(2*S.toList.length) * (-(Q.sqrtDisc : ℂ)/(t : ℂ))^q
    let m := Measure.pi (fun _ : Fin S.toList.length => (volume : Measure (ℝ × ℝ)))
    let J₀ (y : Y) := c * ∫ z in {z : X | ‖z‖ ≤ L/2}, weight y z * density y z ∂m
    (∫ᵛ y, J₀ y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct U]) =
      ((T : ℂ)^2)⁻¹ * ∫ᵛ y, nativeCenteredProjectedRestoredWordTest D g j L A e u
        S H.2.val pick χ ψ anchor F y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_coefficientProduct (fun i => referenceUV_restoreCoefficient T (U i))] := by
  classical
  intro Q t T S J hJ I p k b w Y X off fwd Z pos out weight Density c m J₀
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  have hT : 0 < T := mul_pos ht hL
  letI : Fact (0 < L) := ⟨hL⟩
  let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H.2.val pick χ ψ anchor F
  let ZH (z : I → ReferenceUVSquareTorus (T)) (i : Fin (r+1)) :=
    referenceUV_squareCellLift (T) (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
  let mH := Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus (T))))
  let F₀ (v : Y × (I → ReferenceUVSquareTorus (T))) :=
    (T : ℂ)^2 * word (fun i l => v.1 i l + ZH v.2 i)
  let G₀ (y : Y) := ∫ z, F₀ (y,z) ∂mH
  have hpair := nativeCenteredProjectedRestoredWordTest_pair_eq_pinned hf hn D g j L hL hz A e u
    S H.1.property H.2.val pick χ ψ anchor F hF M hM root U
  change (∫ᵛ y, word y ∂[ContinuousLinearMap.mul ℝ ℂ; _]) =
    ∫ᵛ y, G₀ y ∂[ContinuousLinearMap.mul ℝ ℂ; _] at hpair
  rw [hpair]
  obtain ⟨hword,K,hK⟩ := projectedRestoredWordTest_measurable_bounded
    D g j L hL hz A e u S H.1.property H.2.val pick χ ψ anchor F hF M hM
  have hF₀ : Measurable F₀ := by
    refine Measurable.const_mul ?_ ((T : ℂ)^2)
    apply hword.comp
    refine Measurable.of_eval fun j => Measurable.of_eval fun l => ?_
    have hleft : Measurable (fun y : Y => y j l) :=
      (measurable_pi_apply l).comp (measurable_pi_apply j)
    refine (hleft.comp measurable_fst).add ?_
    by_cases hj : j ≠ root
    · simp only [ZH, dite_eq_left hj]
      have hp : Measurable (fun v : Y × (I → ReferenceUVSquareTorus (T)) => v.2 ⟨j,hj⟩) :=
        (measurable_pi_apply (⟨j,hj⟩ : I)).comp measurable_snd
      exact (referenceUV_squareCellLift_measurable (T)).comp hp
    · simp only [ZH, dite_eq_right hj, referenceUV_squareCellLift_zero]
      exact measurable_const
  have hG₀ : (referenceUV_coefficientProduct U).Integrable G₀ := by
    letI : IsFiniteMeasure (referenceUV_coefficientProduct U).variation :=
      isFiniteMeasure_of_le _ (referenceUV_coefficientProduct_variation_le U)
    apply Integrable.of_bound hF₀.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (∫ _ : I → ReferenceUVSquareTorus (T), ‖(T : ℂ)^2‖*K ∂mH)
    refine ae_of_all _ fun y => norm_integral_le_of_norm_le (integrable_const _) ?_
    refine ae_of_all _ fun z => ?_
    change ‖(T : ℂ)^2 * word (fun i l => y i l + ZH z i)‖ ≤ ‖(T : ℂ)^2‖ * K
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK _) (norm_nonneg _)
  rw [← referenceUV_pair_const_mul _ G₀ hG₀]
  congr 1
  funext y
  have hTne : (T : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hT.ne')
  unfold G₀ F₀
  rw [integral_const_mul, ← mul_assoc, inv_mul_cancel₀ hTne, one_mul]
  rw [nativeCenteredProjectedRestoredWordTest_pinned_eq_central hf hn D g j L hL hz
    A e u pick χ ψ anchor H F hF M hM root y]
  let localPos (z : I → ℝ × ℝ) (i : Fin (r+1)) :=
    continuumTreeTranslation root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0 z (off y) i
  let Ψ (z : I → ℝ × ℝ) := word (fun i l => y i l + localPos z i)
  have hCellEq : (Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))) =
      {v : I → ℝ × ℝ | ‖v‖ ≤ T/2} := by
    ext z
    exact ⟨fun hz => (pi_norm_le_iff_of_nonneg (by positivity)).mpr
      (fun l => mem_closedBall_zero_iff.mp (hz l (mem_univ _))),
      fun hz l _ => mem_closedBall_zero_iff.mpr ((norm_le_pi_norm _ _).trans hz)⟩
  rw [hCellEq]
  change J₀ y = ∫ z : I → ℝ × ℝ in {z | ‖z‖ ≤ T/2}, Ψ z ∂Measure.pi (fun _ => volume)
  let iso := MeasurableEquiv.piCongrLeft (fun _ : I => ℝ × ℝ) k.symm
  have hIso := measurePreserving_piCongrLeft (fun _ : I => (volume : Measure (ℝ × ℝ))) k.symm
  have he (z : X) : iso z = z ∘ k := by
    funext l
    obtain ⟨i,rfl⟩ := k.symm.surjective l
    change (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ × ℝ) k.symm) z (k.symm i) =
      z (k (k.symm i))
    rw [MeasurableEquiv.piCongrLeft_apply_apply, k.apply_symm_apply]
  have hcell (x : X) (R : ℝ) (hR : 0 ≤ R) : ‖iso x‖ ≤ R ↔ ‖x‖ ≤ R := by
    rw [he, pi_norm_le_iff_of_nonneg hR, pi_norm_le_iff_of_nonneg hR]
    exact (k.surjective.forall (p := fun y => ‖x y‖ ≤ R)).symm
  have hreindex : (∫ z : I → ℝ × ℝ in {z | ‖z‖ ≤ T/2}, Ψ z ∂Measure.pi (fun _ => volume)) =
      ∫ z : X in {z | ‖z‖ ≤ T/2}, Ψ (iso z) ∂m := by
    rw [← integral_indicator (measurableSet_le continuous_norm.measurable measurable_const),
      ← hIso.integral_comp', ← integral_indicator (measurableSet_le continuous_norm.measurable measurable_const)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    let C₁ : Set (I → ℝ × ℝ) := {a | ‖a‖ ≤ T/2}
    let C₂ : Set X := {a | ‖a‖ ≤ T/2}
    change C₁.indicator Ψ (iso z) = C₂.indicator (fun z => Ψ (iso z)) z
    have hh : iso z ∈ C₁ ↔ z ∈ C₂ := hcell z (T/2) (by positivity)
    by_cases hz : z ∈ C₂
    · rw [indicator_of_mem (hh.mpr hz), indicator_of_mem hz]
    · rw [indicator_of_notMem (mt hh.mp hz), indicator_of_notMem hz]
  rw [hreindex]
  let Φ (z : X) := Ψ (iso (t • z))
  have hDil := centralIntegral_dilate t L ht Φ
  have htinv (z : X) : Φ (t⁻¹ • z) = Ψ (iso z) := by
    dsimp only [Φ]
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  simp only [htinv, volume_pi] at hDil
  change J₀ y = ∫ z : X in {z | ‖z‖ ≤ t*L/2}, Ψ (iso z) ∂m
  rw [hDil]
  have htest (z : X) :
      Φ z = (-(Q.sqrtDisc : ℂ)/(t : ℂ))^q * (weight y z * Density y z) := by
    unfold Φ Ψ
    rw [he]
    have h := projectedRestoredWordTest_congr_covariance D g j L hL A e u S H.2.val
      pick χ ψ anchor F (fun i l => y i l + localPos ((t • z) ∘ k) i)
    have hcase :
        word (fun i l => y i l + localPos ((t • z) ∘ k) i) =
          weight y z * ((-(Q.sqrtDisc : ℂ)/(t : ℂ))^q * Density y z) := by
      exact h
    rw [hcase]
    ring
  simp_rw [htest, integral_const_mul]
  unfold J₀ c
  rw [mul_assoc]

/-- A fixed signed restored history can be summed against incoming
coefficients converging in variation. The limit uses the plane
covariance on the same oriented tree displacements and tests the
unwrapped retained positions relative to the same retained anchor. -/
theorem tendsto_nativeCenteredProjectedRestoredWordTest_pair
    {W : CoefficientRgCompactLiquidWeightSet} {support b₀ : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b₀)
    (i : W.weights × DressedSourceParameter s.val b₀) (g : ℂ) (j : ℕ)
    {r q n d : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i)) (hn : Even n)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
    (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin n) ≃ Σ i, Fin (f i)) (χ ψ : Fin q → ℤˣ)
    (hb : A.blackVertex = fun i => (pick (.inl i)).1)
    (hw : A.whiteVertex = fun i => (pick (.inr (.inl i))).1)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex) (root : Fin (r+1))
    (anchor : Fin n ⊕ Fin 0) (F : ((Fin n ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (hF : Measurable F) (M : ℝ) (hM₀ : 0 ≤ M) (hM : ∀ y, ‖F y‖ ≤ M)
    (U : ℝ → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ L i, IsFiniteMeasure (U L i).variation] [∀ i, IsFiniteMeasure (V i).variation]
    (hU : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0)) :
    nativeCenteredProjectedRestoredPairLimit P i g j A e u pick χ ψ H root anchor F U V := by
  classical
  unfold nativeCenteredProjectedRestoredPairLimit
  intro D Q t hz S J hJ I p k b w Y X off fwd Z pos out C c G
  have ht : 0 < t := half_pos (packet7Radius_pos D)
  let T (L : ℝ) := t*L
  let central (L : ℝ) := {z : X | ‖z‖ ≤ L/2}
  let weight (L : ℝ) (y : Y) (z : X) :=
    if hT : 0 < T L then
      letI : Fact (0 < T L) := ⟨hT⟩
      referenceUV_liftSign (referenceUV_wrapImages (T L) anchor (out y z)) *
        F (referenceUV_wrapReanchor (T L) anchor (out y z))
    else 0
  let B (y : Y) (z : X) (a : Fin q) := t⁻¹ • pos y z (.inl a)
  let E (y : Y) (z : X) (a : Fin q) := t⁻¹ • pos y z (.inr (.inl a))
  let Density (L : ℝ) (y : Y) (z : X) := referenceUV_markedDensity A id id e
    (nativeReceivingPlacementCovariance D g j L (fun i => (χ i,B y z i)) (fun i => (ψ i,E y z i)))
      u S H.2.val
  let m := Measure.pi (fun _ : Fin S.toList.length => (volume : Measure (ℝ × ℝ)))
  let J₀ (L : ℝ) (y : Y) := c * ∫ z in central L, weight L y z * Density L y z ∂m
  have hpos (a : Fin q ⊕ (Fin q ⊕ Fin n)) :
      Measurable (fun v : Y × X => pos v.1 v.2 a) := by
    have hslot (k' : Σ l, Fin (f l)) : Measurable (fun y : Y => y k'.1 (.inl k'.2)) :=
      (measurable_pi_apply (Sum.inl k'.2 : Fin (f k'.1) ⊕ Fin 0)).comp (measurable_pi_apply k'.1)
    have ho (i : I) : Measurable (fun y : Y => off y i) := (hslot (b i)).sub (hslot (w i))
    have hZ : Measurable fun v : Y × X => Z v.1 v.2 := by
      exact Measurable.of_eval fun l => continuumTreeTranslation_measurable root
        (fun i => J.dist i root) p (renormalizedAnchorParent_decreases J hJ root) fwd
        (fun _ => 0) measurable_const _ _
        (fun i => ((measurable_pi_apply (k i)).comp measurable_snd).const_smul t)
        (fun i => (ho i).comp measurable_fst) l
    exact ((hslot (pick a)).comp measurable_fst).add ((measurable_pi_apply (pick a).1).comp hZ)
  have hOut : Measurable (fun v : Y × X => out v.1 v.2) := by
    apply Measurable.of_eval
    rintro (l|l)
    · exact hpos (.inr (.inr l))
    · exact Fin.elim0 l
  have hweight (L : ℝ) : Measurable (fun v : Y × X => weight L v.1 v.2) := by
    unfold weight
    split_ifs with hT
    · letI : Fact (0 < T L) := ⟨hT⟩
      exact ((measurable_of_countable referenceUV_liftSign).comp
        ((referenceUV_wrapImages_measurable (T L) anchor).comp hOut)).mul
        (hF.comp ((referenceUV_wrapReanchor_measurable (T L) anchor).comp hOut))
    · exact measurable_const
  have hbound (L : ℝ) (v : Y × X) : ‖weight L v.1 v.2‖ ≤ M := by
    unfold weight
    split_ifs
    · rw [norm_mul, ← toReal_enorm, referenceUV_liftSign_enorm, ENNReal.toReal_one, one_mul]
      exact hM _
    · simpa using hM₀
  have hδ (v : Y × X) (e₀ : Fin S.toList.length) :
      B v.1 v.2 (jetKernelOneStepHistoryBlackEmbedding H.2.val e₀) -
      E v.1 v.2 (jetKernelOneStepHistoryWhiteEmbedding H.2.val e₀) = v.2 e₀ := by
    obtain ⟨l,rfl⟩ := k.surjective e₀
    have hEnds : ((b l).1 = l.val ∧ (w l).1 = p l) ∨
        ((b l).1 = p l ∧ (w l).1 = l.val) := by
      have h := Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints S H.1.property root
        A.blackVertex A.whiteVertex H.2 l)
      simpa only [hb, hw, b, w] using h
    have he := continuumTreeTranslation_difference root (fun i => J.dist i root) p
      (renormalizedAnchorParent_decreases J hJ root) fwd 0
      (fun i => t • v.2 (k i)) (off v.1) l
    change (if fwd l then Z v.1 v.2 l.val + (off v.1 l - Z v.1 v.2 (p l))
      else Z v.1 v.2 (p l) + (off v.1 l - Z v.1 v.2 l.val)) = _ at he
    have hpos' : pos v.1 v.2 (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k l))) -
        pos v.1 v.2 (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k l)))) =
          t • v.2 (k l) := by
      rcases hEnds with ⟨hb',hw'⟩ | ⟨hb',hw'⟩
      · have hs : fwd l = true := by simp [fwd, hb']
        simp only [hs, ite_true] at he
        rw [← he]
        change (v.1 (b l).1 (.inl (b l).2) + Z v.1 v.2 (b l).1) -
          (v.1 (w l).1 (.inl (w l).2) + Z v.1 v.2 (w l).1) = _
        simp only [off]
        rw [show Z v.1 v.2 (b l).1 = Z v.1 v.2 l.val from congrArg (Z v.1 v.2) hb',
          show Z v.1 v.2 (w l).1 = Z v.1 v.2 (p l) from congrArg (Z v.1 v.2) hw']
        abel
      · have hne : (b l).1 ≠ l.val := hb'.trans_ne (renormalizedAnchorParent_adj J hJ root l).ne.symm
        have hs : fwd l = false := decide_eq_false_iff_not.mpr hne
        simp only [hs, Bool.false_eq_true, ite_false] at he
        rw [← he]
        change (v.1 (b l).1 (.inl (b l).2) + Z v.1 v.2 (b l).1) -
          (v.1 (w l).1 (.inl (w l).2) + Z v.1 v.2 (w l).1) = _
        simp only [off]
        rw [show Z v.1 v.2 (b l).1 = Z v.1 v.2 (p l) from congrArg (Z v.1 v.2) hb',
          show Z v.1 v.2 (w l).1 = Z v.1 v.2 l.val from congrArg (Z v.1 v.2) hw']
        abel
    dsimp only [B, E]
    rw [← smul_sub, hpos', smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
  have hweightLim (v : Y × X) : Tendsto (fun L => weight L v.1 v.2) atTop
      (𝓝 (F (fun l => out v.1 v.2 l - out v.1 v.2 anchor))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [wrappedRelativeTest_eventually_eq t ht anchor (out v.1 v.2) F,
      eventually_gt_atTop (0 : ℝ)] with L ha hL
    have hT : 0 < T L := mul_pos ht hL
    rw [show weight L v.1 v.2 = _ from dite_eq_left hT]
    exact (ha hT).symm
  obtain ⟨κ, hκ, h⟩ := nativeReceiving_centralPlacement_dominated D
  obtain ⟨majorant,hInt,hMeas,hDom,hPoint⟩ := h g j hz 0 0 le_rfl hκ.le le_rfl (by positivity)
    A e u S H.1.property H.2.val χ ψ
    (fun v a => B v.1 v.2 a) (fun v a => E v.1 v.2 a)
    (fun a => (hpos (.inl a)).const_smul t⁻¹) (fun a => (hpos (.inr (.inl a))).const_smul t⁻¹)
    hδ (fun L v => weight L v.1 v.2)
    (fun v => F (fun l => out v.1 v.2 l-out v.1 v.2 anchor)) (fun _ => M)
    (fun _ => hM₀) hweight (fun L v => by simpa [referenceUV_steinerEdgeWeight] using hbound L v)
    hweightLim
  have hCentral (L : ℝ) : MeasurableSet (central L) :=
    measurableSet_le continuous_norm.measurable measurable_const
  have hEq (L : ℝ) (y : Y) :
      J₀ L y = c * ∫ z, (central L).indicator (fun a => weight L y a * Density L y a) z ∂m := by
    unfold J₀
    rw [integral_indicator (hCentral L)]
  have hJ₀ (L : ℝ) : Measurable (J₀ L) := by
    have hEq' : J₀ L =
        fun y => c * ∫ z, (central L).indicator (fun a => weight L y a * Density L y a) z ∂m :=
      funext (hEq L)
    rw [hEq']
    have hMeas' : Measurable (fun z : Y × X =>
        (central L).indicator (fun a => weight L z.1 a * Density L z.1 a) z.2) := hMeas L
    exact hMeas'.stronglyMeasurable.integral_prod_right'.measurable.const_mul c
  have hJBound : ∀ᶠ L in atTop, ∀ y, ‖J₀ L y‖ ≤ ‖c‖ * ∫ z, M*majorant z ∂m := by
    filter_upwards [hDom] with L hL y
    rw [hEq L y, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_le_of_norm_le (hInt.const_mul M) (ae_of_all _ fun z => hL (y,z))) (norm_nonneg _)
  have hJLim (y : Y) : Tendsto (fun L => J₀ L y) atTop (𝓝 (G y)) := by
    unfold G
    simp_rw [hEq]
    apply Tendsto.const_mul
    exact tendsto_integral_filter_of_dominated_convergence (fun z => M*majorant z)
      (Eventually.of_forall fun L => ((hMeas L).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (hDom.mono fun L hL => ae_of_all _ fun z => hL (y,z)) (hInt.const_mul M)
      (ae_of_all _ fun z => hPoint (y,z))
  have hp : Tendsto (fun L => ∫ᵛ y, J₀ L y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_coefficientProduct (U L)]) atTop
      (𝓝 (∫ᵛ y, G y ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_coefficientProduct V])) := by
    apply Filter.tendsto_iff_seq_tendsto.mpr
    intro seq hseq
    exact referencePlanar_historyProduct_pair_tendsto_of_variation (fun k => U (seq k)) V
      (fun i => (hU i).comp hseq) (J₀ ∘ seq) G
      (Eventually.of_forall fun k => hJ₀ (seq k)) _ (hseq.eventually hJBound)
      (fun y => (hJLim y).comp hseq)
  apply hp.congr'
  as_aux_lemma =>
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    have hT : 0 < T L := mul_pos ht hL
    letI : Fact (0 < L) := ⟨hL⟩
    letI : Fact (0 < T L) := ⟨hT⟩
    rw [dite_eq_left hT]
    simp only [J₀, weight, dite_eq_left hT]
    exact nativeCenteredProjectedRestoredWordTest_pair_eq_oriented D g j hz hf hn A e u
      pick χ ψ H root anchor F hF M hM (U L) L hL

end TiltedIsing.Impl.Reference.Packet7R1
