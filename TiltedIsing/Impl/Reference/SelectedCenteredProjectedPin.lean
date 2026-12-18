-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedPairing
import all TiltedIsing.Impl.Reference.SelectedCenteredPinnedPair
import all TiltedIsing.Impl.Reference.SelectedCenteredRestorationSign
import all TiltedIsing.Impl.Reference.ContinuumFixedPlacementLimit
public import TiltedIsing.Impl.Reference.ContinuumOrientedPlacement
public import TiltedIsing.Impl.RG.RenormalizedTreeWickAnchors
public import TiltedIsing.Impl.RG.JetKernelOneStepParentLines
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionSigns
import TiltedIsing.Impl.RG.ReferenceUVTorusWrapCocycle
import Mathlib.Tactic

/-! # Pinning the signed finite projected history -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The test of an occupied history on the restored C.3 carrier.
The retained coordinates carry the wrap character in Wick order.
The test is relative to the specified retained occurrence. -/
@[expose] noncomputable def nativeCenteredProjectedRestoredWordTest
    {r q t d : ℕ} {f : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  let P := packet7C3Parameters D
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
  let pos k := y (pick k).1 (.inl (pick k).2)
  let out := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr) Fin.elim0
  let K : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i k => ∑ l,
    packet7C3RetainedPositionProbe c L T a (decide (χ i = 1),true) (pos (.inl i)) (phiIdx l false) *
    nativeReceivingCovariance D g L j l *
    packet7C3RetainedPositionProbe c L T a (decide (ψ k = 1),false) (pos (.inr (.inl k))) (phiIdx l true)
  (referenceUV_liftSign (referenceUV_wrapImages T anchor out) *
    F (referenceUV_wrapReanchor T anchor out)) * referenceUV_markedDensity A id id e K u S H

private theorem projectedMarkedDensity_mul_endpointFactors
    {V : Type*} [Fintype V] [LinearOrder V] {q n d : ℕ}
    (A : GaussianOccurrenceFamily V (q+q+n)) (e : Fin n → GeneratorSpace d)
    (u : Finset (Fin (2*d))) (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length)
    (C C' : Matrix (Fin q) (Fin q) ℂ) (a b : Fin q → ℂ)
    (h : ∀ i k, C' i k = a i * C i k * b k) :
    referenceUV_markedDensity A id id e C' u S H =
      ((∏ i, a i) * ∏ i, b i) * referenceUV_markedDensity A id id e C u S H := by
  let E := Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1)
  let σ := (∏ i, a i) * ∏ i, b i
  have hcontract :
      contractionCovarianceProduct C' H *
        (∫ s in E, (wickResidualMatrix S A.blackVertex A.whiteVertex C' s H).det) =
      σ * (contractionCovarianceProduct C H *
        ∫ s in E, (wickResidualMatrix S A.blackVertex A.whiteVertex C s H).det) := by
    simp only [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro s _
    exact referenceUV_bbfContraction_mul_endpointFactors S H A.blackVertex A.whiteVertex C C' a b h s
  simp only [referenceUV_markedDensity, Matrix.submatrix_id_id, map_smul, smul_eq_mul]
  rw [mul_assoc (A.wickSign * (contractionHistorySign H : ℂ)), hcontract]
  ring

/-- Shifting an original slot by its period image contributes its
fermion sign, independently of whether it survives or is contracted. -/
theorem nativeCenteredProjectedRestoredWordTest_add_images
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (k : ∀ i, Fin (f i) → ℤ × ℤ) :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H pick χ ψ anchor F
    word (fun i l => match l with
      | .inl l => y i (.inl l) + referenceUV_imageDisplacement T (k i l)
      | .inr l => Fin.elim0 l) =
        (∏ i, ∏ l, referenceDensityTorusImageSign (k i l)) * word y := by
  intro T word
  let c := packet7InitialRadius D
  let s := c/2
  let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  let pos p := y (pick p).1 (.inl (pick p).2)
  let γ p := k (pick p).1 (pick p).2
  let pos' p := pos p + referenceUV_imageDisplacement T (γ p)
  let out (z : Fin q ⊕ (Fin q ⊕ Fin t) → ℝ × ℝ) :=
    Sum.elim (z ∘ Sum.inr ∘ Sum.inr) Fin.elim0
  let ε : Fin t ⊕ Fin 0 → ℤ × ℤ := Sum.elim (γ ∘ Sum.inr ∘ Sum.inr) Fin.elim0
  let test z := referenceUV_liftSign (referenceUV_wrapImages T anchor z) *
    F (referenceUV_wrapReanchor T anchor z)
  let K (z : Fin q ⊕ (Fin q ⊕ Fin t) → ℝ × ℝ) : Matrix (Fin q) (Fin q) ℂ := Matrix.of fun i l => ∑ p,
    packet7C3RetainedPositionProbe c L T a (decide (χ i = 1),true) (z (.inl i)) (phiIdx p false) *
    nativeReceivingCovariance D g L j p *
    packet7C3RetainedPositionProbe c L T a (decide (ψ l = 1),false) (z (.inr (.inl l))) (phiIdx p true)
  let B i := referenceDensityTorusImageSign (γ (.inl i))
  let W i := referenceDensityTorusImageSign (γ (.inr (.inl i)))
  have hK (i l : Fin q) : K pos' i l = B i * K pos i l * W l := by
    simp only [K, Matrix.of_apply, pos', nativeCenteredRetainedProbe_add_image c L T hT,
      Pi.smul_apply, smul_eq_mul, B, W, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hout : out pos' = fun i => out pos i + referenceUV_imageDisplacement T (ε i) := by
    funext i
    cases i with
    | inl i => rfl
    | inr i => exact Fin.elim0 i
  have htest : test (out pos') = referenceUV_liftSign ε * test (out pos) := by
    unfold test
    rw [hout]
    have hp := referenceUV_wrapReanchor_add_images T anchor (out pos) 0 ε
    have hs := referenceUV_wrapSign_add_images_of_even T ht anchor (out pos) 0 ε
    simp only [add_zero] at hp hs
    rw [hp, hs, mul_assoc]
  have hProd : ((∏ i, B i) * ∏ i, W i) * referenceUV_liftSign ε =
      ∏ i, ∏ l, referenceDensityTorusImageSign (k i l) := by
    let v (p : Σ i, Fin (f i)) := referenceDensityTorusImageSign (k p.1 p.2)
    change ((∏ i, v (pick (.inl i))) * ∏ i, v (pick (.inr (.inl i)))) *
        (∏ i, v (pick (.inr (.inr i)))) = _
    calc
      _ = ∏ i, v (pick i) := by simp only [Fintype.prod_sum_type, mul_assoc]
      _ = _ := (pick.prod_comp v).trans (Fintype.prod_sigma' (fun i l =>
        referenceDensityTorusImageSign (k i l)))
  change test (out pos') * referenceUV_markedDensity A id id e (K pos') u S H =
    _ * (test (out pos) * referenceUV_markedDensity A id id e (K pos) u S H)
  rw [htest, projectedMarkedDensity_mul_endpointFactors A e u S H _ _ B W hK, ← hProd]
  ring

private theorem projectedWrap_translate {t : ℕ} (T : ℝ) [Fact (0 < T)]
    (anchor : Fin t ⊕ Fin 0) (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : (Fin t ⊕ Fin 0) → ℝ × ℝ) (v : ℝ × ℝ) :
    referenceUV_liftSign (referenceUV_wrapImages T anchor (fun i => y i + v)) *
        F (referenceUV_wrapReanchor T anchor (fun i => y i + v)) =
      referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
        F (referenceUV_wrapReanchor T anchor y) := by
  have hwrap : referenceUV_wrapReanchor T anchor (fun i => y i + v) =
      referenceUV_wrapReanchor T anchor y := by
    unfold referenceUV_wrapReanchor referenceUV_relativeTorusPositions
    simp only [Function.comp_def, add_sub_add_right_eq_sub]
  have himage : referenceUV_wrapImages T anchor (fun i => y i + v) =
      referenceUV_wrapImages T anchor y := by
    funext i
    unfold referenceUV_wrapImages
    rw [hwrap, add_sub_add_right_eq_sub]
  rw [himage, hwrap]

private theorem projectedRestoredWordTest_congr_covariance
    {r q t d : ℕ} {f : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let s := packet7InitialRadius D/2
    let T := s*L
    let pos k := y (pick k).1 (.inl (pick k).2)
    let out := Sum.elim (pos ∘ Sum.inr ∘ Sum.inr) Fin.elim0
    let b (i : Fin q) := (χ i, s⁻¹ • pos (.inl i))
    let w (i : Fin q) := (ψ i, s⁻¹ • pos (.inr (.inl i)))
    let k : ℂ := -((packet7C3Parameters D).sqrtDisc : ℂ) / (s : ℂ)
    nativeCenteredProjectedRestoredWordTest D g j L A e u S H pick χ ψ anchor F y =
      (referenceUV_liftSign (referenceUV_wrapImages T anchor out) *
        F (referenceUV_wrapReanchor T anchor out)) *
        (k^q * referenceUV_markedDensity A id id e
          (nativeReceivingPlacementCovariance D g j L b w) u S H) := by
  intro s T pos out b w k
  have he := nativeCenteredRestoredCovariance_eq_scaledPlacement D g hL j
    (fun i => (χ i, pos (.inl i))) (fun i => (ψ i,pos (.inr (.inl i))))
  dsimp only at he
  unfold nativeCenteredProjectedRestoredWordTest
  dsimp only
  rw [he, nativeCenteredProjectedHistory_covariance_smul]

private theorem projectedRestoredWordTest_translate
    {r q t d : ℕ} {f : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (v : ℝ × ℝ) :
    let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H pick χ ψ anchor F
    word (fun i l => y i l + v) = word y := by
  intro word
  let T := packet7InitialRadius D / 2 * L
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let pos (k : Fin q ⊕ (Fin q ⊕ Fin t)) (y : Y) := y (pick k).1 (.inl (pick k).2)
  let out (y : Y) := Sum.elim (fun i => pos (.inr (.inr i)) y) Fin.elim0
  let b (y : Y) (i : Fin q) := (χ i,(packet7InitialRadius D/2)⁻¹ • pos (.inl i) y)
  let w (y : Y) (i : Fin q) := (ψ i,(packet7InitialRadius D/2)⁻¹ • pos (.inr (.inl i)) y)
  let C y := nativeReceivingPlacementCovariance D g j L (b y) (w y)
  have hO : out (fun i l => y i l + v) = fun l => out y l + v := by
    funext l
    rcases l with l | l
    · rfl
    · exact Fin.elim0 l
  have hCv : C (fun i l => y i l + v) = C y := by
    ext i l : 1
    simp only [C, nativeReceivingPlacementCovariance, Matrix.of_apply, b, w, pos,
      smul_add, add_sub_add_right_eq_sub]
  let J z := referenceUV_liftSign (referenceUV_wrapImages T anchor z) *
    F (referenceUV_wrapReanchor T anchor z)
  let k : ℂ := -((packet7C3Parameters D).sqrtDisc : ℂ) / (packet7InitialRadius D / 2 : ℝ)
  have hword (y : Y) : word y = J (out y) * (k^q * referenceUV_markedDensity A id id e (C y) u S H) :=
    projectedRestoredWordTest_congr_covariance D g j L hL A e u S H pick χ ψ anchor F y
  rw [hword, hword, hO, hCv]
  exact congrArg (fun z => z * (k^q * referenceUV_markedDensity A id id e (C y) u S H))
    (projectedWrap_translate T anchor F (out y) v)

private theorem projectedRestoredWordTest_measurable_bounded
    {r q t d : ℕ} {f : Fin (r+1) → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B) :
    let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H pick χ ψ anchor F
    Measurable word ∧ ∃ M, ∀ y, ‖word y‖ ≤ M := by
  intro word
  let c := packet7InitialRadius D
  let s := c/2
  let T := s*L
  let P := packet7C3Parameters D
  let Y := ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ
  let pos (k : Fin q ⊕ (Fin q ⊕ Fin t)) (y : Y) := y (pick k).1 (.inl (pick k).2)
  let out (y : Y) := Sum.elim (fun i => pos (.inr (.inr i)) y) Fin.elim0
  let b (y : Y) (i : Fin q) := (χ i,s⁻¹ • pos (.inl i) y)
  let w (y : Y) (i : Fin q) := (ψ i,s⁻¹ • pos (.inr (.inl i)) y)
  let k : ℂ := -(P.sqrtDisc : ℂ) / (s : ℂ)
  let C (y : Y) (i l : Fin q) := nativeReceivingPlacementCovariance D g j L (b y) (w y) i l
  let H₀ (C : Fin q → Fin q → ℂ) := referenceUV_markedDensity A id id e (Matrix.of C) u S H
  let test y := referenceUV_liftSign (referenceUV_wrapImages T anchor y) *
    F (referenceUV_wrapReanchor T anchor y)
  have hword (y : Y) : word y = test (out y) * (k^q * H₀ (C y)) :=
    projectedRestoredWordTest_congr_covariance D g j L hL A e u S H pick χ ψ anchor F y
  have hpos (i : Fin q ⊕ (Fin q ⊕ Fin t)) : Continuous (pos i) :=
    (continuous_apply _).comp (continuous_apply _)
  let bw (y : Y) : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ) :=
    ((fun i => s⁻¹ • pos (.inl i) y), fun i => s⁻¹ • pos (.inr (.inl i)) y)
  have hleft (i : Fin q) : Continuous (fun y : Y => s⁻¹ • pos (.inl i) y) :=
    (hpos (.inl i)).const_smul s⁻¹
  have hright (i : Fin q) : Continuous (fun y : Y => s⁻¹ • pos (.inr (.inl i)) y) :=
    (hpos (.inr (.inl i))).const_smul s⁻¹
  have hbw : Continuous bw := (continuous_pi hleft).prodMk (continuous_pi hright)
  have hC (i l : Fin q) : Continuous (fun y : Y => C y i l) := by
    let K (x : (Fin q → ℝ × ℝ) × (Fin q → ℝ × ℝ)) :=
      nativeReceivingPlacementCovariance D g j L (fun l => (χ l,x.1 l))
        (fun l => (ψ l,x.2 l)) i l
    change Continuous (K ∘ bw)
    have hK : Continuous K :=
      continuous_nativeReceivingPlacementCovariance_apply D g j L χ ψ i l
    exact hK.comp hbw
  have hH₀ : Continuous H₀ := referenceUV_markedDensity_continuous A e u Matrix.of
    (fun i l => (continuous_apply l).comp (continuous_apply i)) S hS H
  have hCont : Continuous (fun y : Y => H₀ (C y)) :=
    hH₀.comp (continuous_pi fun i => continuous_pi (hC i))
  have hOut : Measurable out := Measurable.of_eval fun i => by
    rcases i with i | i
    · exact (hpos _).measurable
    · exact Fin.elim0 i
  have hTest : Measurable test :=
    ((measurable_of_countable referenceUV_liftSign).comp (referenceUV_wrapImages_measurable _ _)).mul
      (hF.comp (referenceUV_wrapReanchor_measurable _ _))
  have hMeas : Measurable word := by
    rw [funext hword]
    exact (hTest.comp hOut).mul (hCont.measurable.const_mul _)
  let Γ := (192*c / (Real.pi^2*P.sqrtDisc)) / 2^j
  obtain ⟨B₀, hB₀⟩ := (isCompact_closedBall (0 : Fin q → Fin q → ℂ) Γ).exists_bound_of_continuousOn
    hH₀.continuousOn
  have hh (y : Y) : ‖H₀ (C y)‖ ≤ B₀ := by
    apply hB₀ (C y)
    rw [Metric.mem_closedBall, dist_zero_right]
    have hΓ : 0 ≤ Γ := by dsimp only [Γ]; positivity [packet7Radius_pos D, P.sqrtDisc_pos]
    exact (pi_norm_le_iff_of_nonneg hΓ).mpr fun i =>
      (pi_norm_le_iff_of_nonneg hΓ).mpr fun l =>
        norm_nativeReceivingPlacementCovariance_apply_le D g j hL hz (b y) (w y) i l
  have hnorm (y : (Fin t ⊕ Fin 0) → ℝ × ℝ) : ‖test y‖ ≤ B := by
    have hsign : ‖referenceUV_liftSign (referenceUV_wrapImages T anchor y)‖ = 1 := by
      simpa only [toReal_enorm, ENNReal.toReal_one] using
        congrArg ENNReal.toReal (referenceUV_liftSign_enorm (referenceUV_wrapImages T anchor y))
    simpa only [test, norm_mul, hsign, one_mul] using hB (referenceUV_wrapReanchor T anchor y)
  have hBound (y : Y) : ‖word y‖ ≤ B * (‖k‖^q*B₀) := by
    rw [hword]
    simp only [norm_mul, norm_pow]
    exact mul_le_mul (hnorm _) (mul_le_mul_of_nonneg_left (hh y) (by positivity))
      (by positivity) ((norm_nonneg _).trans (hnorm (out y)))
  exact ⟨hMeas, _, hBound⟩

/-- The common Haar translation can be removed for the actual restored
covariance and every bounded measurable even-degree retained test.
The original signed input measures remain in the pairing. -/
theorem nativeCenteredProjectedRestoredWordTest_pair_eq_pinned
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (hS : S ∈ wickSpanningTrees)
    (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (root : Fin (r+1))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    [∀ i, IsFiniteMeasure (U i).variation] :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H pick χ ψ anchor F
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → ReferenceUVSquareTorus T) (i : Fin (r+1)) :=
      referenceUV_squareCellLift T (if hi : i ≠ root then z ⟨i, hi⟩ else 0)
    let M := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ y, word y ∂[M; referenceUV_coefficientProduct
      (fun i => referenceUV_restoreCoefficient T (U i))]) =
      ∫ᵛ y, (∫ z, (T : ℂ)^2 * word (fun i l => y i l + Z z i)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus T))))
        ∂[M; referenceUV_coefficientProduct U] := by
  intro T word I Z M
  have hT : 0 < T := mul_pos (half_pos (packet7Radius_pos D)) hL
  obtain ⟨hMeas, B₀, hBound⟩ := projectedRestoredWordTest_measurable_bounded
    D g j L hL hz A e u S hS H pick χ ψ anchor F hF B hB
  exact centeredHistory_pair_eq_pinned hEven T hT root U word hMeas B₀ hBound
    (nativeCenteredProjectedRestoredWordTest_add_images ht D g j L hL A e u S H pick χ ψ anchor F)
    (projectedRestoredWordTest_translate D g j L hL A e u S H pick χ ψ anchor F)

private theorem integral_projectedTest_central
    {r : ℕ} (T : ℝ) [Fact (0 < T)] (root : Fin (r+1)) (rank : Fin (r+1) → ℕ)
    (hr : ∀ i, i ≠ root → rank root < rank i)
    (p : {i : Fin (r+1) // i ≠ root} → Fin (r+1)) (hp : ∀ i, rank (p i) < rank i.val)
    (off : {i : Fin (r+1) // i ≠ root} → ℝ × ℝ)
    (fwd : {i : Fin (r+1) // i ≠ root} → Bool)
    (test : (Fin (r+1) → ℝ × ℝ) → ℂ) (hTest : Measurable test)
    (hImage : ∀ y (k : Fin (r+1) → ℤ × ℤ),
      test (fun i => y i + referenceUV_imageDisplacement T (k i)) = test y) :
    let G := ReferenceUVSquareTorus T
    let I := {i : Fin (r+1) // i ≠ root}
    let Z (z : I → G) (v : Fin (r+1)) := if hv : v ≠ root then z ⟨v,hv⟩ else 0
    let P (z : I → ℝ × ℝ) := continuumTreeTranslation root rank p hp fwd 0 z off
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
    (∫ z : I → G, test (fun i => referenceUV_squareCellLift T (Z z i))
      ∂Measure.pi (fun _ : I => (volume : Measure G))) =
      ∫ z : I → ℝ × ℝ in central, test (P z) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  intro G I Z P central
  let lift (z : I → G) := referencePlanar_coherentTreeLift T root rank p hp fwd (Z z) off
  have hsame (z : I → G) : test (lift z) = test (fun i => referenceUV_squareCellLift T (Z z i)) := by
    let a (i : Fin (r+1)) := referenceUV_squareCellLift T (Z z i)
    let k (i : Fin (r+1)) := referenceUV_liftImageIndex T (a i) (lift z i)
    have hq (i : Fin (r+1)) : referenceUV_toSquareTorus T (lift z i) =
        referenceUV_toSquareTorus T (a i) := by
      simp only [lift, a, referencePlanar_coherentTreeLift_quotient, referenceUV_squareCellLift_quotient]
    have hv : lift z = fun i => a i + referenceUV_imageDisplacement T (k i) :=
      funext fun i => referenceUV_add_image_of_quotient_eq T _ _ (hq i)
    rw [hv, hImage]
  calc
    _ = ∫ z, test (lift z) ∂Measure.pi (fun _ : I => (volume : Measure G)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun z => (hsame z).symm)
    _ = _ := by
      simpa only [lift, central, P, Z, referenceUV_squareCellLift_zero] using
        integral_continuumTreeTranslation_central root rank p hp fwd T 0 hr off test hTest

private theorem projectedRestoredWordTest_add_vertex_images
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (S : Finset (ForestPair (Fin (r+1)))) (H : ContractionHistory q S.toList.length)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (z : Fin (r+1) → ℝ × ℝ)
    (k : Fin (r+1) → ℤ × ℤ) :
    let T := packet7InitialRadius D / 2 * L
    let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H pick χ ψ anchor F
    word (fun i l => y i l + (z i + referenceUV_imageDisplacement T (k i))) =
      word (fun i l => y i l + z i) := by
  intro T word
  have h := nativeCenteredProjectedRestoredWordTest_add_images ht D g j L hL A e u S H
    pick χ ψ anchor F (fun i l => y i l + z i) (fun i _ => k i)
  dsimp only at h
  rw [Finset.prod_eq_one (fun i _ => even_image_product (hEven i) (k i)), one_mul] at h
  have hy : (fun i l => y i l + (z i + referenceUV_imageDisplacement T (k i))) =
      fun i l => match l with
      | .inl l => (y i (.inl l) + z i) + referenceUV_imageDisplacement T (k i)
      | .inr l => Fin.elim0 l := by
    funext i l
    cases l with
    | inl l => exact (add_assoc _ _ _).symm
    | inr l => exact Fin.elim0 l
  rw [hy]
  exact h

/-- The pinned restored test is the same signed history in coherent
central tree coordinates. This holds for every positive even retained
degree and uses the actual black and white offsets of the selected
lines. -/
theorem nativeCenteredProjectedRestoredWordTest_pinned_eq_central
    {r q t d : ℕ} {f : Fin (r+1) → ℕ} (hEven : ∀ i, Even (f i)) (ht : Even t)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ) (hL : 0 < L)
    [Fact (0 < packet7InitialRadius D / 2 * L)]
    (hz : ‖nativeStepRatio D g j‖ ≤ 1/2)
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+t))
    (e : Fin t → GeneratorSpace d) (u : Finset (Fin (2*d)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i))
    (χ ψ : Fin q → ℤˣ) (anchor : Fin t ⊕ Fin 0)
    (H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex)
    (F : ((Fin t ⊕ Fin 0) → ℝ × ℝ) → ℂ) (hF : Measurable F)
    (B : ℝ) (hB : ∀ y, ‖F y‖ ≤ B)
    (root : Fin (r+1)) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let T := packet7InitialRadius D/2*L
    let G := ReferenceUVSquareTorus T
    let S := H.1.val
    let J := forestEdgeSetGraph (fun e : ForestPair (Fin (r+1)) => e.1.1) (fun e => e.1.2) S
    let hJ := (wickSpanningTrees_isTree H.1.property).connected
    let I := {i : Fin (r+1) // i ≠ root}
    let p := renormalizedAnchorParent J hJ root
    let k := jetKernelOneStepParentLineIndex S H.1.property root
    let b (i : I) := pick (.inl (jetKernelOneStepHistoryBlackEmbedding H.2.val (k i)))
    let w (i : I) := pick (.inr (.inl (jetKernelOneStepHistoryWhiteEmbedding H.2.val (k i))))
    let off (i : I) := y (b i).1 (.inl (b i).2) - y (w i).1 (.inl (w i).2)
    let fwd (i : I) : Bool := decide ((b i).1 = i.val)
    let Z (z : I → G) (v : Fin (r+1)) := if hv : v ≠ root then z ⟨v,hv⟩ else 0
    let P (z : I → ℝ × ℝ) :=
      continuumTreeTranslation root (fun i => J.dist i root) p
        (renormalizedAnchorParent_decreases J hJ root) fwd 0 z off
    let central := Set.univ.pi (fun _ : I => Metric.closedBall (0 : ℝ × ℝ) (T/2))
    let word := nativeCenteredProjectedRestoredWordTest D g j L A e u S H.2.val pick χ ψ anchor F
    let test (z : Fin (r+1) → ℝ × ℝ) := word (fun i l => y i l + z i)
    (∫ z : I → G, test (fun i => referenceUV_squareCellLift T (Z z i))
      ∂Measure.pi (fun _ : I => (volume : Measure G))) =
      ∫ z : I → ℝ × ℝ in central, test (P z) ∂Measure.pi (fun _ : I => (volume : Measure (ℝ × ℝ))) := by
  intro T G S J hJ I p k b w off fwd Z P central word test
  let rank (i : Fin (r+1)) := J.dist i root
  have hr (i : Fin (r+1)) (hi : i ≠ root) : rank root < rank i := by
    simp only [rank, SimpleGraph.dist_self]
    exact hJ.pos_dist_of_ne hi
  have hp := renormalizedAnchorParent_decreases J hJ root
  have hWord : Measurable word := (projectedRestoredWordTest_measurable_bounded
    D g j L hL hz A e u S H.1.property H.2.val pick χ ψ anchor F hF B hB).1
  let shift (z : Fin (r+1) → ℝ × ℝ) (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin 0) :=
    y i l + z i
  have hSlot (i : Fin (r+1)) (l : Fin (f i) ⊕ Fin 0) : Measurable (fun z => shift z i l) :=
    measurable_const.add (measurable_pi_apply i)
  have hShift : Measurable shift :=
    Measurable.of_eval fun i => Measurable.of_eval (hSlot i)
  have hTest : Measurable (word ∘ shift) :=
    Measurable.comp (g := word) (f := shift) hWord hShift
  have hImage (z : Fin (r+1) → ℝ × ℝ) (k : Fin (r+1) → ℤ × ℤ) :
      (word ∘ shift) (fun i => z i + referenceUV_imageDisplacement T (k i)) = (word ∘ shift) z :=
    projectedRestoredWordTest_add_vertex_images hEven ht D g j L hL A e u S H.2.val
      pick χ ψ anchor F y z k
  exact integral_projectedTest_central T root rank hr p hp off fwd (word ∘ shift) hTest hImage

end TiltedIsing.Impl.Reference.Packet7R1
