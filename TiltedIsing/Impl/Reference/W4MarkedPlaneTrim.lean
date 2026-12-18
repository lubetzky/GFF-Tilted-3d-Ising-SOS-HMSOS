-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimFirst
public import TiltedIsing.Impl.Reference.PlaneTrimFinite
public import TiltedIsing.Impl.Reference.PlaneTrimLabel
public import TiltedIsing.Impl.Reference.W4SuccessorRetainedAdapter
public import TiltedIsing.Impl.Reference.W4MarkedZeroMomentumRows
public import TiltedIsing.Impl.Reference.PositionShellInstances
import Mathlib.Tactic

/-! # The plane trim of a marked (one-source) label

For a label of degree `f` with one source slot, the trim of
`NativePositionTrim f 1 dirs` is either `keep` (the row is returned unchanged) or `marked` (a
derivative free bilinear `f = 2` loses its constant, replaced by the four first-order Taylor
branches pinned at the source slot). The plane label sum of the fermion restrictions
(`fermionRestrict`) of the branches is the plane label sum of the fermion restriction of the row,
minus the same label term at zero momentum (the removed constant). This file proves the
identity at the level of the leaf symbol, of one label, and of a label family, the marked analogue
of `planeFirstTaylor_leafSum`, `planeLabelTerm_trim_sum` and `planeLabelTrim_hasSum`. -/

@[expose] public section

open Classical MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section leaf

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

theorem fermionRestrict_smul (f m : ℕ) (t : ℝ) (y : (Fin f ⊕ Fin m) → ℝ × ℝ) :
    fermionRestrict f m (t • y) = t • fermionRestrict f m y := by
  funext i
  rcases i with k | k
  · rfl
  · exact k.elim0

/-- The leaf readout of the fermion restriction of a Taylor jet measure of a one-source measure,
as an integral over the segment. -/
theorem planeLeafReadout_map_taylorJet {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] (k : ℕ)
    (u : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ((Fin f ⊕ Fin 1) → ℝ × ℝ)) (hu : Measurable u)
    (m : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ℝ) (hm : Measurable m) (him : Integrable m U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((referencePlanar_p115_taylorJetMeasure k U u m).map (fermionRestrict f 1)) μ =
      ∫ᵛ x, m x • segmentIntegral k (planeLeafExponent P hs μ (fermionRestrict f 1 (u x)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  unfold planeLeafReadout
  have hR := measurable_fermionRestrict f 1
  have hF := measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
    P hs μ
  have := taylorJet_isFiniteVariation k U u hu m hm him
  have hInt : (referencePlanar_p115_taylorJetMeasure k U u m).Integrable
      (fun x => planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ
        (fermionRestrict f 1 x)) :=
    Integrable.of_bound (hF.comp hR).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x =>
        (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ _).le)
  rw [VectorMeasure.integral_map hR hF.aestronglyMeasurable hInt]
  have h := referencePlanar_p115_taylorJetMeasure_pair k U u hu m hm him
    (fun y => planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ
      (fermionRestrict f 1 y)) (hF.comp hR) 1
    (fun y => (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
      P hs μ _).le)
  refine h.trans ?_
  refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [segmentIntegral]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [fermionRestrict_smul, planeLeafPhase_eq_exp, planeLeafExponent_smul]

/-- The phase of the fermion restriction is invariant under reanchoring at the source slot, at
neutral fermion momenta. -/
theorem planeLeafExponent_fermionReanchor {f : ℕ}
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0)
    (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) :
    planeLeafExponent P hs μ (fermionRestrict f 1 (referenceUV_reanchor (Sum.inr 0) x)) =
      planeLeafExponent P hs μ (fermionRestrict f 1 x) := by
  have h0 : ∑ i : Fin f, μ (.inl i) = 0 := by
    simpa [Fintype.sum_sum_type] using hμ
  have h : ∑ i : Fin f, planeLinePairing P hs (μ (.inl i)) (x (Sum.inr 0)) = 0 := by
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, h0]
    simp
  simp only [planeLeafExponent, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero]
  have e : ∀ i : Fin f, fermionRestrict f 1 (referenceUV_reanchor (Sum.inr 0) x) (.inl i) =
      x (.inl i) - x (Sum.inr 0) := fun i => rfl
  have e' : ∀ i : Fin f, fermionRestrict f 1 x (.inl i) = x (.inl i) := fun i => rfl
  simp only [e, e', map_sub, Finset.sum_sub_distrib, h, sub_zero]

/-- **The first-order marked trim at the leaf.**  The sum over the branches `(i, a)` of the leaf
symbol terms of the fermion restrictions of the first-order Taylor rows pinned at the source slot,
with the derivative `a` added at the slot `i`, is the leaf readout of the fermion restriction of
the row minus its total mass, at neutral fermion momenta. -/
theorem planeMarkedTaylor_leafSum {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l : Fin f,
      Integrable (fun x : (Fin f ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ k : Fin f × Fin 2,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((nativePositionFirstTaylorRow (referenceUV_reanchor (Sum.inr 0)) U k).map
          (fermionRestrict f 1)) (nativeSquareFirstTrimDirs k) μ =
      planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (U.map (fermionRestrict f 1)) μ - U Set.univ := by
  classical
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  set pin : Fin f ⊕ Fin 1 := Sum.inr 0 with hpin
  set u : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ((Fin f ⊕ Fin 1) → ℝ × ℝ) := referenceUV_reanchor pin
    with hu
  have hum : Measurable u := referenceUV_reanchor_measurable pin
  have hRc : Continuous (fermionRestrict f 1) := by
    refine continuous_pi fun l => ?_
    rcases l with k | k
    · exact continuous_apply _
    · exact k.elim0
  set Φ : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ℂ :=
    fun x => planeLeafExponent P hs μ (fermionRestrict f 1 (u x)) with hΦ
  have huc : Continuous u := by
    refine continuous_pi fun l => ?_
    exact (continuous_apply _).sub (continuous_apply pin)
  have hΦc : Continuous Φ := (continuous_planeLeafExponent P hs μ).comp (hRc.comp huc)
  let m (k : Fin f × Fin 2) : ((Fin f ⊕ Fin 1) → ℝ × ℝ) → ℝ :=
    fun x => (![(u x (.inl k.1)).1, (u x (.inl k.1)).2] : Fin 2 → ℝ) k.2
  have hmc (k : Fin f × Fin 2) : Continuous (m k) := by
    have h1 : Continuous fun x : (Fin f ⊕ Fin 1) → ℝ × ℝ => (u x (.inl k.1)) :=
      (continuous_apply _).sub (continuous_apply pin)
    obtain ⟨i, a⟩ := k
    fin_cases a
    · exact h1.fst
    · exact h1.snd
  have hmi (k : Fin f × Fin 2) : Integrable (m k) U.variation := by
    refine (hmom k.1).mono' (hmc k).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨i, a⟩ := k
    have h1 : ‖(u x (.inl i)).1‖ ≤ ‖x (.inl i) - x pin‖ := by
      have := norm_fst_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
    have h2 : ‖(u x (.inl i)).2‖ ≤ ‖x (.inl i) - x pin‖ := by
      have := norm_snd_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
    fin_cases a
    · exact h1
    · exact h2
  have hseg (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) : ‖segmentIntegral 0 (Φ x)‖ ≤ 1 :=
    norm_segmentIntegral_le_one 0 (planeLeafExponent_re P hs μ _)
  have hbranch (k : Fin f × Fin 2) :
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((nativePositionFirstTaylorRow u U k).map (fermionRestrict f 1))
        (nativeSquareFirstTrimDirs k) μ =
      ∫ᵛ x, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x)) ∂[B; U] := by
    unfold planeLeafSymbolTerm
    rw [prod_planeDerivFactor_firstTrimDirs]
    unfold nativePositionFirstTaylorRow
    rw [planeLeafReadout_map_taylorJet P hs U 0 u hum (m k) (hmc k).measurable (hmi k) μ]
    rw [← referenceUV_pair_const_mul]
    · refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.real_smul]
      rfl
    · refine (hmi k).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have : Continuous fun x => m k x • segmentIntegral 0 (Φ x) :=
          (hmc k).smul ((continuous_segmentIntegral 0).comp hΦc)
        exact this.aestronglyMeasurable
      · rw [norm_smul]
        calc ‖m k x‖ * ‖segmentIntegral 0 (Φ x)‖ ≤ ‖m k x‖ * 1 :=
              mul_le_mul_of_nonneg_left (hseg x) (norm_nonneg _)
          _ = ‖m k x‖ := mul_one _
  have hint (k : Fin f × Fin 2) : U.Integrable (fun x =>
      planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x))) := by
    refine ((hmi k).norm.const_mul ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖).mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · have : Continuous fun x => planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
          ((m k x : ℂ) * segmentIntegral 0 (Φ x)) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp (hmc k)).mul
          ((continuous_segmentIntegral 0).comp hΦc))
      exact this.aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real]
      calc ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖ * (‖m k x‖ *
            ‖segmentIntegral 0 (Φ x)‖) ≤ ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖ *
            (‖m k x‖ * 1) := by gcongr; exact hseg x
        _ = _ := by rw [mul_one]
  have hpt (x : (Fin f ⊕ Fin 1) → ℝ × ℝ) :
      ∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x)) =
      Complex.exp (planeLeafExponent P hs μ (fermionRestrict f 1 x)) - 1 := by
    have h1 : ∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        (m k x : ℂ) = Φ x := by
      rw [Fintype.sum_prod_type]
      simp only [hΦ, planeLeafExponent, Fintype.sum_sum_type, Finset.univ_eq_empty,
        Finset.sum_empty, add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact planeLinePairing_coords_sum P hs (μ (.inl i)) (u x (.inl i))
    calc _ = (∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
          (m k x : ℂ)) * segmentIntegral 0 (Φ x) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = Φ x * segmentIntegral 0 (Φ x) := by rw [h1]
      _ = Complex.exp (Φ x) - 1 := mul_integral_exp_segment (Φ x)
      _ = _ := by rw [hΦ]; simp only [hu, hpin, planeLeafExponent_fermionReanchor P hs μ hμ x]
  simp_rw [hbranch]
  rw [← VectorMeasure.integral_finsetSum (B := B) Finset.univ (fun k _ => hint k)]
  simp_rw [hpt]
  have hexp : U.Integrable (fun x => Complex.exp (planeLeafExponent P hs μ (fermionRestrict f 1 x))) := by
    refine Integrable.of_bound (C := 1)
      ((continuous_planeLeafExponent P hs μ).comp hRc).cexp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp, planeLeafExponent_re P hs μ _, Real.exp_zero]
  rw [VectorMeasure.integral_fun_sub hexp (integrable_const (1 : ℂ))]
  unfold planeLeafReadout
  have hR := measurable_fermionRestrict f 1
  have hF := measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
    P hs μ
  have hInt : U.Integrable (fun x => planeLeafPhase (r := 0) (f := fun _ => f)
      (src := fun _ => 0) (v := 0) P hs μ (fermionRestrict f 1 x)) :=
    Integrable.of_bound (hF.comp hR).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x =>
        (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ _).le)
  rw [VectorMeasure.integral_map hR hF.aestronglyMeasurable hInt]
  have hread : ∫ᵛ x, planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0)
      P hs μ (fermionRestrict f 1 x) ∂[B; U] =
      ∫ᵛ x, Complex.exp (planeLeafExponent P hs μ (fermionRestrict f 1 x)) ∂[B; U] := by
    refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact planeLeafPhase_eq_exp P hs μ _
  rw [hread, VectorMeasure.integral_const]
  simp [hB]

end leaf

section leaf2

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

section cases

/-- The trim removes the constant of a derivative free marked bilinear. -/
def NativePositionTrim.IsMarked {f m : ℕ} {dirs : Fin f → List (Fin 2)} :
    NativePositionTrim f m dirs → Prop
  | .marked .. => True
  | _ => False

/-- The marked sector: the first-order Taylor trim pinned at the source slot. -/
theorem planeTrim_leafSum_marked {f : ℕ} {dirs : Fin f → List (Fin 2)} (hf : f = 2)
    (hm : (1 : ℕ) = 1) (h : ordinaryJetOrder dirs = 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l : Fin f,
      Integrable (fun x : (Fin f ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ b : (NativePositionTrim.marked hf hm h).Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (((NativePositionTrim.marked hf hm h).measure nativePositionTrimGeometryP U b).map
          (fermionRestrict f 1)) ((NativePositionTrim.marked hf hm h).directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (U.map (fermionRestrict f 1)) dirs μ - U Set.univ := by
  subst hf
  have h1 := planeMarkedTaylor_leafSum P hs U hmom μ hμ
  rw [planeLeafSymbolTerm_noDirs P hs dirs h _ μ, ← h1]
  refine Fintype.sum_equiv (Equiv.refl (Fin 2 × Fin 2)) _ _ (fun b => ?_)
  rfl

/-- The irrelevant sector: the trim is the identity and nothing is subtracted. -/
theorem planeTrim_leafSum_keep_marked {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (hk : 3 ≤ f / 2 + (ordinaryJetOrder dirs + 1))
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    ∑ b : (NativePositionTrim.keep (m := 1) (dirs := dirs) hk).Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (((NativePositionTrim.keep (m := 1) (dirs := dirs) hk).measure
          nativePositionTrimGeometryP U b).map (fermionRestrict f 1))
        ((NativePositionTrim.keep (m := 1) (dirs := dirs) hk).directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (U.map (fermionRestrict f 1)) dirs μ := by
  refine (Fintype.sum_equiv (Equiv.refl Unit) _ (fun _ => planeLeafSymbolTerm (r := 0)
    (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs (U.map (fermionRestrict f 1)) dirs μ)
    (fun b => rfl)).trans ?_
  simp

/-- **The plane trim of one marked block.**  The sum over the branches of the leaf symbol terms of
the fermion restrictions of the trimmed rows is the leaf symbol term of the fermion restriction of
the block, minus its total mass when the trim removes the constant. -/
theorem planeTrim_leafSum_markedSector {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (T : NativePositionTrim f 1 dirs)
    (U : VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l : Fin f,
      Integrable (fun x : (Fin f ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ b : T.Branch,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        ((T.measure nativePositionTrimGeometryP U b).map (fermionRestrict f 1))
        (T.directions b) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (U.map (fermionRestrict f 1)) dirs μ - (if T.IsMarked then U Set.univ else 0) := by
  cases T with
  | keep hk =>
    rw [planeTrim_leafSum_keep_marked P hs hk U μ, ite_eq_right_iff.mpr (fun h => by
      simp [NativePositionTrim.IsMarked] at h), sub_zero]
  | quadratic hf hm h => exact absurd hm (by decide)
  | slope hf hm h => exact absurd hm (by decide)
  | quartic hf hm h => exact absurd hm (by decide)
  | marked hf hm h =>
    rw [planeTrim_leafSum_marked P hs hf hm h U hmom μ hμ,
      ite_eq_left_iff.mpr (fun h => absurd (by simp [NativePositionTrim.IsMarked]) h)]

end cases

end leaf2

section label

variable (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (M : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ)
  (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 1 (dirs ℓ))

/-- The fermion restrictions of the rows of a one-source label family. -/
noncomputable def markedPush (ℓ : I) :
    VectorMeasure ((Fin (deg ℓ) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  (M ℓ).map (fermionRestrict (deg ℓ) 1)

/-- The labels of the trimmed one-source family: a label with a branch of its trim. -/
abbrev MarkedTrimLabel : Type _ := Σ ℓ : I, (trim ℓ).Branch

/-- The fermion restrictions of the trimmed rows of a one-source label family (the outgoing
normalization of the one-source sector is one). -/
noncomputable def markedTrimRows (x : MarkedTrimLabel deg dirs trim) :
    VectorMeasure ((Fin (deg x.1) ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  ((trim x.1).measure nativePositionTrimGeometryP (M x.1) x.2).map (fermionRestrict (deg x.1) 1)

/-- The derivative labels of the trimmed rows. -/
def markedTrimDirs (x : MarkedTrimLabel deg dirs trim) : Fin (deg x.1) → List (Fin 2) :=
  (trim x.1).directions x.2

/-- The momentum independent constant removed by the trim at a label read at `N` slots: the
signed permutation sum of the total masses of the colour matched leaves, when the trim removes
the zero-jet term of a derivative free marked bilinear, and zero otherwise. -/
noncomputable def markedTrimLoc (N : ℕ) (ℓ : I) (β : Fin N → Fin 4) : ℂ :=
  if (trim ℓ).IsMarked then
    (if h : deg ℓ = N then ∑ π : Equiv.Perm (Fin N), (Equiv.Perm.sign π : ℂ) *
      (if ∀ x, planeColourOfLabel D (β (π (Fin.cast h x))) = col ℓ x then M ℓ Set.univ else 0)
    else 0)
  else 0

/-- **The plane trim of one marked label.**  The label terms of the trimmed rows summed over the
branches of the trim of a label are the label term of the label minus the momentum independent
term `markedTrimLoc`, at conserved momenta of a flavour neutral label. -/
theorem planeLabelTerm_markedTrim_sum (N : ℕ) (ℓ : I) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hneut : PlaneFlavourNeutral D (col ℓ)) [IsFiniteMeasure (M ℓ).variation]
    (hmom : ∀ l : Fin (deg ℓ),
      Integrable (fun x : (Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖)
        (M ℓ).variation) :
    ∑ b : (trim ℓ).Branch,
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N ⟨ℓ, b⟩ β p =
      planeLabelTerm D deg col dirs (markedPush deg M) N ℓ β p -
        markedTrimLoc D deg col dirs M trim N ℓ β := by
  unfold planeLabelTerm markedTrimLoc
  by_cases h : deg ℓ = N
  · simp only [dite_eq_left h]
    have hper (π : Equiv.Perm (Fin N)) :
        ∑ b : (trim ℓ).Branch, (Equiv.Perm.sign π : ℂ) *
          planeColourLeaf (r := 0) (f := fun _ => deg ℓ) (v := 0) D (col ℓ)
            (markedTrimRows deg dirs M trim ⟨ℓ, b⟩) (markedTrimDirs deg dirs trim ⟨ℓ, b⟩)
            (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x))) =
        (Equiv.Perm.sign π : ℂ) * planeColourLeaf (r := 0) (f := fun _ => deg ℓ) (v := 0) D (col ℓ)
            (markedPush deg M ℓ) (dirs ℓ)
            (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x))) -
          (if (trim ℓ).IsMarked then
            (Equiv.Perm.sign π : ℂ) *
              (if ∀ x, planeColourOfLabel D (β (π (Fin.cast h x))) = col ℓ x
                then M ℓ Set.univ else 0)
          else 0) := by
      rw [← Finset.mul_sum]
      by_cases hmatch : ∀ x, planeColourOfLabel D (β (π (Fin.cast h x))) = col ℓ x
      · set e : Fin (deg ℓ) ≃ Fin N := (finCongr h).trans π with he
        have hμ : ∑ k, planeRetainedMomenta (fun x => β (π (Fin.cast h x)))
            (fun x => p (π (Fin.cast h x))) k = 0 :=
          planeRetainedMomenta_sum_eq_zero D (col ℓ) hneut e β p hcons hmatch
        have hleaf (b : (trim ℓ).Branch) :
            planeColourLeaf (r := 0) (f := fun _ => deg ℓ) (v := 0) D (col ℓ)
              (markedTrimRows deg dirs M trim ⟨ℓ, b⟩) (markedTrimDirs deg dirs trim ⟨ℓ, b⟩)
              (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x))) =
            planeLeafSymbolTerm (r := 0) (f := fun _ => deg ℓ) (src := fun _ => 0) (v := 0)
              (packet7C3Parameters D) (planeHalf_pos D)
              (((trim ℓ).measure nativePositionTrimGeometryP (M ℓ) b).map
                (fermionRestrict (deg ℓ) 1))
              ((trim ℓ).directions b)
              (planeRetainedMomenta (fun x => β (π (Fin.cast h x)))
                (fun x => p (π (Fin.cast h x)))) := by
          unfold planeColourLeaf
          rw [ite_eq_left hmatch]
          rfl
        simp only [hleaf]
        have hsum := planeTrim_leafSum_markedSector (packet7C3Parameters D) (planeHalf_pos D)
          (trim ℓ) (M ℓ) hmom
          (planeRetainedMomenta (fun x => β (π (Fin.cast h x))) (fun x => p (π (Fin.cast h x))))
          hμ
        rw [hsum]
        unfold planeColourLeaf planeLatticeLeaf markedPush planeRetainedMomenta
        rw [ite_eq_left hmatch, ite_eq_left hmatch]
        by_cases hmk : (trim ℓ).IsMarked
        · rw [ite_eq_left hmk, ite_eq_left hmk]; ring
        · rw [ite_eq_right hmk, ite_eq_right hmk]; ring
      · simp only [planeColourLeaf, ite_eq_right hmatch]
        simp
    rw [Finset.sum_comm]
    simp_rw [hper]
    rw [Finset.sum_sub_distrib]
    by_cases hmk : (trim ℓ).IsMarked
    · simp only [ite_eq_left hmk]
    · simp only [ite_eq_right hmk, Finset.sum_const_zero, sub_zero]
  · simp [h]

end label

/-- The shape of a one-source trim of degree two: either it removes the constant of a derivative
free bilinear, or the label carries a derivative. -/
theorem NativePositionTrim.marked_cases {f : ℕ} {dirs : Fin f → List (Fin 2)}
    (T : NativePositionTrim f 1 dirs) (hf : f = 2) :
    (T.IsMarked ∧ ∀ l, dirs l = []) ∨ (¬ T.IsMarked ∧ 1 ≤ ∑ x, (dirs x).length) := by
  cases T with
  | keep hk =>
    right
    refine ⟨by simp [NativePositionTrim.IsMarked], ?_⟩
    have h1 : 1 ≤ ordinaryJetOrder dirs := by subst hf; simp at hk; omega
    simpa [ordinaryJetOrder] using h1
  | quadratic hf hm h => exact absurd hm (by decide)
  | slope hf hm h => exact absurd hm (by decide)
  | quartic hf hm h => exact absurd hm (by decide)
  | marked hf' hm h =>
    left
    exact ⟨by simp [NativePositionTrim.IsMarked], (ordinaryJetOrder_eq_zero_iff dirs).mp h⟩

/-- The leaf readout at zero momentum is the total mass. -/
theorem planeLeafReadout_zero_momentum (P : GMT20Parameters) {s : ℝ} (hs : 0 < s) {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U 0 =
      U Set.univ := by
  unfold planeLeafReadout planeLeafPhase
  simp only [Pi.zero_apply, map_zero, AddMonoidHom.zero_apply, Complex.exp_zero,
    Finset.prod_const_one]
  have := complexMeasure_isFiniteMeasure_variation U
  rw [VectorMeasure.integral_const]
  simp

section label2

variable (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (M : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ)
  (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 1 (dirs ℓ))

/-- **The constant removed by the trim is the label term at zero momentum.**  At two slots, the
label term of the fermion restriction of the row at zero momentum is `markedTrimLoc`: a label with
a derivative vanishes at zero momentum, and a derivative free label of degree two is trimmed by
the marked trim, which removes its total mass. -/
theorem markedTrimLoc_eq_planeLabelTerm_zero (β : Fin 2 → Fin 4) (ℓ : I) :
    planeLabelTerm D deg col dirs (markedPush deg M) 2 ℓ β (fun _ => 0) =
      markedTrimLoc D deg col dirs M trim 2 ℓ β := by
  by_cases h : deg ℓ = 2
  · rcases NativePositionTrim.marked_cases (trim ℓ) h with ⟨hmk, hd⟩ | ⟨hmk, hJ⟩
    · unfold planeLabelTerm markedTrimLoc
      simp only [dite_eq_left h, ite_eq_left hmk]
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      by_cases hmatch : ∀ x, planeColourOfLabel D (β (π (Fin.cast h x))) = col ℓ x
      · simp only [planeColourLeaf, ite_eq_left hmatch]
        unfold planeLatticeLeaf
        have hdirs : dirs ℓ = fun _ => [] := funext hd
        have hμ : (Sum.elim (fun x => referenceWickCenterMomentum
            (jetLabelSign (β (π (Fin.cast h x))) • (0 : ℝ × ℝ)))
            (finZeroElim : Fin 0 → ReferenceSamplingPlane) :
            (Fin (deg ℓ) ⊕ Fin 0) → ReferenceSamplingPlane) = 0 := by
          funext l
          rcases l with i | i
          · simp [referenceWickCenterMomentum_zero]
          · exact i.elim0
        simp only [smul_zero] at hμ ⊢
        rw [planeLeafSymbolTerm_noDirs (packet7C3Parameters D) (planeHalf_pos D) (dirs ℓ)
          (by rw [ordinaryJetOrder_eq_zero_iff]; exact hd)]
        rw [hμ, planeLeafReadout_zero_momentum]
        unfold markedPush
        rw [VectorMeasure.map_apply _ (measurable_fermionRestrict _ _) MeasurableSet.univ]
        simp
      · simp [planeColourLeaf, hmatch]
    · rw [planeLabelTerm_eq_zero_of_zero_momentum D deg col dirs (markedPush deg M) 2 ℓ
        (fun _ => hJ) β]
      unfold markedTrimLoc
      simp [hmk]
  · unfold planeLabelTerm markedTrimLoc
    simp [h]

end label2

section family

variable (D : AdaptedInfraredCutoffData) {I : Type*} (deg : I → ℕ)
  (col : ∀ ℓ, Fin (deg ℓ) → Bool × Bool) (dirs : ∀ ℓ, Fin (deg ℓ) → List (Fin 2))
  (M : ∀ ℓ, VectorMeasure ((Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ) ℂ)
  (trim : ∀ ℓ, NativePositionTrim (deg ℓ) 1 (dirs ℓ))

/-- The same identity for a label that is flavour neutral or zero. -/
theorem planeLabelTerm_markedTrim_sum_of_neutral_or_zero (N : ℕ) (ℓ : I) (β : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hneut : PlaneFlavourNeutral D (col ℓ) ∨ M ℓ = 0) [IsFiniteMeasure (M ℓ).variation]
    (hmom : ∀ l : Fin (deg ℓ),
      Integrable (fun x : (Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖)
        (M ℓ).variation) :
    ∑ b : (trim ℓ).Branch,
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N ⟨ℓ, b⟩ β p =
      planeLabelTerm D deg col dirs (markedPush deg M) N ℓ β p -
        markedTrimLoc D deg col dirs M trim N ℓ β := by
  rcases hneut with hneut | hU
  · exact planeLabelTerm_markedTrim_sum D deg col dirs M trim N ℓ β p hcons hneut hmom
  · have hpush : markedPush deg M ℓ = 0 := by
      unfold markedPush
      rw [hU, VectorMeasure.map_zero]
    have hloc : markedTrimLoc D deg col dirs M trim N ℓ β = 0 := by
      unfold markedTrimLoc
      simp [hU]
    rw [planeLabelTerm_of_zero D deg col dirs (markedPush deg M) N ℓ hpush, hloc, sub_zero]
    refine Finset.sum_eq_zero fun b _ => ?_
    refine planeLabelTerm_of_zero D (fun x : MarkedTrimLabel deg dirs trim => deg x.1)
      (fun x => col x.1) (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N ⟨ℓ, b⟩
      ?_ β p
    unfold markedTrimRows
    change ((trim ℓ).measure nativePositionTrimGeometryP (M ℓ) b).map (fermionRestrict (deg ℓ) 1) = 0
    rw [hU, NativePositionTrim.measure_zero, VectorMeasure.map_zero]

/-- **The sum over the trimmed marked labels.**  The pre-trim sum minus the momentum independent
constants of the trim.  The constants are summable.  The trimmed labels carry no outgoing
normalization (the one-source sector has divisor one). -/
theorem planeLabelTrim_hasSum_marked (N : ℕ) (β : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p β p i = 0)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (col ℓ) ∨ M ℓ = 0)
    [hfin : ∀ ℓ, IsFiniteMeasure (M ℓ).variation]
    (hmom : ∀ ℓ (l : Fin (deg ℓ)),
      Integrable (fun x : (Fin (deg ℓ) ⊕ Fin 1) → ℝ × ℝ => ‖x (.inl l) - x (Sum.inr 0)‖)
        (M ℓ).variation)
    {S : ℂ} (hS : HasSum (fun ℓ => planeLabelTerm D deg col dirs (markedPush deg M) N ℓ β p) S)
    (hsum : Summable (fun x : MarkedTrimLabel deg dirs trim =>
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N x β p)) :
    Summable (fun ℓ => markedTrimLoc D deg col dirs M trim N ℓ β) ∧
      HasSum (fun x : MarkedTrimLabel deg dirs trim =>
        planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
          (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N x β p)
        (S - ∑' ℓ, markedTrimLoc D deg col dirs M trim N ℓ β) := by
  have hper (ℓ : I) : ∑ b : (trim ℓ).Branch,
      planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
        (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N ⟨ℓ, b⟩ β p =
      planeLabelTerm D deg col dirs (markedPush deg M) N ℓ β p -
        markedTrimLoc D deg col dirs M trim N ℓ β :=
    planeLabelTerm_markedTrim_sum_of_neutral_or_zero D deg col dirs M trim N ℓ β p hcons (hneut ℓ)
      (hmom ℓ)
  have hT := hsum.hasSum.sigma (fun ℓ => (hasSum_fintype _))
  simp only [hper] at hT
  have hLoc : HasSum (fun ℓ => markedTrimLoc D deg col dirs M trim N ℓ β)
      (S - ∑' x : MarkedTrimLabel deg dirs trim,
        planeLabelTerm D (fun x : MarkedTrimLabel deg dirs trim => deg x.1) (fun x => col x.1)
          (markedTrimDirs deg dirs trim) (markedTrimRows deg dirs M trim) N x β p) := by
    have h3 := hS.sub hT
    simpa using h3
  refine ⟨hLoc.summable, ?_⟩
  rw [hLoc.tsum_eq, sub_sub_cancel]
  exact hsum.hasSum

end family

section shell

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
  (contacts : NativePositionWordLabels C)

/-- The tuple and properly contracted retained-subset addresses of the one-source Wick
coefficients (the root slot of the tuple is the marked vertex). -/
abbrev NativePositionMarkedWickIndex : Type _ :=
  Σ x : (Σ r : ℕ, NativePositionShellTuple I 1 r),
    {K : NativePositionRetainedSubset (fun v => labels.degree _ (x.2 v))
      (fun v => labels.colors _ (x.2 v)) // 0 < K.pairs}

/-- Degree of an untrimmed one-source carry or Wick row. -/
noncomputable def nativePositionMarkedUntrimmedDegree :
    I 1 ⊕ NativePositionMarkedWickIndex labels → ℕ :=
  Sum.elim (labels.degree 1) (fun a => a.2.val.degree)

/-- Colours of an untrimmed one-source carry or Wick row. -/
noncomputable def nativePositionMarkedUntrimmedColors :
    (l : I 1 ⊕ NativePositionMarkedWickIndex labels) →
      Fin (nativePositionMarkedUntrimmedDegree labels l) → Bool × Bool
  | .inl i => labels.colors 1 i
  | .inr a => a.2.val.colors

/-- Derivative lists of an untrimmed one-source carry or Wick row. -/
noncomputable def nativePositionMarkedUntrimmedDirections :
    (l : I 1 ⊕ NativePositionMarkedWickIndex labels) →
      Fin (nativePositionMarkedUntrimmedDegree labels l) → List (Fin 2)
  | .inl i => labels.directions 1 i
  | .inr a => a.2.val.directions (fun v => labels.directions _ (a.1.2 v))

/-- The untrimmed one-source rows: the carried rows (with the incoming field normalization) and the
Wick coefficients with the marked vertex at the root, before the Taylor trim.  The outgoing
normalization of the one-source sector is one. -/
noncomputable def nativePositionMarkedUntrimmedRows (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) :
    (l : I 1 ⊕ NativePositionMarkedWickIndex labels) →
      VectorMeasure ((Fin (nativePositionMarkedUntrimmedDegree labels l) ⊕ Fin 1) → ℝ × ℝ) ℂ
  | .inl i => ((nativeDivisor D g j)⁻¹ ^ (labels.degree 1 i / 2)) • U 1 i
  | .inr a => a.2.val.coefficient (nativePositionShellGeometryP D g j) 0
      (fun v => labels.directions _ (a.1.2 v)) (nativePositionTupleSource (m := (1 : Fin 2)))
      (fun v => U _ (a.1.2 v))
      (fun v => if nativePositionTupleSector 1 v = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹) 1

/-- The Taylor trim of an untrimmed one-source row. -/
noncomputable def nativePositionMarkedUntrimmedTrim :
    (l : I 1 ⊕ NativePositionMarkedWickIndex labels) →
      NativePositionTrim (nativePositionMarkedUntrimmedDegree labels l) 1
        (nativePositionMarkedUntrimmedDirections labels l)
  | .inl i => nativePositionCarryTrim labels i
  | .inr a => a.2.val.trim (fun v => labels.directions _ (a.1.2 v)) (nativePositionSourceDegree_le 1)

/-- The trimmed one-source labels, with their contact labels, are the one-source shell labels. -/
noncomputable def nativePositionMarkedShellEquiv :
    (MarkedTrimLabel (nativePositionMarkedUntrimmedDegree labels)
      (nativePositionMarkedUntrimmedDirections labels) (nativePositionMarkedUntrimmedTrim labels) ⊕
      C 1) ≃ NativePositionShellLabel labels (C := C) 1 where
  toFun
    | .inl ⟨.inl i, b⟩ => .carry i b
    | .inl ⟨.inr ⟨⟨r, p⟩, ⟨K, h⟩⟩, b⟩ => .wick r p K h b
    | .inr i => .contact i
  invFun
    | .carry i b => .inl ⟨.inl i, b⟩
    | .wick r p K h b => .inl ⟨.inr ⟨⟨r, p⟩, ⟨K, h⟩⟩, b⟩
    | .contact i => .inr i
  left_inv := by
    rintro (⟨(i | ⟨⟨r, p⟩, ⟨K, h⟩⟩), b⟩ | i) <;> rfl
  right_inv := by intro l; cases l <;> rfl

end shell

section shellRead

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
  (contacts : NativePositionWordLabels C)

/-- A carried one-source shell row is the Taylor trim of the untrimmed carried row. -/
theorem nativePositionShellRowsP_marked_carry (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (pc : ∀ m, C m → ℂ) (i : I 1)
    (b : (nativePositionCarryTrim labels i).Branch) :
    nativePositionShellRowsP labels contacts D g j U pc 1 (.carry i b) =
      (nativePositionMarkedUntrimmedTrim labels (.inl i)).measure nativePositionTrimGeometryP
        (nativePositionMarkedUntrimmedRows labels D g j U (.inl i)) b := by
  simp [nativePositionShellRowsP, nativePositionShellCoefficients, nativePositionMarkedUntrimmedTrim,
    nativePositionMarkedUntrimmedRows]
  rfl

/-- A Wick one-source shell row is the Taylor trim of the untrimmed Wick coefficient. -/
theorem nativePositionShellRowsP_marked_wick (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (pc : ∀ m, C m → ℂ) (r : ℕ)
    (p : NativePositionShellTuple I 1 r)
    (K : NativePositionRetainedSubset (fun v => labels.degree _ (p v))
      (fun v => labels.colors _ (p v))) (h : 0 < K.pairs)
    (b : (K.trim (fun v => labels.directions _ (p v)) (nativePositionSourceDegree_le 1)).Branch) :
    nativePositionShellRowsP labels contacts D g j U pc 1 (.wick r p K h b) =
      (nativePositionMarkedUntrimmedTrim labels (.inr ⟨⟨r, p⟩, ⟨K, h⟩⟩)).measure
        nativePositionTrimGeometryP
        (nativePositionMarkedUntrimmedRows labels D g j U (.inr ⟨⟨r, p⟩, ⟨K, h⟩⟩)) b := by
  simp [nativePositionShellRowsP, nativePositionShellCoefficients, nativePositionMarkedUntrimmedTrim,
    nativePositionMarkedUntrimmedRows, NativePositionRetainedSubset.trimmedCoefficient]
  rfl

/-- The plane label term of a carried one-source shell label is the label term of the trimmed
untrimmed carried row. -/
theorem planeLabelTerm_marked_carry (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (pc : ∀ m, C m → ℂ) (N : ℕ) (α : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) (i : I 1) (b : (nativePositionCarryTrim labels i).Branch) :
    planeLabelTerm D ((nativePositionShellWordLabels labels contacts).degree 1)
        ((nativePositionShellWordLabels labels contacts).colors 1)
        ((nativePositionShellWordLabels labels contacts).directions 1)
        (fun l => (nativePositionShellRowsP labels contacts D g j U pc 1 l).map
          (fermionRestrict ((nativePositionShellWordLabels labels contacts).degree 1 l) 1))
        N (.carry i b) α p =
      planeLabelTerm D
        (fun x : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (nativePositionMarkedUntrimmedTrim labels) => nativePositionMarkedUntrimmedDegree labels x.1)
        (fun x => nativePositionMarkedUntrimmedColors labels x.1)
        (markedTrimDirs (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels) (nativePositionMarkedUntrimmedTrim labels))
        (markedTrimRows (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (nativePositionMarkedUntrimmedRows labels D g j U)
          (nativePositionMarkedUntrimmedTrim labels)) N ⟨.inl i, b⟩ α p := by
  have hrow := nativePositionShellRowsP_marked_carry labels contacts D g j U pc i b
  unfold planeLabelTerm
  simp only [hrow]
  rfl

/-- The plane label term of a Wick one-source shell label is the label term of the trimmed
untrimmed Wick row. -/
theorem planeLabelTerm_marked_wick (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (pc : ∀ m, C m → ℂ) (N : ℕ) (α : Fin N → Fin 4)
    (p : Fin N → ℝ × ℝ) (r : ℕ) (q : NativePositionShellTuple I 1 r)
    (K : NativePositionRetainedSubset (fun v => labels.degree _ (q v))
      (fun v => labels.colors _ (q v))) (h : 0 < K.pairs)
    (b : (K.trim (fun v => labels.directions _ (q v)) (nativePositionSourceDegree_le 1)).Branch) :
    planeLabelTerm D ((nativePositionShellWordLabels labels contacts).degree 1)
        ((nativePositionShellWordLabels labels contacts).colors 1)
        ((nativePositionShellWordLabels labels contacts).directions 1)
        (fun l => (nativePositionShellRowsP labels contacts D g j U pc 1 l).map
          (fermionRestrict ((nativePositionShellWordLabels labels contacts).degree 1 l) 1))
        N (.wick r q K h b) α p =
      planeLabelTerm D
        (fun x : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (nativePositionMarkedUntrimmedTrim labels) => nativePositionMarkedUntrimmedDegree labels x.1)
        (fun x => nativePositionMarkedUntrimmedColors labels x.1)
        (markedTrimDirs (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels) (nativePositionMarkedUntrimmedTrim labels))
        (markedTrimRows (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (nativePositionMarkedUntrimmedRows labels D g j U)
          (nativePositionMarkedUntrimmedTrim labels)) N ⟨.inr ⟨⟨r, q⟩, ⟨K, h⟩⟩, b⟩ α p := by
  have hrow := nativePositionShellRowsP_marked_wick labels contacts D g j U pc r q K h b
  unfold planeLabelTerm
  simp only [hrow]
  rfl

/-- The plane label term of a contact one-source shell label vanishes when the prescribed
one-source contacts are zero. -/
theorem planeLabelTerm_marked_contact (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (pc : ∀ m, C m → ℂ) (hpc : ∀ i, pc 1 i = 0) (N : ℕ)
    (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ) (i : C 1) :
    planeLabelTerm D ((nativePositionShellWordLabels labels contacts).degree 1)
        ((nativePositionShellWordLabels labels contacts).colors 1)
        ((nativePositionShellWordLabels labels contacts).directions 1)
        (fun l => (nativePositionShellRowsP labels contacts D g j U pc 1 l).map
          (fermionRestrict ((nativePositionShellWordLabels labels contacts).degree 1 l) 1))
        N (.contact i) α p = 0 := by
  refine planeLabelTerm_of_zero D ((nativePositionShellWordLabels labels contacts).degree 1)
    ((nativePositionShellWordLabels labels contacts).colors 1)
    ((nativePositionShellWordLabels labels contacts).directions 1)
    (fun l => (nativePositionShellRowsP labels contacts D g j U pc 1 l).map
      (fermionRestrict ((nativePositionShellWordLabels labels contacts).degree 1 l) 1)) N
    (.contact i) ?_ α p
  change ((nativePositionContactAtoms contacts pc 1 i).map _) = 0
  simp only [nativePositionContactAtoms, hpc, VectorMeasure.dirac_zero]
  exact VectorMeasure.map_zero _

/-- **The plane label sum of the first one-source successor rows, from the untrimmed rows.**  The
plane label terms of the fermion restrictions of the one-source rows of `nativePositionShellRowsP`
(carry, Wick and contact labels, with the prescribed one-source contacts zero) sum to the plane
label sum `S` of the untrimmed carried and Wick rows minus the momentum independent constants
`markedTrimLoc` removed by the marked trim, at conserved momenta, from the flavour neutrality, the
first moments of the untrimmed rows and the summability of the trimmed label terms. -/
theorem packet7W4_markedShellRows_hasSum_of_untrimmed
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (U : NativePositionWords labels)
    (pc : ∀ m, C m → ℂ) (hpc : ∀ i, pc 1 i = 0)
    (N : ℕ) (α : Fin N → Fin 4) (p : Fin N → ℝ × ℝ)
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α p i = 0)
    (hneut : ∀ ℓ, PlaneFlavourNeutral D (nativePositionMarkedUntrimmedColors labels ℓ) ∨
      nativePositionMarkedUntrimmedRows labels D g j U ℓ = 0)
    (hmom : ∀ ℓ (l : Fin (nativePositionMarkedUntrimmedDegree labels ℓ)),
      Integrable (fun x : (Fin (nativePositionMarkedUntrimmedDegree labels ℓ) ⊕ Fin 1) → ℝ × ℝ =>
        ‖x (.inl l) - x (Sum.inr 0)‖)
        (nativePositionMarkedUntrimmedRows labels D g j U ℓ).variation)
    {S : ℂ}
    (hS : HasSum (fun ℓ => planeLabelTerm D (nativePositionMarkedUntrimmedDegree labels)
      (nativePositionMarkedUntrimmedColors labels) (nativePositionMarkedUntrimmedDirections labels)
      (markedPush (nativePositionMarkedUntrimmedDegree labels)
        (nativePositionMarkedUntrimmedRows labels D g j U)) N ℓ α p) S)
    (hsum : Summable (fun x : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree labels)
      (nativePositionMarkedUntrimmedDirections labels) (nativePositionMarkedUntrimmedTrim labels) =>
      planeLabelTerm D
        (fun x : MarkedTrimLabel (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (nativePositionMarkedUntrimmedTrim labels) => nativePositionMarkedUntrimmedDegree labels x.1)
        (fun x => nativePositionMarkedUntrimmedColors labels x.1)
        (markedTrimDirs (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels) (nativePositionMarkedUntrimmedTrim labels))
        (markedTrimRows (nativePositionMarkedUntrimmedDegree labels)
          (nativePositionMarkedUntrimmedDirections labels)
          (nativePositionMarkedUntrimmedRows labels D g j U)
          (nativePositionMarkedUntrimmedTrim labels)) N x α p)) :
    HasSum (fun l : NativePositionShellLabel labels (C := C) 1 =>
      planeLabelTerm D ((nativePositionShellWordLabels labels contacts).degree 1)
        ((nativePositionShellWordLabels labels contacts).colors 1)
        ((nativePositionShellWordLabels labels contacts).directions 1)
        (fun l => (nativePositionShellRowsP labels contacts D g j U pc 1 l).map
          (fermionRestrict ((nativePositionShellWordLabels labels contacts).degree 1 l) 1))
        N l α p)
      (S - ∑' ℓ, markedTrimLoc D (nativePositionMarkedUntrimmedDegree labels)
        (nativePositionMarkedUntrimmedColors labels) (nativePositionMarkedUntrimmedDirections labels)
        (nativePositionMarkedUntrimmedRows labels D g j U) (nativePositionMarkedUntrimmedTrim labels)
        N ℓ α) := by
  classical
  have hfin : ∀ ℓ, IsFiniteMeasure (nativePositionMarkedUntrimmedRows labels D g j U ℓ).variation :=
    fun _ => complexMeasure_isFiniteMeasure_variation _
  obtain ⟨-, hT⟩ := planeLabelTrim_hasSum_marked D (nativePositionMarkedUntrimmedDegree labels)
    (nativePositionMarkedUntrimmedColors labels) (nativePositionMarkedUntrimmedDirections labels)
    (nativePositionMarkedUntrimmedRows labels D g j U) (nativePositionMarkedUntrimmedTrim labels)
    N α p hcons hneut hmom hS hsum
  set e := nativePositionMarkedShellEquiv labels (C := C) with he
  have hinj : Function.Injective (fun y => e (Sum.inl y)) := e.injective.comp Sum.inl_injective
  refine (Function.Injective.hasSum_iff hinj ?_).mp ?_
  · intro x hx
    obtain ⟨y, rfl⟩ := e.surjective x
    rcases y with y | i
    · exact absurd ⟨y, rfl⟩ hx
    · exact planeLabelTerm_marked_contact labels contacts D g j U pc hpc N α p i
  · refine hT.congr_fun ?_
    intro x
    rcases x with ⟨(i | ⟨⟨r, q⟩, ⟨K, h⟩⟩), b⟩
    · exact planeLabelTerm_marked_carry labels contacts D g j U pc N α p i b
    · exact planeLabelTerm_marked_wick labels contacts D g j U pc N α p r q K h b

end shellRead

end TiltedIsing.Impl.Reference.Packet7R1
end
