-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeTaylorBranch
public import TiltedIsing.Impl.Reference.LabelledPretrim
import TiltedIsing.Impl.RG.ReferenceUVDensityPairing
import Mathlib.Tactic

/-! # Signed lattice reconstruction of connected coefficients -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

variable {I : Type*} [Fintype I]

/-- Reconstruct each occurrence on the same lattice. The integration of
the signed continuum coefficient precedes the absolute value of each
lattice coefficient. The same row map applies to Taylor branches. -/
@[expose] noncomputable def nativeJetReconstructRow
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) :
    VectorMeasure (I → ℝ × ℝ) ℂ :=
  nativeJetLatticeRowMeasure site id fun z =>
    ∫ᵛ x, (∏ i, P i (x i) (z i)) ∂[ContinuousLinearMap.mul ℝ ℂ; U]

private theorem reconstructRow_integral_enorm_le
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) (F : (I → ℝ × ℝ) → ℂ) :
    ‖∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U]‖ₑ ≤ ∫⁻ x, ‖F x‖ₑ ∂U.variation := by
  simpa only [ContinuousLinearMap.opENorm_mul, one_mul] using
    (VectorMeasure.enorm_integral_le_lintegral_enorm (μ := U)
      (B := ContinuousLinearMap.mul ℝ ℂ) (f := F))

private theorem reconstructRow_tsum_prod_le {A : Type*}
    (F : I → A → ℝ≥0∞) (B : I → ℝ≥0∞) (h : ∀ i, (∑' z, F i z) ≤ B i) :
    (∑' z : I → A, ∏ i, F i (z i)) ≤ ∏ i, B i := by
  classical
  let e := Fintype.equivFin I
  rw [← (Equiv.piCongrLeft' (fun _ : Fin (Fintype.card I) => A) e.symm).tsum_eq]
  have hprod := referencePlanar_tsum_pi_prod_le (Fintype.card I)
    (fun i => F (e.symm i)) (fun i => B (e.symm i)) (fun i => h (e.symm i))
  convert hprod using 1
  · apply tsum_congr
    intro z
    simpa [Equiv.piCongrLeft'] using e.prod_comp (fun i => F (e.symm i) (z i))
  · exact (e.symm.prod_comp B).symm

private theorem reconstructRow_test_integrable
    (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : I → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ‖P i x z‖ₑ) ≤ B i)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] (z : I → ℤ × ℤ) :
    U.Integrable (fun x => ∏ i, P i (x i) (z i)) := by
  classical
  apply Integrable.of_bound (Finset.measurable_prod _
    (fun i _ => (hP i (z i)).comp (measurable_pi_apply i))).aestronglyMeasurable
      (∏ i, (B i : ℝ))
  refine Filter.Eventually.of_forall fun x => ?_
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  have h := (ENNReal.le_tsum (f := fun z => ‖P i (x i) z‖ₑ) (z i)).trans (hrow i (x i))
  simpa using ENNReal.toReal_mono ENNReal.coe_ne_top h

private theorem reconstructRow_coefficient_weight_le [Nonempty I]
    (T κ r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ)
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : I → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • site z)) * ‖P i x z‖ₑ) ≤ B i)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) :
    let W (x : I → ℝ × ℝ) := referenceUV_torusSteinerWeight (r*T) κ (r • x)
    (∑' z : I → ℤ × ℤ, W (site ∘ z) *
        ‖∫ᵛ x, (∏ i, P i (x i) (z i)) ∂[ContinuousLinearMap.mul ℝ ℂ; U]‖ₑ) ≤
      (∏ i, (B i : ℝ≥0∞)) * ∫⁻ x, W x ∂U.variation := by
  classical
  intro W
  let F (x : I → ℝ × ℝ) (i : I) (z : ℤ × ℤ) :=
    ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x i) (r • site z)) *
      ‖P i (x i) z‖ₑ
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul r)
  have hF (i : I) (z : ℤ × ℤ) : Measurable (fun x => F x i z) := by
    have hE : Continuous (fun v : ℝ × ℝ =>
        referenceUV_steinerEdgeWeight κ (r • v) (r • site z)) := by
      unfold referenceUV_steinerEdgeWeight
      fun_prop
    exact (hE.measurable.comp (measurable_pi_apply i)).ennreal_ofReal.mul
      ((hP i z).comp (measurable_pi_apply i)).enorm
  have hglue (x : I → ℝ × ℝ) (z : I → ℤ × ℤ) :
      W (site ∘ z) * ‖∏ i, P i (x i) (z i)‖ₑ ≤ W x * ∏ i, F x i (z i) := by
    have h := nativeJetTorusSampling_glue (r*T) κ hκ 0 (r • x) (r • (site ∘ z))
    simp only [zero_add] at h
    rw [← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    refine (mul_le_mul' h le_rfl).trans_eq ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    simp only [W, F, Pi.smul_apply, Function.comp_apply, ofReal_norm]
  have hprod (x : I → ℝ × ℝ) :
      (∑' z : I → ℤ × ℤ, ∏ i, F x i (z i)) ≤ ∏ i, (B i : ℝ≥0∞) := by
    exact reconstructRow_tsum_prod_le (F x) (fun i => B i) (fun i => hrow i (x i))
  calc
    _ ≤ ∑' z : I → ℤ × ℤ, ∫⁻ x, W x * ∏ i, F x i (z i) ∂U.variation := by
      apply ENNReal.tsum_le_tsum
      intro z
      refine (mul_le_mul' le_rfl (reconstructRow_integral_enorm_le U _)).trans ?_
      rw [← lintegral_const_mul' _ _ (show W (site ∘ z) ≠ ⊤ from ENNReal.ofReal_ne_top)]
      exact lintegral_mono fun x => hglue x z
    _ = ∫⁻ x, ∑' z : I → ℤ × ℤ, W x * ∏ i, F x i (z i) ∂U.variation := by
      symm
      exact lintegral_tsum fun z => (hW.mul (Finset.measurable_prod _ fun i _ => hF i (z i))).aemeasurable
    _ ≤ ∫⁻ x, (∏ i, (B i : ℝ≥0∞)) * W x ∂U.variation := by
      refine lintegral_mono fun x => ?_
      rw [ENNReal.tsum_mul_left, mul_comm]
      exact mul_le_mul' (hprod x) le_rfl
    _ = _ := lintegral_const_mul _ hW

/-- The signed lattice reconstruction costs the product of the per-occurrence
bounds in the incoming spatial weight. Source and fermion occurrences
can use different reconstruction bounds. -/
theorem nativeJetReconstructRow_weight_le [Nonempty I]
    (T κ r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ)
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : I → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • site z)) * ‖P i x z‖ₑ) ≤ B i)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) :
    let W (x : I → ℝ × ℝ) := referenceUV_torusSteinerWeight (r*T) κ (r • x)
    (∫⁻ x, W x ∂(nativeJetReconstructRow site P U).variation) ≤
      (∏ i, (B i : ℝ≥0∞)) * ∫⁻ x, W x ∂U.variation := by
  intro W
  have hW : Measurable W := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul r)
  exact (nativeJetLatticeRowMeasure_weight_le site id _ W hW).trans
    (reconstructRow_coefficient_weight_le T κ r hκ site P hP B hrow U)

/-- Reconstruction is supported on the original lattice of occurrence tuples. -/
theorem nativeJetReconstructRow_apply_eq_zero_of_disjoint
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (E : Set (I → ℝ × ℝ)) (hE : MeasurableSet E)
    (hdisj : Disjoint E (range (fun z : I → ℤ × ℤ => site ∘ z))) :
    nativeJetReconstructRow site P U E = 0 :=
  nativeJetLatticeRowMeasure_apply_eq_zero_of_disjoint site id _ E hE hdisj

/-- A bounded test reproduced by the product of the one-occurrence
interpolators has the same signed sum on the reconstructed addresses. -/
theorem hasSum_nativeJetReconstructRow_of_test
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : I → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ‖P i x z‖ₑ) ≤ B i)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (F : (I → ℝ × ℝ) → ℂ) (C : ℝ≥0) (hF : ∀ y, ‖F y‖ₑ ≤ C)
    (hTest : ∀ x, HasSum
      (fun z : I → ℤ × ℤ => F (site ∘ z) * ∏ i, P i (x i) (z i)) (F x)) :
    HasSum (fun z : I → ℤ × ℤ => F (site ∘ z) *
      ∫ᵛ x, (∏ i, P i (x i) (z i)) ∂[ContinuousLinearMap.mul ℝ ℂ; U])
      (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) := by
  classical
  let g (z : I → ℤ × ℤ) (x : I → ℝ × ℝ) := ∏ i, P i (x i) (z i)
  have hg (z : I → ℤ × ℤ) : Measurable (g z) :=
    Finset.measurable_prod _ fun i _ => (hP i (z i)).comp (measurable_pi_apply i)
  have hprod (x : I → ℝ × ℝ) : (∑' z, ‖g z x‖ₑ) ≤ ∏ i, (B i : ℝ≥0∞) := by
    simp only [g, ← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
    simpa only [ofReal_norm] using
      reconstructRow_tsum_prod_le (fun i z => ‖P i (x i) z‖ₑ) (fun i => B i) (fun i => hrow i (x i))
  have htop : (∏ i, (B i : ℝ≥0∞)) ≠ ⊤ := by
    rw [← ENNReal.ofNNReal_finsetProd]
    exact ENNReal.coe_ne_top
  have hInt (z) : U.Integrable (g z) :=
    reconstructRow_test_integrable P hP B hrow U z
  let v (z : I → ℤ × ℤ) (x : I → ℝ × ℝ) := F (site ∘ z) * g z x
  have hv (z) : Measurable (v z) := (hg z).const_mul _
  have hV (x) : (∑' z, ‖v z x‖ₑ) ≤ (C : ℝ≥0∞) * ∏ i, (B i : ℝ≥0∞) := by
    refine le_trans ?_ (mul_le_mul' le_rfl (hprod x))
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun z => by
      rw [show v z x = F (site ∘ z) * g z x from rfl, enorm_mul]
      exact mul_le_mul' (hF _) le_rfl
  have hVtop : (C : ℝ≥0∞) * (∏ i, (B i : ℝ≥0∞)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top htop
  have hsum : ∑' z, ∫⁻ x, ‖v z x‖ₑ ∂U.variation ≠ ⊤ := by
    rw [← lintegral_tsum fun z => (hv z).enorm.aemeasurable]
    exact ((lintegral_mono hV).trans_lt (by
      rw [lintegral_const]
      exact ENNReal.mul_lt_top hVtop.lt_top (measure_lt_top _ _))).ne
  have hseries (z) : (∫ᵛ x, v z x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) =
      F (site ∘ z) * ∫ᵛ x, g z x ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
    exact referenceUV_pair_const_mul U (g z) (hInt z) _
  have hs : Summable (fun z => ∫ᵛ x, v z x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) :=
    Summable.of_enorm <| ne_top_of_le_ne_top hsum
      (ENNReal.tsum_le_tsum fun z => reconstructRow_integral_enorm_le U (v z))
  have heq := VectorMeasure.integral_tsum (μ := U) (B := ContinuousLinearMap.mul ℝ ℂ)
    (fun z => (hv z).aestronglyMeasurable) hsum
  change (∫ᵛ x, ∑' z, v z x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) = _ at heq
  have hfun : (fun x => ∑' z, v z x) = F := funext fun x => (hTest x).tsum_eq
  rw [hfun] at heq
  rw [heq]
  show HasSum (fun z => F (site ∘ z) * ∫ᵛ x, g z x ∂[ContinuousLinearMap.mul ℝ ℂ; U]) _
  rw [← funext hseries]
  exact hs.hasSum

/-- The reconstruction of bounded-arity rows uses one multiplicative
constant at the existing degree and spatial weights. -/
theorem nativeJetReconstructRow_mass_le_of_arity_bound {f m N : ℕ}
    [Nonempty (Fin f ⊕ Fin m)] (hf : f + m ≤ N)
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ)
    (dirs : Fin f → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ)
    (P : (Fin f ⊕ Fin m) → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : ℝ≥0) (hB : 1 ≤ B)
    (hrow : ∀ i x, (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • site z)) * ‖P i x z‖ₑ) ≤ B)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ s r dirs (nativeJetReconstructRow site P U) ≤
      (B : ℝ≥0∞)^N * nativeJetMass T κ ρ s r dirs U := by
  have hw := nativeJetReconstructRow_weight_le T κ r hκ site P hP (fun _ => B) hrow U
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hw
  have hb : (B : ℝ≥0∞)^(f+m) ≤ (B : ℝ≥0∞)^N :=
    pow_le_pow_right₀ (by exact_mod_cast hB) hf
  unfold nativeJetMass
  refine (mul_le_mul' le_rfl (hw.trans (mul_le_mul' hb le_rfl))).trans_eq ?_
  ac_rfl

/-- The reconstruction of bounded-arity rows uses one multiplicative
constant at the existing degree and spatial weights. -/
theorem nativeJetReconstructRow_trimMass_le_of_bound {f m : ℕ}
    [Nonempty (Fin f ⊕ Fin m)] (hf : f + m ≤ 4)
    (T κ ρ s r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ)
    (dirs : Fin f → List (Fin 2)) (site : ℤ × ℤ → ℝ × ℝ)
    (P : (Fin f ⊕ Fin m) → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : ℝ≥0) (hB : 1 ≤ B)
    (hrow : ∀ i x, (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • site z)) * ‖P i x z‖ₑ) ≤ B)
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    nativeJetMass T κ ρ s r dirs (nativeJetReconstructRow site P U) ≤
      (B : ℝ≥0∞)^4 * nativeJetMass T κ ρ s r dirs U :=
  nativeJetReconstructRow_mass_le_of_arity_bound hf T κ ρ s r hκ dirs site P hP B hB hrow U

/-- A reconstruction bound per retained fermion is absorbed in the
connected-order reserve together with field division and scale halving.
Only the source occurrences leave an exterior multiplier. -/
theorem nativeJetMass_pretrim_le_of_reconstruction {f m : ℕ} (hf : Even f)
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 ≤ ρ) (hR : 0 < R) (ζ : ℂ)
    (B S : ℝ≥0) (dirs : Fin f → List (Fin 2))
    (U V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hweight : (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂V.variation) ≤
      (B : ℝ≥0∞)^f * (S : ℝ≥0∞)^m *
        ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) :
    let a := (B : ℝ) * (ρ * Real.sqrt (‖ζ‖/2))
    nativeJetMass T κ ρ (R/2) R dirs (ζ^(f/2) • V) ≤
      (S : ℝ≥0∞)^m * ENNReal.ofReal (4/R^2) *
        (ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs + m)) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂U.variation) := by
  intro a
  rw [nativeJetMass_pretrim_fieldDivision hf T κ ρ R hρ hR ζ]
  have hr : (4/R^2) * (1/2)^(ordinaryJetOrder dirs + m) ≤ (4/R^2 : ℝ) :=
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal hr)
    (mul_le_mul' le_rfl hweight)).trans_eq ?_
  have ha :
        ENNReal.ofReal ((a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs + m)) =
          (B : ℝ≥0∞)^f * ENNReal.ofReal
            ((ρ * Real.sqrt (‖ζ‖/2))^f * (Real.sqrt R)^f * R^(ordinaryJetOrder dirs + m)) := by
      rw [show (a * Real.sqrt R)^f * R^(ordinaryJetOrder dirs + m) =
          (B : ℝ)^f * ((ρ * Real.sqrt (‖ζ‖/2))^f * (Real.sqrt R)^f *
            R^(ordinaryJetOrder dirs + m)) by dsimp [a]; simp only [mul_pow]; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow B.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
  rw [ha]
  ac_rfl

/-- Reconstruct aligned differences before taking variation at repeated
addresses. The spatial mass bound applies to the signed difference itself. -/
theorem nativeJetReconstructRow_sub_of_weightedMass [Nonempty I]
    (T κ r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ)
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : I → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ
      (r • x) (r • site z)) * ‖P i x z‖ₑ) ≤ B i)
    (U V : VectorMeasure (I → ℝ × ℝ) ℂ)
    [IsFiniteMeasure U.variation] [IsFiniteMeasure V.variation]
    (hU : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂U.variation) < ⊤)
    (hV : (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂V.variation) < ⊤) :
    nativeJetReconstructRow site P U - nativeJetReconstructRow site P V =
      nativeJetReconstructRow site P (U - V) := by
  classical
  let W (x : I → ℝ × ℝ) := referenceUV_torusSteinerWeight (r*T) κ (r • x)
  let c (ν : VectorMeasure (I → ℝ × ℝ) ℂ) (z : I → ℤ × ℤ) :=
    ∫ᵛ x, (∏ i, P i (x i) (z i)) ∂[ContinuousLinearMap.mul ℝ ℂ; ν]
  have hrow' (i : I) (x : ℝ × ℝ) : (∑' z, ‖P i x z‖ₑ) ≤ B i := by
    refine le_trans (ENNReal.tsum_le_tsum (g := fun z =>
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (r • x) (r • site z)) * ‖P i x z‖ₑ) ?_) (hrow i x)
    intro z
    refine (one_mul _).symm.le.trans (mul_le_mul' ?_ le_rfl)
    exact ENNReal.one_le_ofReal.mpr (by
      unfold referenceUV_steinerEdgeWeight
      refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ ?_) (Real.one_le_exp ?_)
      · exact le_add_of_nonneg_right dist_nonneg
      · positivity)
  have hc (ν : VectorMeasure (I → ℝ × ℝ) ℂ) (hν : (∫⁻ x, W x ∂ν.variation) < ⊤) :
      Integrable (c ν) Measure.count := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_count]
    have hw := reconstructRow_coefficient_weight_le T κ r hκ site P hP B hrow ν
    refine (ENNReal.tsum_le_tsum (g := fun z => W (site ∘ z) * ‖c ν z‖ₑ) ?_).trans_lt
      (hw.trans_lt (ENNReal.mul_lt_top ?_ hν))
    · intro z
      exact (one_mul _).symm.le.trans (mul_le_mul'
        (referenceUV_torusSteinerWeight_one_le (r*T) κ hκ _) le_rfl)
    · rw [← ENNReal.ofNNReal_finsetProd]
      exact ENNReal.coe_lt_top
  have hsub : c (U - V) = c U - c V := by
    funext z
    exact VectorMeasure.integral_sub_vectorMeasure
      (reconstructRow_test_integrable P hP B hrow' U z)
      (reconstructRow_test_integrable P hP B hrow' V z)
  change nativeJetLatticeRowMeasure site id (c U) - nativeJetLatticeRowMeasure site id (c V) =
    nativeJetLatticeRowMeasure site id (c (U - V))
  rw [hsub, nativeJetLatticeRowMeasure_sub _ _ _ _ (hc U hU) (hc V hV)]

/-- With a strict reserve after the sampler and field division, the
connected-order constraint is satisfied at one degree weight for all rows. -/
theorem exists_nativeJetConnected_degree_of_reconstruction
    {B Γ b : ℝ} (hB : 0 ≤ B)
    (hgap : B * Real.sqrt (b/2) < 1) :
    ∃ ρ > (0 : ℝ), ∀ ζ : ℂ, ‖ζ‖ ≤ b →
      B * (ρ * Real.sqrt (‖ζ‖/2)) + 4 * Real.sqrt Γ ≤ ρ := by
  let q := B * Real.sqrt (b/2)
  have hq : 0 < 1-q := sub_pos.mpr hgap
  let ρ := (4 * Real.sqrt Γ + 1) / (1-q)
  refine ⟨ρ, div_pos (by positivity) hq, fun ζ hζ => ?_⟩
  have hr : 0 ≤ ρ := div_nonneg (by positivity) hq.le
  have hle : B * (ρ * Real.sqrt (‖ζ‖/2)) ≤ q * ρ := by
    dsimp only [q]
    calc
      _ ≤ B * (ρ * Real.sqrt (b/2)) := by gcongr
      _ = _ := by ring
  have hρ : ρ * (1-q) = 4 * Real.sqrt Γ + 1 := div_mul_cancel₀ _ hq.ne'
  linarith only [hle, hρ, show ρ * (1-q) = ρ - q*ρ by ring]

/-- The same fixed degree and spatial weights apply to the connected
series once the retained rows have been reconstructed within the
connected-order reserve. The overall factor counts only source slots. -/
theorem nativeJetMass_pretrim_family_le_of_reconstruction
    {K : Type*} {m : ℕ} (f : K → ℕ) (hf : ∀ k, Even (f k))
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 ≤ ρ) (hR : 0 < R) (ζ : ℂ)
    (B S : ℝ≥0) (dirs : ∀ k, Fin (f k) → List (Fin 2))
    (U V : ∀ k, VectorMeasure ((Fin (f k) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hweight : ∀ k,
      (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(V k).variation) ≤
        (B : ℝ≥0∞)^(f k) * (S : ℝ≥0∞)^m *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation)
    (D : ℝ≥0∞) :
    let a := (B : ℝ) * (ρ * Real.sqrt (‖ζ‖/2))
    (∑' k, ENNReal.ofReal ((a * Real.sqrt R)^(f k) * R^(ordinaryJetOrder (dirs k)+m)) *
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(U k).variation) ≤
        ENNReal.ofReal (R^2) * D →
    (∑' k, nativeJetMass T κ ρ (R/2) R (dirs k) (ζ^(f k/2) • V k)) ≤
      4 * (S : ℝ≥0∞)^m * D := by
  intro a h
  have hscale : ENNReal.ofReal (4/R^2) * ENNReal.ofReal (R^2) = 4 := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ (pow_ne_zero _ hR.ne')]
    norm_num
  refine (ENNReal.tsum_le_tsum fun k => nativeJetMass_pretrim_le_of_reconstruction (hf k)
    T κ ρ R hρ hR ζ B S (dirs k) (U k) (V k) (hweight k)).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine (mul_le_mul' le_rfl h).trans_eq ?_
  calc
    _ = (S : ℝ≥0∞)^m * (ENNReal.ofReal (4/R^2) * ENNReal.ofReal (R^2)) * D := by ac_rfl
    _ = _ := by rw [hscale, mul_comm 4]

/-- The signed address sum is the vector-measure readout of the lattice
row, including when several addresses have the same chart positions. -/
theorem nativeJetReconstructRow_pair_of_test
    (site : ℤ × ℤ → ℝ × ℝ) (P : I → (ℝ × ℝ) → ℤ × ℤ → ℂ)
    (hP : ∀ i z, Measurable (fun x => P i x z)) (B : I → ℝ≥0)
    (hrow : ∀ i x, (∑' z, ‖P i x z‖ₑ) ≤ B i)
    (U : VectorMeasure (I → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (F : (I → ℝ × ℝ) → ℂ) (hF : Measurable F) (C : ℝ≥0) (hC : ∀ y, ‖F y‖ₑ ≤ C)
    (hTest : ∀ x, HasSum
      (fun z : I → ℤ × ℤ => F (site ∘ z) * ∏ i, P i (x i) (z i)) (F x)) :
    (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; nativeJetReconstructRow site P U]) =
      ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  let g (z : I → ℤ × ℤ) (x : I → ℝ × ℝ) := ∏ i, P i (x i) (z i)
  let c (z : I → ℤ × ℤ) := ∫ᵛ x, g z x ∂[ContinuousLinearMap.mul ℝ ℂ; U]
  let e (z : I → ℤ × ℤ) := site ∘ z
  have he : Measurable e := measurable_of_countable _
  have hg (z : I → ℤ × ℤ) : Measurable (g z) :=
    Finset.measurable_prod _ fun i _ => (hP i (z i)).comp (measurable_pi_apply i)
  have hc : Integrable c Measure.count := by
    refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_count]
    refine (ENNReal.tsum_le_tsum (fun z => reconstructRow_integral_enorm_le U (g z))).trans_lt ?_
    rw [← lintegral_tsum fun z => (hg z).enorm.aemeasurable]
    refine (lintegral_mono (g := fun _ => ∏ i, (B i : ℝ≥0∞)) fun x => ?_).trans_lt ?_
    · simp only [g, ← ofReal_norm, norm_prod,
        ENNReal.ofReal_prod_of_nonneg (fun _ _ => norm_nonneg _)]
      simpa only [ofReal_norm] using
        reconstructRow_tsum_prod_le (fun i z => ‖P i (x i) z‖ₑ) (fun i => B i) (fun i => hrow i (x i))
    · rw [lintegral_const, ← ENNReal.ofNNReal_finsetProd]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)
  have hCb (x) : ‖F x‖ ≤ (C : ℝ) :=
    by simpa using ENNReal.toReal_mono ENNReal.coe_ne_top (hC x)
  let ν := Measure.count.withDensityᵥ c
  have : IsFiniteMeasure ν.variation := by
    unfold ν
    rw [Measure.variation_withDensityᵥ hc]
    exact ⟨by
      simpa [MeasureTheory.withDensity_apply] using
        (show (∫⁻ z, ‖c z‖ₑ ∂Measure.count) < ⊤ from hc.2)⟩
  have hF' := (hF.comp he).aestronglyMeasurable (μ := ν.variation)
  have hInt : ν.Integrable (F ∘ e) :=
    Integrable.of_bound hF' (C : ℝ) (Filter.Eventually.of_forall fun z => hCb (e z))
  have hcount : Integrable (fun z => F (e z) * c z) Measure.count :=
    hc.bdd_mul (c := (C : ℝ)) (hF.comp he).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => hCb (e z))
  change (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; ν.map e]) = _
  rw [VectorMeasure.integral_map he hF.aestronglyMeasurable hInt]
  change (∫ᵛ z, (F ∘ e) z ∂[ContinuousLinearMap.mul ℝ ℂ; Measure.count.withDensityᵥ c]) = _
  rw [referenceUV_pair_withDensityᵥ _ _ hc _ (hF.comp he) (C : ℝ) (fun z => hCb (e z))]
  change (∫ z, F (e z) * c z ∂Measure.count) = _
  rw [integral_countable hcount]
  simpa only [MeasureTheory.count_real_singleton, one_smul, Function.comp_apply, e, c, g] using
    (hasSum_nativeJetReconstructRow_of_test site P hP B hrow U F C hC hTest).tsum_eq

end TiltedIsing.Impl.Reference.Packet7R1
