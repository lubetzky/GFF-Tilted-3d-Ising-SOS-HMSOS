-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LatticeComparisonNorm
import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
import TiltedIsing.Impl.Reference.LabelledPretrim
import TiltedIsing.Impl.Reference.LabelledUnaryReserve
import Mathlib.Tactic

/-! # Signed contraction of retained lattice occurrences -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Multiply a signed coefficient by a contraction density and keep the
indicated field occurrences and every source occurrence. The source
slots can be carried unchanged through a density computed on the fields. -/
@[expose] noncomputable def nativeJetRetainedContraction {f k m : ℕ}
    (keep : Fin k → Fin f)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) :
    VectorMeasure ((Fin k ⊕ Fin m) → ℝ × ℝ) ℂ :=
  (μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
    (fun x => x ∘ Sum.map keep id)

/-- The same projection and density act on the signed difference of the
two inputs. The subtraction is performed before computing variation. -/
theorem nativeJetRetainedContraction_sub {f k m : ℕ} (keep : Fin k → Fin f)
    (μ ν : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) (hμ : μ.Integrable D) (hν : ν.Integrable D) :
    nativeJetRetainedContraction keep (μ-ν) D =
      nativeJetRetainedContraction keep μ D - nativeJetRetainedContraction keep ν D := by
  have hp : Measurable (fun x : (Fin f ⊕ Fin m) → ℝ × ℝ => x ∘ Sum.map keep id) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  apply VectorMeasure.ext
  intro S hS
  unfold nativeJetRetainedContraction
  rw [sub_apply, VectorMeasure.map_apply _ hp hS, VectorMeasure.map_apply _ hp hS,
    VectorMeasure.map_apply _ hp hS, VectorMeasure.withDensity_apply (hμ.sub_vectorMeasure hν),
    VectorMeasure.withDensity_apply hμ, VectorMeasure.withDensity_apply hν,
    VectorMeasure.restrict_sub, VectorMeasure.integral_sub_vectorMeasure hμ.restrict hν.restrict]

/-- Keeping a source slot in a unary contraction does not cost a
spatial or volume factor. Projection keeps repeated addresses as
signed contact mass. This estimate uses the incoming spatial radius. -/
theorem nativeJetRetainedContraction_weighted_le {f k m : ℕ}
    [Nonempty (Fin f ⊕ Fin m)] [Nonempty (Fin k ⊕ Fin m)]
    (T κ r : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ)
    (keep : Fin k → Fin f)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) (hD : μ.Integrable D)
    (B : ℝ≥0∞) (hB : ∀ᵐ x ∂μ.variation, ‖D x‖ₑ ≤ B) :
    (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x)
      ∂(nativeJetRetainedContraction keep μ D).variation) ≤
      B * ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
  classical
  let π (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ Sum.map keep id
  let W₁ (x : (Fin f ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (r*T) κ (r • x)
  let W₂ (x : (Fin k ⊕ Fin m) → ℝ × ℝ) :=
    referenceUV_torusSteinerWeight (r*T) κ (r • x)
  let ν := μ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply _
  have hW₂ : Measurable W₂ := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul r)
  have hW₁ : Measurable W₁ := (referenceUV_torusSteinerWeight_measurable (r*T) κ).comp
    (Measurable.of_eval fun i => (measurable_pi_apply i).const_smul r)
  have hweight (x) : W₂ (π x) ≤ W₁ x := by
    unfold W₂ W₁ referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
    apply ENNReal.ofReal_le_ofReal
    apply referenceUV_steinerWeight_mono κ hκ (Finset.univ_nonempty.image _)
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨Sum.map keep id i, Finset.mem_univ _, rfl⟩
  change (∫⁻ x, W₂ x ∂(ν.map π).variation) ≤ B * ∫⁻ x, W₁ x ∂μ.variation
  let mulCLM := ContinuousLinearMap.mul ℝ ℂ
  have hν : ν.variation = μ.variation.withDensity (fun x => ‖D x‖ₑ) := by
    change (μ.withDensity D mulCLM).variation = _
    have hmul (u v : ℂ) : ‖mulCLM u v‖₊ = ‖u‖₊ * ‖v‖₊ := by simp [mulCLM, nnnorm_mul]
    rw [VectorMeasure.variation_withDensity hD hmul, VectorMeasure.variation_transpose_eq _ _ hmul]
  calc
    _ ≤ ∫⁻ x, W₂ x ∂(ν.variation.map π) :=
      lintegral_mono' VectorMeasure.variation_map_le le_rfl
    _ = ∫⁻ x, W₂ (π x) ∂ν.variation := lintegral_map hW₂ hπ
    _ = ∫⁻ x, ‖D x‖ₑ * W₂ (π x) ∂μ.variation := by
      rw [hν]
      exact lintegral_withDensity_eq_lintegral_mul₀ hD.aestronglyMeasurable.enorm
        (hW₂.comp hπ).aemeasurable
    _ ≤ ∫⁻ x, B * W₁ x ∂μ.variation := by
      apply lintegral_mono_ae
      filter_upwards [hB] with x hx
      exact mul_le_mul' hx (hweight x)
    _ = _ := lintegral_const_mul B hW₁

/-- The retained projection preserves lattice support. In particular,
the source position remains at the same lattice address. -/
theorem nativeJetRetainedContraction_lattice_support {f k m : ℕ}
    (keep : Fin k → Fin f) (site : ℤ × ℤ → ℝ × ℝ)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) (hD : μ.Integrable D)
    (hμ : ∀ E, MeasurableSet E →
      Disjoint E (range (fun z : (Fin f ⊕ Fin m) → ℤ × ℤ => site ∘ z)) → μ E = 0)
    (E : Set ((Fin k ⊕ Fin m) → ℝ × ℝ)) (hE : MeasurableSet E)
    (hdisj : Disjoint E (range (fun z : (Fin k ⊕ Fin m) → ℤ × ℤ => site ∘ z))) :
    nativeJetRetainedContraction keep μ D E = 0 := by
  let π (x : (Fin f ⊕ Fin m) → ℝ × ℝ) := x ∘ Sum.map keep id
  have hp : Measurable π := Measurable.of_eval fun i => measurable_pi_apply _
  have hs : MeasurableSet (π ⁻¹' E) := hp hE
  have hpre : Disjoint (π ⁻¹' E)
      (range (fun z : (Fin f ⊕ Fin m) → ℤ × ℤ => site ∘ z)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hx ⟨z, rfl⟩
    exact Set.disjoint_left.mp hdisj hx ⟨z ∘ Sum.map keep id, rfl⟩
  have hzero : μ.variation (π ⁻¹' E) = 0 :=
    (VectorMeasure.variation_apply_eq_zero hs).mpr fun F hF hFm =>
      hμ F hFm (hpre.mono_left hF)
  unfold nativeJetRetainedContraction
  rw [VectorMeasure.map_apply _ hp hE, VectorMeasure.withDensity_apply hD]
  exact VectorMeasure.setIntegral_of_variation_apply_eq_zero _ hzero

/-- The normalized subset bound follows from the pointwise signed
contraction density estimate. A contracted pair restores one power of
the shell radius, and each contracted derivative restores its own
power. Retaining the source slots leaves this calculation unchanged. -/
theorem nativeJetRetainedContraction_subset_le {f k m q t : ℕ}
    [Nonempty (Fin f ⊕ Fin m)] [Nonempty (Fin k ⊕ Fin m)]
    (T κ r a B : ℝ) [Fact (0 < r*T)] (hκ : 0 ≤ κ) (hr : 0 < r)
    (ha : 0 ≤ a) (hB₀ : 0 ≤ B) (keep : Fin k → Fin f)
    (dirs : Fin f → List (Fin 2)) (d : Fin k → List (Fin 2))
    (hf : k + 2*q = f) (ht : ordinaryJetOrder d + t = ordinaryJetOrder dirs)
    (μ : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (D : ((Fin f ⊕ Fin m) → ℝ × ℝ) → ℂ) (hD : μ.Integrable D)
    (hB : ∀ᵐ x ∂μ.variation, ‖D x‖ₑ ≤ ENNReal.ofReal (B * r^(q+t))) :
    ENNReal.ofReal ((a*Real.sqrt r)^k * r^(ordinaryJetOrder d+m)) *
      (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x)
        ∂(nativeJetRetainedContraction keep μ D).variation) ≤
      ENNReal.ofReal ((Real.sqrt r)^f * r^(ordinaryJetOrder dirs+m)) *
        ENNReal.ofReal (a^k * B) *
          ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (r • x) ∂μ.variation := by
  have hroot : (Real.sqrt r)^f = (Real.sqrt r)^k * r^q := by
    rw [← hf, pow_add, pow_mul (Real.sqrt r) 2 q, Real.sq_sqrt hr.le]
  have hpower : (a*Real.sqrt r)^k * r^(ordinaryJetOrder d+m) * (B*r^(q+t)) =
      ((Real.sqrt r)^f * r^(ordinaryJetOrder dirs+m)) * (a^k*B) := by
    rw [hroot,
      ← ht, pow_add r (ordinaryJetOrder d) m, pow_add r q t, pow_add r (ordinaryJetOrder d + t) m,
      pow_add r (ordinaryJetOrder d) t, mul_pow]
    ring
  refine (mul_le_mul' le_rfl (nativeJetRetainedContraction_weighted_le T κ r hκ keep μ D hD _ hB)).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hpower]

/-- The scalar subset reserve applies with any number of retained source
slots. Each subset must supply its signed, weighted contraction estimate
in incoming units. After field division the source slots spend only
their engineering gain. -/
theorem nativeJetUnary_pretrim_sum_le_of_subsetBounds {m : ℕ}
    (f : ℕ) (hf : Even f) (T κ ρ r Γ : ℝ) [Fact (0 < r*T)]
    (hr : 0 < r) (hρ : 0 < ρ) (hΓ : 0 ≤ Γ) (ζ : ℂ)
    (hReserve : ρ * Real.sqrt (‖ζ‖/2) + ρ/4 ≤ ρ) (hGram : Γ ≤ (ρ/4)^2)
    (dirs : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) :
    let S := {K : Finset (Fin f) // K.card < f ∧ Even K.card}
    ∀ (d : ∀ K : S, Fin K.val.card → List (Fin 2))
      (V : ∀ K : S, VectorMeasure ((Fin K.val.card ⊕ Fin m) → ℝ × ℝ) ℂ),
    let a := ρ * Real.sqrt (‖ζ‖/2)
    let Win := ∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂U.variation
    let F := ENNReal.ofReal ((Real.sqrt r)^f * r^(ordinaryJetOrder dirs+m))
    (∀ K,
      ENNReal.ofReal ((a*Real.sqrt r)^K.val.card * r^(ordinaryJetOrder (d K)+m)) *
        (∫⁻ x, referenceUV_torusSteinerWeight (r*T) κ (fun i => r • x i) ∂(V K).variation) ≤
      (Win * F) * (ENNReal.ofReal (a^K.val.card) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun _ : Fin 1 => f-K.val.card)) : ℝ≥0∞) *
          ENNReal.ofReal (Γ^((f-K.val.card)/2))))) →
    (∑ K, nativeJetMass T κ ρ (r/2) r (d K) (ζ^(K.val.card/2) • V K)) ≤
      ENNReal.ofReal (64*Γ/ρ^2) * nativeJetMass T κ ρ r r dirs U := by
  classical
  intro S d V a Win F hK
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let cost (K : S) := ENNReal.ofReal (a^K.val.card) *
    ((Nat.card (JetKernelOneStepAssignedWickTrees
      (fun _ : Fin 1 => f-K.val.card)) : ℝ≥0∞) *
        ENNReal.ofReal (Γ^((f-K.val.card)/2)))
  have hsum (K : S) :
      nativeJetMass T κ ρ (r/2) r (d K) (ζ^(K.val.card/2) • V K) ≤
        ENNReal.ofReal (4/r^2) * ((Win * F) * cost K) := by
    rw [nativeJetMass_pretrim_fieldDivision K.property.2 T κ ρ r hρ.le hr ζ]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) ?_
    · exact mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by norm_num) (by norm_num))
    · simpa only [a, mul_pow, Pi.smul_apply, smul_eq_mul, mul_assoc, cost] using hK K
  calc
    _ ≤ ∑ K, ENNReal.ofReal (4/r^2) * ((Win * F) * cost K) :=
      Finset.sum_le_sum fun K _ => hsum K
    _ = ENNReal.ofReal (4/r^2) * ((Win * F) * ∑ K, cost K) := by
      rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ ENNReal.ofReal (4/r^2) * ((Win * F) * ENNReal.ofReal ((16*Γ/ρ^2)*ρ^f)) :=
      mul_le_mul' le_rfl (mul_le_mul' le_rfl
        (labelledUnary_contractedSubsetReserve f hf a ρ Γ hρ ha hΓ hReserve hGram))
    _ = _ := by
      let p := (Real.sqrt r)^f * r^(ordinaryJetOrder dirs+m)
      unfold nativeJetMass
      rw [mul_assoc (ρ^f)]
      change ENNReal.ofReal (4/r^2) *
        ((Win * ENNReal.ofReal p) * ENNReal.ofReal ((16*Γ/ρ^2)*ρ^f)) =
          ENNReal.ofReal (64*Γ/ρ^2) * (ENNReal.ofReal (ρ^f*p/r^2) * Win)
      calc
        _ = (ENNReal.ofReal (4/r^2) *
            (ENNReal.ofReal p * ENNReal.ofReal ((16*Γ/ρ^2)*ρ^f))) * Win := by ac_rfl
        _ = (ENNReal.ofReal (64*Γ/ρ^2) * ENNReal.ofReal (ρ^f*p/r^2)) * Win := by
          rw [← ENNReal.ofReal_mul (show 0 ≤ p by dsimp [p]; positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
        _ = _ := by rw [mul_assoc]

end TiltedIsing.Impl.Reference.Packet7R1
