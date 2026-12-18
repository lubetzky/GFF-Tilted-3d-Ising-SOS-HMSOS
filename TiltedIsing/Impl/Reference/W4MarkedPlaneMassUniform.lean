-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W1SelectedPhysical
public import TiltedIsing.Impl.Reference.W4UniformChartBounds
public import TiltedIsing.Impl.Reference.MarkedUVPositionDegreeMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksDiscEnvelope
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import TiltedIsing.Impl.RG.ReferencePlanarUniformComparison
import Mathlib.Tactic

/-! # Finite sector-one plane mass of the calibrated marked UV seed, uniformly in the chart

The degree-priced joint plane mass of the source-pinned marked UV orders is made uniform over all
charts whose Gaussian width lies in a given compact set of positive lengths, and then over the charts
of one member. Consequently the sector-one rows `selectedMarkedUVPositionSeed` of the combined
physical base have finite plane mass at every degree weight `ρ ≥ 1` and every small enough spatial
exponent, on a coupling disc chosen before the chart. -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51 GMT20Parameters TwoBlock

/-- The degree-priced joint plane mass of the source-pinned marked UV orders, uniformly over the
charts whose Gaussian width lies in a compact set of positive lengths. -/
theorem markedUVOrders_jointPlaneMass_degreePriced_uniform
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K ⊆ Ioi 0) (w : ℤˣ) (a : ℝ) (ha : 1 ≤ a) :
    ∃ κ d C : ℝ, 0 < κ ∧ 0 < d ∧ 0 < C ∧
      ∀ G : AdaptedInfraredCutoffData, packet7InitialRadius G / 2 ∈ K → ∀ u : ℂ, ‖u‖ ≤ d →
        (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
          ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
                (markedUVOrders G w f hf.1 β (r+1)).variation
          else 0) ≤ ENNReal.ofReal (C * ‖u‖) := by
  obtain ⟨κ₀, d, C, hκ₀, hd, hC, hMass⟩ :=
    nativeC3SourcePinnedMass_positive_on_compact K hK hKpos a (by linarith)
  let κ := κ₀
  refine ⟨κ, d, C, hκ₀, hd, hC, ?_⟩
  intro G hG u hu
  let s := packet7InitialRadius G / 2
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let T (k : ℕ) := referencePlanar_side k
  letI instTpos (k : ℕ) : Fact (0 < T k) := by
    refine ⟨?_⟩
    simpa [T] using referencePlanar_side_pos k
  let FiniteMass (k r f : ℕ) : ℝ≥0∞ :=
    nativeC3SourcePinnedMass (T k) s (referencePlanar_side_pos k)
      (packet7C3PositionScale_pos G) top k κ a (r+1) f
  have hFiniteMass_condition (k r f : ℕ) :
      (if hf : 2 ≤ f ∧ Even f then FiniteMass k r f else 0) = FiniteMass k r f := by
    by_cases hf : 2 ≤ f ∧ Even f <;>
      simp [hf, FiniteMass, nativeC3SourcePinnedMass]
  have hplane (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
      (∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
        (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => ∫⁻ x, nativeUVWeight κ
          (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1)
              (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop := by
    have hlim := markedUVPositionSeed_finitePeriodCoordinate_tendsto
      G w f hf.1 β r
    letI : Nonempty (Fin f ⊕ Fin 1) := ⟨Sum.inr 0⟩
    have h := nativeUVC3_planeSteinerMass_le_liminf (κ/2)
      (by positivity) (fun k => nativeUVC3TopCoefficient (T k) s
        (referencePlanar_side_pos k) (packet7C3PositionScale_pos G) top 0 k
        (r+1) (fun _ : Fin 1 => decide (w = 1)) β (.inr 0))
      (markedUVOrders G w f hf.1 β (r+1)) hlim
    simpa only [T, mul_div_cancel₀ κ (by norm_num : (2 : ℝ) ≠ 0)] using h
  have hrow (r f : ℕ) (hf : 2 ≤ f ∧ Even f) (β : Fin f → Bool × Bool) :
      (∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
        (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => FiniteMass k r f) atTop := by
    refine le_trans (hplane r f hf β) ?_
    refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    dsimp only [FiniteMass]
    rw [nativeC3SourcePinnedMass, if_pos hf]
    let χ : Fin 1 → Bool := fun _ => decide (w = 1)
    have hpricef : 1 ≤ ENNReal.ofReal (a^f) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (one_le_pow₀ ha)
    calc
      _ ≤ ∑ α : Fin f → Bool × Bool,
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1) χ α (.inr 0)).variation :=
        Finset.single_le_sum (f := fun α : Fin f → Bool × Bool =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1) χ α (.inr 0)).variation)
          (fun _ _ => zero_le) (Finset.mem_univ β)
      _ ≤ ∑ χ' : Fin 1 → Bool, ∑ α : Fin f → Bool × Bool,
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1) χ' α (.inr 0)).variation :=
        Finset.single_le_sum (f := fun χ' : Fin 1 → Bool =>
          ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
              (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                (packet7C3PositionScale_pos G) top 0 k (r+1) χ' α (.inr 0)).variation)
          (fun χ' _ => Finset.sum_nonneg fun _ _ => zero_le)
          (Finset.mem_univ χ)
      _ ≤ ENNReal.ofReal (a^f) *
          (∑ χ' : Fin 1 → Bool, ∑ α : Fin f → Bool × Bool,
            ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
              (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                (packet7C3PositionScale_pos G) top 0 k (r+1) χ' α (.inr 0)).variation) :=
        le_mul_of_one_le_left' hpricef
  have hsumRow (r f : ℕ) (hf : 2 ≤ f ∧ Even f) :
      (∑ β : Fin f → Bool × Bool,
        ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
          (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => Finset.univ.sum fun β : Fin f → Bool × Bool =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1)
              (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop := by
    calc
      _ ≤ ∑ β : Fin f → Bool × Bool, liminf (fun k =>
          ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
            (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
              (packet7C3PositionScale_pos G) top 0 k (r+1)
              (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop := by
        exact Finset.sum_le_sum fun β _ => hplane r f hf β
      _ ≤ _ := referencePlanar_fintypeSum_liminf_le _
  have hterm (r f : ℕ) (hf : 2 ≤ f ∧ Even f) :
      ENNReal.ofReal (‖u‖^(r+1)) *
        (ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
            (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
      liminf (fun k => ENNReal.ofReal (‖u‖^(r+1)) * FiniteMass k r f) atTop := by
    rw [ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    refine mul_le_mul' le_rfl ?_
    have hpricedRow : ENNReal.ofReal (a^f) *
        (∑ β : Fin f → Bool × Bool,
          ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
            (markedUVOrders G w f hf.1 β (r+1)).variation) ≤
        liminf (fun k => FiniteMass k r f) atTop := by
      calc
        _ ≤ ENNReal.ofReal (a^f) * liminf (fun k =>
            Finset.univ.sum fun β : Fin f → Bool × Bool =>
              ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
                (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                  (packet7C3PositionScale_pos G) top 0 k (r+1)
                  (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation) atTop :=
          mul_le_mul' le_rfl (hsumRow r f hf)
        _ = liminf (fun k => ENNReal.ofReal (a^f) *
            (Finset.univ.sum fun β : Fin f → Bool × Bool =>
              ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
                (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                  (packet7C3PositionScale_pos G) top 0 k (r+1)
                  (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)).variation)) atTop :=
            (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
        _ ≤ liminf (fun k => FiniteMass k r f) atTop := by
          refine liminf_le_liminf (Eventually.of_forall fun k => ?_)
            (by isBoundedDefault) (by isBoundedDefault)
          dsimp only [FiniteMass]
          rw [nativeC3SourcePinnedMass, if_pos hf]
          exact mul_le_mul' le_rfl (Finset.single_le_sum
            (f := fun χ' : Fin 1 → Bool => ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus (T k) ∘ x) ∂
                (nativeUVC3TopCoefficient (T k) s (referencePlanar_side_pos k)
                  (packet7C3PositionScale_pos G) top 0 k (r+1) χ' β (.inr 0)).variation)
            (fun χ' _ => Finset.sum_nonneg fun _ _ => zero_le)
            (Finset.mem_univ (fun _ : Fin 1 => decide (w = 1))))
    exact hpricedRow
  have hbound : ∀ k, (∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
        ∑' f : ℕ, FiniteMass k r f) ≤ ENNReal.ofReal (C * ‖u‖) := by
    intro k
    simpa only [FiniteMass, nativeC3SourcePinnedMass] using
      hMass s hG (T k) (referencePlanar_side_pos k) (by
        dsimp [T, referencePlanar_side]
        simpa using (add_le_add_right (Nat.cast_nonneg k) (1 : ℝ))
        ) top k u hu
  calc
    _ = ∑' r : ℕ, ∑' f : ℕ, ENNReal.ofReal (‖u‖^(r+1)) *
        (if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (a^f) * ∑ β : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
              (markedUVOrders G w f hf.1 β (r+1)).variation
          else 0) := by simp only [ENNReal.tsum_mul_left]
    _ ≤ ∑' r : ℕ, ∑' f : ℕ, liminf (fun k =>
        ENNReal.ofReal (‖u‖^(r+1)) *
          (if hf : 2 ≤ f ∧ Even f then
            FiniteMass k r f
          else 0)) atTop := by
      refine ENNReal.tsum_le_tsum fun r => ENNReal.tsum_le_tsum fun f => ?_
      by_cases hf : 2 ≤ f ∧ Even f
      · simpa only [dif_pos hf] using hterm r f hf
      · simp only [dif_neg hf, mul_zero]
        exact bot_le
    _ ≤ liminf (fun k => ∑' r : ℕ, ∑' f : ℕ,
        ENNReal.ofReal (‖u‖^(r+1)) *
          (if hf : 2 ≤ f ∧ Even f then FiniteMass k r f else 0)) atTop := by
      exact (ENNReal.tsum_le_tsum fun r => referencePlanar_tsum_liminf_le _).trans
        (referencePlanar_tsum_liminf_le _)
    _ ≤ ENNReal.ofReal (C * ‖u‖) := by
      refine liminf_le_of_frequently_le' (f := atTop)
        ((Eventually.of_forall fun k => ?_).frequently)
      simpa only [ENNReal.tsum_mul_left, hFiniteMass_condition] using hbound k

/-- The weighted total variation of one positive marked UV row, before its coupling monomial and
source factor (the same quantity as `markedUVPositionRowMass`, which is not exposed). -/
@[expose] noncomputable def markedUVRowWeightedMass (G : AdaptedInfraredCutoffData) (w : ℤˣ)
    (κ : ℝ) (q : NativeUVMarkedIndex) : ℝ≥0∞ :=
  ∫⁻ x, referencePlanar_steinerWeight (κ / 2) x ∂
    (markedUVOrders G w q.1.val q.1.property.1 q.2.2 (q.2.1 + 1)).variation

/-- Reorganisation of the weighted row masses over the countable family of positive marked words
into the series over coupling orders and degrees. -/
theorem markedUVRowWeightedMass_aggregate_le (G : AdaptedInfraredCutoffData) (w : ℤˣ)
    (κ ρ : ℝ) (z : ℂ) (C : ℝ)
    (h : (∑' r : ℕ, ENNReal.ofReal (‖z‖^(r+1)) *
          ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (ρ^f) * ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
                (markedUVOrders G w f hf.1 β (r+1)).variation
          else 0) ≤ ENNReal.ofReal (C * ‖z‖)) :
    (∑' q : NativeUVMarkedIndex, ENNReal.ofReal (ρ ^ q.1.val) *
      (ENNReal.ofReal (‖z‖ ^ (q.2.1 + 1)) * markedUVRowWeightedMass G w κ q)) ≤
      ENNReal.ofReal (C * ‖z‖) := by
  classical
  let Fdegree := {f : ℕ // 2 ≤ f ∧ Even f}
  refine le_trans ?_ h
  calc
    _ = ∑' r : ℕ, ENNReal.ofReal (‖z‖ ^ (r + 1)) *
          ∑' f : Fdegree, ENNReal.ofReal (ρ ^ f.val) *
            ∑ β : Fin f.val → Bool × Bool, markedUVRowWeightedMass G w κ ⟨f, r, β⟩ := by
        dsimp [NativeUVMarkedIndex, Fdegree]
        rw [ENNReal.tsum_sigma']
        simp_rw [ENNReal.tsum_prod', tsum_fintype]
        rw [ENNReal.tsum_comm]
        apply tsum_congr
        intro r
        rw [← ENNReal.tsum_mul_left]
        apply tsum_congr
        intro f
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro β _
        ring
    _ ≤ _ := by
        apply ENNReal.tsum_le_tsum
        intro r
        apply mul_le_mul' le_rfl
        let B (f : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f ∧ Even f then
          ENNReal.ofReal (ρ ^ f) * ∑ β : Fin f → Bool × Bool,
            ∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂
              (markedUVOrders G w f hf.1 β (r+1)).variation else 0
        calc
          (∑' f : Fdegree, ENNReal.ofReal (ρ ^ f.val) *
              ∑ β : Fin f.val → Bool × Bool, markedUVRowWeightedMass G w κ ⟨f, r, β⟩) =
            ∑' f : Fdegree, B f.val := by
              apply tsum_congr
              intro f
              simp only [B, dif_pos f.property]
              rfl
          _ ≤ ∑' f : ℕ, B f :=
            ENNReal.tsum_comp_le_tsum_of_injective
              (f := (Subtype.val : Fdegree → ℕ)) Subtype.val_injective B

/-- The sector-one plane family of the calibrated marked UV rows has finite mass, given the
degree-priced series bound of the pinned orders at a spatial exponent at least twice that of the
mass. -/
theorem selectedMarkedUVPositionSeed_planeMass_lt_top_of_series
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (κ κ₀ ρ C : ℝ) (hκ : κ ≤ κ₀ / 2)
    (h : (∑' r : ℕ, ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖^(r+1)) *
          ∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (ρ^f) * ∑ β : Fin f → Bool × Bool,
              ∫⁻ x, referencePlanar_steinerWeight (κ₀/2) x ∂
                (markedUVOrders G w f hf.1 β (r+1)).variation
          else 0) ≤ ENNReal.ofReal (C * ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖)) :
    nativeJetPlaneFamilyMass (m := 1) ((markedUVPositionLabels G w).degree 1) κ ρ 1 1
      ((markedUVPositionLabels G w).directions 1) (selectedMarkedUVPositionSeed G g w 1) < ⊤ := by
  classical
  have hagg := markedUVRowWeightedMass_aggregate_le G w κ₀ ρ
    (g / ((packet7C3Parameters G).discriminant : ℂ)) C h
  unfold nativeJetPlaneFamilyMass
  simp only [Real.sqrt_one, one_pow, mul_one, div_one, one_smul]
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · rw [tsum_eq_single () (fun i hi => absurd (Subsingleton.elim i ()) hi)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [selectedMarkedUVPositionSeed_contact]
    letI : Nonempty (Fin (markedUVPositionDegree 1 (Sum.inl ())) ⊕ Fin 1) := ⟨Sum.inr 0⟩
    have hw : Measurable (referencePlanar_steinerWeight
        (I := Fin (markedUVPositionDegree 1 (Sum.inl ())) ⊕ Fin 1) κ) :=
      referencePlanar_steinerWeight_measurable κ
    rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac' _ hw]
    refine ENNReal.mul_lt_top enorm_lt_top ?_
    unfold referencePlanar_steinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
    exact ENNReal.ofReal_lt_top
  · have hterm : ∀ q : NativeUVMarkedIndex,
        ENNReal.ofReal (ρ ^ markedUVPositionDegree 1 (Sum.inr q)) *
          ∫⁻ x, referencePlanar_steinerWeight κ x ∂(selectedMarkedUVPositionSeed G g w 1
            (Sum.inr q)).variation ≤
        ‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
            ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ₑ *
          (ENNReal.ofReal (ρ ^ q.1.val) *
            (ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^ (q.2.1 + 1)) *
              markedUVRowWeightedMass G w κ₀ q)) := by
      intro q
      have hword := selectedMarkedUVPositionSeed_word G g w q
      let μ : ℂ := (g / ((packet7C3Parameters G).discriminant : ℂ)) ^ (q.2.1 + 1) *
        ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
          ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹))
      let ν := markedUVOrders G w q.1.val q.1.property.1 q.2.2 (q.2.1 + 1)
      have key : ∫⁻ x : (Fin q.1.val ⊕ Fin 1) → ℝ × ℝ, referencePlanar_steinerWeight κ x ∂
          (μ • ν).variation =
          ‖μ‖ₑ * ∫⁻ x, referencePlanar_steinerWeight κ x ∂ν.variation := by
        rw [VectorMeasure.variation_smul, lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
        rfl
      have hEq : ENNReal.ofReal (ρ ^ q.1.val) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂
          (selectedMarkedUVPositionSeed G g w 1 (Sum.inr q)).variation =
          ENNReal.ofReal (ρ ^ q.1.val) * (‖μ‖ₑ * ∫⁻ x, referencePlanar_steinerWeight κ x ∂
            ν.variation) := by
        rw [hword]
        exact congrArg _ key
      have hmono : ∫⁻ x, referencePlanar_steinerWeight κ x ∂ν.variation ≤
          markedUVRowWeightedMass G w κ₀ q :=
        lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter _ _ hκ x
      have hpow : ‖(g / ((packet7C3Parameters G).discriminant : ℂ)) ^ (q.2.1 + 1)‖ₑ =
          ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^ (q.2.1 + 1)) := by
        rw [← ofReal_norm, norm_pow]
      change ENNReal.ofReal (ρ ^ q.1.val) * ∫⁻ x, referencePlanar_steinerWeight κ x ∂
        (selectedMarkedUVPositionSeed G g w 1 (Sum.inr q)).variation ≤ _
      have hμ : ‖μ‖ₑ = ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^
            (q.2.1 + 1)) *
          ‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
            ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ₑ := by
        rw [show μ = (g / ((packet7C3Parameters G).discriminant : ℂ)) ^ (q.2.1 + 1) *
          ((packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
            ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹))
          from rfl, enorm_mul, hpow]
      rw [hEq, hμ]
      calc
        _ ≤ ENNReal.ofReal (ρ ^ q.1.val) *
            (ENNReal.ofReal (‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ ^ (q.2.1 + 1)) *
              ‖(packet7C3ComplexOutgoingDensity G g 0 w)⁻¹ *
                ((((packet7InitialRadius G / 2) * (packet7C3Parameters G).sqrtDisc : ℝ) : ℂ)⁻¹)‖ₑ *
              markedUVRowWeightedMass G w κ₀ q) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl hmono)
        _ = _ := by ring
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
    rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top enorm_lt_top (hagg.trans_lt ENNReal.ofReal_lt_top)

section Selected

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}

/-- **Finite sector-one plane mass.** For every degree weight `ρ ≥ 1` there are a spatial
threshold `κ₀` and a coupling radius `d`, before the chart, such that for every selected chart of
the member, every coupling of modulus at most `d` and every spatial exponent `κ ≤ κ₀` the plane
family of the calibrated marked UV rows has finite mass. -/
theorem selectedMarkedUVPositionSeed_planeMass_lt_top
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ d →
      ∀ κ : ℝ, κ ≤ κ₀ →
        nativeJetPlaneFamilyMass (m := 1)
          ((markedUVPositionLabels (packet7C3SelectedChart P i) 1).degree 1) κ ρ 1 1
          ((markedUVPositionLabels (packet7C3SelectedChart P i) 1).directions 1)
          (selectedMarkedUVPositionSeed (packet7C3SelectedChart P i) g 1 1) < ⊤ := by
  let K : Set ℝ := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
  have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
  obtain ⟨κ, d, C, hκ, hd, hC, H⟩ := markedUVOrders_jointPlaneMass_degreePriced_uniform
    K isCompact_Icc hpos 1 ρ hρ
  have hs2 : 0 < s.val ^ 2 := pow_pos s.property 2
  refine ⟨κ / 2, d * s.val ^ 2, half_pos hκ, mul_pos hd hs2, ?_⟩
  intro i g hg κ' hκ'
  have hdisc := packet7W4_selectedChart_discriminant_ge P i
  have hΔ : 0 < (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
    hs2.trans_le hdisc
  have hu : ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ ≤ d := by
    rw [norm_div, Complex.norm_of_nonneg hΔ.le, div_le_iff₀ hΔ]
    calc ‖g‖ ≤ d * s.val ^ 2 := hg
      _ ≤ d * (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant :=
        mul_le_mul_of_nonneg_left hdisc hd.le
  exact selectedMarkedUVPositionSeed_planeMass_lt_top_of_series (packet7C3SelectedChart P i) g 1
    κ' κ ρ C hκ' (H _ (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2 _ hu)

/-- Finite sector-one plane mass in the form consumed by the combined physical base: the sector-one plane family of the
combined plane seed has finite mass, whatever the ordinary seed. -/
theorem packet7W1SelectedCombinedPlaneSeed_sectorOne_planeMass_lt_top
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    ∃ κ₀ d : ℝ, 0 < κ₀ ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ d →
      ∀ κ : ℝ, κ ≤ κ₀ →
      ∀ seedP : NativePositionWords nativePositionOrdinaryTrackSeedLabels.2,
        nativeJetPlaneFamilyMass (m := 1)
          ((Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2.degree 1) κ ρ 1 1
          ((Packet7W1SelectedCombinedBase (packet7C3SelectedChart P i) 1).2.directions 1)
          (packet7W1SelectedCombinedPlaneSeed (packet7C3SelectedChart P i) g 1 seedP 1) < ⊤ := by
  obtain ⟨κ₀, d, hκ₀, hd, H⟩ := selectedMarkedUVPositionSeed_planeMass_lt_top P ρ hρ
  exact ⟨κ₀, d, hκ₀, hd, fun i g hg κ hκ _ => H i g hg κ hκ⟩

end Selected

end TiltedIsing.Impl.Reference.Packet7R1
