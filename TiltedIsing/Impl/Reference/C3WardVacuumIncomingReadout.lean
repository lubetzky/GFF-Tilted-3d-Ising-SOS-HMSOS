-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardRestoredReadout
public import TiltedIsing.Impl.Reference.C3WardUVIncomingBudget
import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import TiltedIsing.Impl.RG.ReferenceUVTorusShellMixedVariation
import Mathlib.Tactic

/-! # The signed incoming coefficient measures in the first Ward shell -/

public section

open Filter MeasureTheory Set Metric
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG

private theorem wardRestoredPair_tendsto_of_etvDist
    {f q : ℕ} (L : ℝ) [Fact (0 < L)]
    (F : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ) (hm : Measurable F)
    (B : ℝ) (hB : ∀ x, ‖F x‖ ≤ B)
    (U : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (W : ℕ → VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hW : ∀ n, IsFiniteMeasure (W n).variation)
    (hconv : Tendsto (fun n => VectorMeasure.etvDist U (W n)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L (W n)])
      atTop (𝓝 (∫ᵛ x, F x ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient L U])) := by
  let X := (Fin f ⊕ Fin q) → ℝ × ℝ
  let G := ReferenceUVSquareTorus L
  let M := ContinuousLinearMap.mul ℝ ℂ
  let R := referenceUV_restoreCoefficient (f := f) (q := q) L
  let H := (volume : Measure G) univ
  have hmass (V : VectorMeasure X ℂ) [IsFiniteMeasure V.variation] :
      (R V).variation univ ≤ H * V.variation univ := by
    have h := referenceUV_restoreCoefficient_variation_le L V univ
    rw [Measure.map_apply (referenceUV_restoreLift_measurable L) MeasurableSet.univ,
      preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod] at h
    exact h
  have hInt (V : VectorMeasure X ℂ) [IsFiniteMeasure V.variation] : (R V).Integrable F := by
    letI finiteRestoredVariation : IsFiniteMeasure (R V).variation :=
      ⟨(hmass V).trans_lt (ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))⟩
    exact Integrable.of_bound hm.aestronglyMeasurable B (Eventually.of_forall hB)
  have ht (V : VectorMeasure X ℂ) :
      ((R V).transpose M).variation = (R V).variation :=
    VectorMeasure.variation_transpose_eq _ _ (by intro a b; simp [M, nnnorm_mul])
  have hdom (n : ℕ) :
      ‖(∫ᵛ x, F x ∂[M; R (W n)]) - (∫ᵛ x, F x ∂[M; R U])‖ₑ ≤
        (ENNReal.ofReal B * H) * VectorMeasure.etvDist U (W n) := by
    letI finiteCutoffVariation : IsFiniteMeasure (W n).variation := hW n
    letI finiteDifferenceVariation : IsFiniteMeasure (U-W n).variation :=
      isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
    rw [enorm_sub_rev, ← VectorMeasure.integral_sub_vectorMeasure (hInt U) (hInt (W n))]
    have he : R U - R (W n) = R (U-W n) := (referenceUV_restoreCoefficient_sub L U (W n)).symm
    rw [he]
    calc
      _ ≤ ∫⁻ x, ‖F x‖ₑ ∂(R (U-W n)).variation := by
        rw [← ht]
        exact VectorMeasure.enorm_integral_le_lintegral_enorm_transpose
      _ ≤ ∫⁻ _ : X, ENNReal.ofReal B ∂(R (U-W n)).variation := lintegral_mono fun x => by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hB x)
      _ = ENNReal.ofReal B * (R (U-W n)).variation univ := lintegral_const _
      _ ≤ _ := by
        rw [VectorMeasure.etvDist, mul_assoc]
        exact mul_le_mul' le_rfl (hmass (U-W n))
  rw [tendsto_iff_enorm_sub_tendsto_zero]
  have hlim := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal B * H)
    hconv (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)))
  simp only [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) (Eventually.of_forall hdom)

private theorem wardOrdinaryOrder_eq_restoredPinned
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation) (N : ℕ) (hN : 1 ≤ N)
    (htop : ∀ n, (packet7C3Parameters G).uvCutoff L ((N : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top N n)
    (r : ℕ) (u : Finset (Fin (4*irDim (packet7InitialRadius G) L)))
    (pin : Fin u.card ⊕ Fin 0) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let v := nativeUVTorusPotential T s hT hs
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    Continuous v → (∀ x, v (-x) = v x) →
    packet7C3WardUVOrder G g L ((N : ℤ)+k+1) (r+1) Fin.elim0 Fin.elim0 u =
      (g / (P.discriminant : ℂ))^(r+1) * ∑ β,
        ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
          ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T
            (nativeUVC3TopCoefficient T s hT hs top 0 N (r+1) Fin.elim0 β pin)] := by
  intro s c P T hT v a hv hev
  let vertexNonempty : Nonempty (Fin ((r+1)+0)) := ⟨0⟩
  have h := packet7C3WardUVOrder_eq_restoredPairings (r := r+1) (q := 0) G g L hL k hs hk
    top N hN htop Fin.elim0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i) u pin hv hev
  let B := ContinuousLinearMap.mul ℝ ℂ
  have hχ : (fun i : Fin 0 => decide ((Fin.elim0 i : ℤˣ) = 1)) = Fin.elim0 :=
    Subsingleton.elim _ _
  have hJ : (fun i : Fin 0 => packet7C3WardSpatialProfile T (Fin.elim0 i) (Fin.elim0 i)) =
      (Fin.elim0 : Fin 0 → ReferenceUVSquareTorus T → ℂ) := Subsingleton.elim _ _
  change _ = (((g / (P.discriminant : ℂ))^(r+1)) * ∏ _ : Fin 0, _) * ((Nat.factorial 0 : ℕ) : ℂ) *
    ∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T a u β
      (fun i : Fin 0 => packet7C3WardSpatialProfile T (Fin.elim0 i) (Fin.elim0 i)) x
      ∂[B; nativeUVC3TopFullCoefficient (r := r+1) T hT v top 0 N
        (fun i : Fin 0 => decide ((Fin.elim0 i : ℤˣ) = 1)) β pin] at h
  simp only [hχ,hJ, Finset.univ_eq_empty, Finset.prod_empty, Nat.factorial_zero, Nat.cast_one, mul_one] at h
  refine h.trans (congrArg (((g / (P.discriminant : ℂ))^(r+1)) * ·) ?_)
  refine Finset.sum_congr rfl fun β _ => ?_
  have he : nativeUVC3TopFullCoefficient (r := r+1) T hT v top 0 N Fin.elim0 β pin =
      referenceUV_restoreCoefficient T
        (nativeUVC3TopCoefficient T s hT hs top 0 N (r+1) Fin.elim0 β pin) :=
    nativeUVC3TopFullCoefficient_eq_restoreCoefficient (r := r+1) T hT s hs hv top 0 N
      Fin.elim0 β pin
  rw [he]

/-- At each positive coupling order, the selected ordinary restart
has the cutoff limit obtained by pairing the signed restored pinned
coefficients with the actual retained probes. -/
theorem packet7C3WardUVOrdinaryOrder_tendsto_restoredPinned
    (G : AdaptedInfraredCutoffData) (g : ℂ) (L : ℝ) (hL : 0 < L) (k : ℤ)
    (hs : 0 < packet7InitialRadius G / 2) (hk : (2 : ℝ)^k ≤ packet7InitialRadius G / 2)
    [Fact (0 < (packet7InitialRadius G / 2)*L)]
    (top : NativeUVC3TopDilation)
    (htop : ∀ N : ℕ, ∀ n, (packet7C3Parameters G).uvCutoff L ((N : ℤ)+k+1) n =
      nativeUVC3TopCutoff ((packet7InitialRadius G / 2)*L) top N n)
    (r : ℕ) (u : Finset (Fin (4*irDim (packet7InitialRadius G) L)))
    (pin : Fin u.card ⊕ Fin 0) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    let T := s*L
    let hT := mul_pos hs hL
    let v := nativeUVTorusPotential T s hT hs
    let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
    Continuous v → (∀ x, v (-x) = v x) →
    ∀ (U : (Fin u.card → Bool × Bool) → VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ),
      (∀ β, IsFiniteMeasure (U β).variation) →
      (∀ β, Tendsto (fun N : ℕ => VectorMeasure.etvDist (U β)
        (nativeUVC3TopCoefficient T s hT hs top 0 N (r+1) Fin.elim0 β pin)) atTop (𝓝 0)) →
      Tendsto (fun N : ℕ => packet7C3WardUVOrder G g L ((N : ℤ)+k+1) (r+1) Fin.elim0 Fin.elim0 u)
        atTop (𝓝 ((g / (P.discriminant : ℂ))^(r+1) * ∑ β,
          ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
            ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β)])) := by
  intro s c P T hT v a hv hev U hU hLim
  let vertexNonempty : Nonempty (Fin ((r+1)+0)) := ⟨0⟩
  let B := ContinuousLinearMap.mul ℝ ℂ
  let F (β : Fin u.card → Bool × Bool) := packet7C3WardRetainedTest c L T a u β Fin.elim0
  let W (β : Fin u.card → Bool × Bool) (N : ℕ) :=
    nativeUVC3TopCoefficient T s hT hs top 0 N (r+1) Fin.elim0 β pin
  have hPair (β : Fin u.card → Bool × Bool) :
      Tendsto (fun N => ∫ᵛ x, F β x ∂[B; referenceUV_restoreCoefficient T (W β N)])
        atTop (𝓝 (∫ᵛ x, F β x ∂[B; referenceUV_restoreCoefficient T (U β)])) := by
    let finiteLimitVariation : IsFiniteMeasure (U β).variation := hU β
    obtain ⟨hm,M,hM⟩ := packet7C3WardRetainedTest_measurable_bounded c L T a u β
      Fin.elim0 (fun i => Fin.elim0 i)
    exact wardRestoredPair_tendsto_of_etvDist T (F β) hm M hM (U β) (W β)
      (fun N => topCoefficient_finiteVariation (r := r+1) T hT s hs hv top 0 N Fin.elim0 β pin)
      (hLim β)
  have h := (tendsto_finsetSum Finset.univ (fun β _ => hPair β)).const_mul
    ((g / (P.discriminant : ℂ))^(r+1))
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact (wardOrdinaryOrder_eq_restoredPinned G g L hL k hs hk top N hN
    (htop N) r u pin hv hev).symm

private theorem wardRestart_coord_hasSum_of_pinnedOrderLimits
    (G : AdaptedInfraredCutoffData) (L : ℝ) (hL : 0 < L) (g : ℂ)
    (γ : ℝ)
    (hOrdinary : ∀ (l : ℝ), 0 < l → 1 ≤ (packet7InitialRadius G / 2)*l →
      ∀ (g : ℂ), ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ < γ →
      ∀ (u : Finset (Fin (4*irDim (packet7InitialRadius G) l))), 2 ≤ u.card →
        ∃ b : ℕ → ℂ,
          (∀ r, Tendsto (fun N : ℤ => packet7C3WardUVOrder G g l N (r+1)
            Fin.elim0 Fin.elim0 u) atTop (𝓝 (b r))) ∧
          HasSum b ((basis _).coord u (gmt20NativeUVRestart (packet7C3Parameters G)
            packet7C3UVProfile (packet7InitialRadius G) packet7Gaussian g l)))
    (hL' : 1 ≤ (packet7InitialRadius G / 2)*L)
    (hg : ‖g / ((packet7C3Parameters G).discriminant : ℂ)‖ < γ)
    (u : Finset (Fin (4*irDim (packet7InitialRadius G) L))) (hu : 2 ≤ u.card)
    (k : ℤ) (B : ℕ → ℂ)
    (hB : ∀ r : ℕ, Tendsto (fun N : ℕ => packet7C3WardUVOrder G g L ((N : ℤ)+k+1)
        (r+1) Fin.elim0 Fin.elim0 u) atTop (𝓝 (B r))) :
    HasSum B ((basis _).coord u (gmt20NativeUVRestart (packet7C3Parameters G)
      packet7C3UVProfile (packet7InitialRadius G) packet7Gaussian g L)) := by
  obtain ⟨b,hb,hSum⟩ := hOrdinary L hL hL' g hg u hu
  have hcofinal : Tendsto (fun N : ℕ => (N : ℤ)+k+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1
      (tendsto_atTop_add_const_right atTop k tendsto_natCast_atTop_atTop)
  have he : b = B := funext fun r => tendsto_nhds_unique ((hb r).comp hcofinal) (hB r)
  exact he ▸ hSum

/-- On one chart and disc the signed measures giving the actual ordinary
restart have joint small activity mass with any prescribed degree weight.
The chart's original period is `L` and all measures use the rescaled
period `s*L` with the same upper cutoff dilation. -/
theorem packet7C3WardUVRestart_hasSum_restoredOrders_and_mass
    (G : AdaptedInfraredCutoffData) (A : ℝ) (hA : 0 < A) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∃ γ κ C : ℝ, 0 < γ ∧ 0 < κ ∧ 0 < C ∧
      ∀ (L : ℝ) (hT : 0 < s*L) [Fact (0 < s*L)], 0 < L → 1 ≤ s*L →
        ∃ U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) →
            ℕ → VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
          let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
          let Mass (f r : ℕ) : ℝ≥0∞ :=
            if hf : 2 ≤ f then
              letI : Nonempty (Fin f ⊕ Fin 0) := ⟨.inl ⟨0, by omega⟩⟩
              nativeUVFamilyMass (referenceUV_torusSteinerWeight (s*L) κ)
                (fun (_ : Fin 0 → Bool) β => U f hf β r)
            else 0
          ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
            (∑' f : ℕ, ENNReal.ofReal (A^f) *
              ∑' r : ℕ, ENNReal.ofReal (‖g / (P.discriminant : ℂ)‖^(r+1)) * Mass f r) ≤
                ENNReal.ofReal (C * ‖g / (P.discriminant : ℂ)‖) ∧
            ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
              HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) * ∑ β,
                ∫ᵛ x, packet7C3WardRetainedTest c L (s*L) a u β Fin.elim0 x
                  ∂[ContinuousLinearMap.mul ℝ ℂ;
                    referenceUV_restoreCoefficient (s*L) (U u.card hu β r)])
                ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  classical
  intro s c P
  obtain ⟨hs,k,hk,top,hTop⟩ := packet7C3_selectedTopCarrier G
  let K : Set ℝ := {s}
  have hpos : K ⊆ Ioi 0 := fun w hw => (show w = s from hw).symm ▸ hs
  obtain ⟨κ,b,γ,C,hκ,hb,hγ,hC,HU⟩ :=
    packet7C3WardUVEndpoint_jointSteiner_on_compact K isCompact_singleton hpos A hA top
  obtain ⟨δ,hδ,HR⟩ := packet7C3WardUVRestart_coord_hasSum_orders G
  refine ⟨min γ δ,κ,C/γ,lt_min hγ hδ,hκ,div_pos hC hγ,?_⟩
  intro L hT periodPositive hL hSide
  let T := s*L
  obtain ⟨V,hLim,hBudget⟩ := HU ⟨s,rfl⟩ ⟨T,hSide⟩
  let W (f m r : ℕ) : ℝ≥0∞ :=
    if hf : 2 ≤ f then
      letI : Nonempty (Fin f ⊕ Fin m) := ⟨.inl ⟨0, by omega⟩⟩
      nativeUVFamilyMass (referenceUV_torusSteinerWeight T κ)
        (fun χ α => V f m hf χ α r)
    else 0
  let U (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :=
    V f 0 hf Fin.elim0 β (r+1)
  refine ⟨U,?_⟩
  intro a Mass g hg
  let z := g / (P.discriminant : ℂ)
  have hFamily (f r : ℕ) : Mass f r = W f 0 (r+1) := by
    by_cases hf : 2 ≤ f
    · have he : (fun (_ : Fin 0 → Bool) β => U f hf β r) =
          fun χ β => V f 0 hf χ β (r+1) := by
        funext χ β
        exact congrArg (fun k => V f 0 hf k β (r+1)) (Subsingleton.elim _ _)
      simp only [Mass,W,T,dite_eq_left hf,he]
    · simp only [Mass,W,dite_eq_right hf]
  have hNorm : ‖z‖ ≤ γ := hg.le.trans (min_le_left _ _)
  refine ⟨?_,?_⟩
  · calc
      _ ≤ ∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (A^f*b^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖z‖^(r+1)) * W f m (r+1) := by
        refine ENNReal.tsum_le_tsum fun f => ?_
        simp only [hFamily]
        simpa only [pow_zero, mul_one] using ENNReal.le_tsum (α := ℕ)
          (f := fun m => ENNReal.ofReal (A^f*b^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖z‖^(r+1)) * W f m (r+1)) 0
      _ ≤ _ := hBudget.2 z hNorm
  intro u hu
  let pin : Fin u.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
  let v := nativeUVTorusPotential T s hT hs
  obtain ⟨_,_,_,_,_,_,HV⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv : Continuous v := (HV T hT hSide).continuous
  have hev : ∀ x, v (-x) = v x := (HV T hT hSide).even
  have hU (β : Fin u.card → Bool × Bool) (r : ℕ) :
      IsFiniteMeasure (U u.card hu β r).variation := by
    let W := fun N => nativeUVC3TopCoefficient T s hT hs top 0 N (r+1) Fin.elim0 β pin
    have hC := hLim u.card 0 hu Fin.elim0 β (r+1)
    obtain ⟨N,hN⟩ := (hC.eventually (Iio_mem_nhds
      (show (0 : ℝ≥0∞) < ⊤ from ENNReal.zero_lt_top))).exists
    let finiteDifferenceVariation : IsFiniteMeasure (U u.card hu β r - W N).variation := ⟨hN⟩
    let nonemptyVertices : Nonempty (Fin ((r+1)+0)) := ⟨0⟩
    let finiteCutoffVariation := topCoefficient_finiteVariation (r := r+1)
      T hT s hs hv top 0 N Fin.elim0 β pin
    rw [show U u.card hu β r = (U u.card hu β r - W N) + W N by abel]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  let B (r : ℕ) := z^(r+1) * ∑ β,
    ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U u.card hu β r)]
  have hB (r : ℕ) : Tendsto (fun N : ℕ => packet7C3WardUVOrder G g L ((N : ℤ)+k+1)
      (r+1) Fin.elim0 Fin.elim0 u) atTop (𝓝 (B r)) :=
    packet7C3WardUVOrdinaryOrder_tendsto_restoredPinned G g L hL k hs hk top (hTop L hL) r u pin
      hv hev (fun β => U u.card hu β r) (fun β => hU β r)
      (fun β => hLim u.card 0 hu Fin.elim0 β (r+1))
  exact wardRestart_coord_hasSum_of_pinnedOrderLimits G L hL g δ HR hSide
    (hg.trans_le (min_le_right _ _)) u hu k B hB

end TiltedIsing.Impl.Reference
