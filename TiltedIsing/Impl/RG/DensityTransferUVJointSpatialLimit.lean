-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointPeriodMass
public import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneInput
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeWeight
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import TiltedIsing.Impl.RG.ReferencePlanarAdaptedFrameFinite
import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import Mathlib.Tactic

/-! # Joint UV words in the spatial weight used by the receiving rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A price paid by the joint UV degree budget controls the finite-period
and plane word on the same labels. The variation error vanishes in the
receiving Steiner weight with a smaller spatial exponent. -/
theorem nativeUV_jointWord_steinerLimit_of_periodMass
    {f m : ℕ} [Nonempty (Fin f ⊕ Fin m)] (s κ : ℝ) (hs : 0 < s) (hκ : 0 < κ)
    (U : {T : ℝ // 1 ≤ T} → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
    (a B : ℝ≥0∞) (ha : a ≠ 0) (hat : a ≠ ⊤) (hB : B ≠ ⊤)
    (hlim : Tendsto (fun T => VectorMeasure.etvDist (U T) V) atTop (𝓝 0)) :
    let U' (L : ℝ) := U ⟨max 1 (s*L), le_max_left _ _⟩
    (∀ T : {T : ℝ // 1 ≤ T},
      letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
      a * (∫⁻ x, nativeUVWeight (2*κ) (referenceUV_toSquareTorus T ∘ x) ∂(U T).variation) ≤ B) →
    a * (∫⁻ x, referencePlanar_steinerWeight κ x ∂V.variation) ≤ B ∧
    Tendsto (fun L : ℝ => if h : 1 ≤ s*L then
      letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le h⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (s*L) (κ/2) x ∂(U' L - V).variation
      else 0) atTop (𝓝 0) := by
  intro U' hU
  let step (L : ℝ) : {T : ℝ // 1 ≤ T} := ⟨max 1 (s*L), le_max_left _ _⟩
  have hStep : Tendsto step atTop atTop := by
    apply tendsto_atTop.mpr
    intro T
    filter_upwards [eventually_ge_atTop (T.val/s)] with L hL
    apply Subtype.coe_le_coe.mp
    exact ((div_le_iff₀ hs).mp hL).trans_eq (mul_comm L s) |>.trans (le_max_right _ _)
  have hTV : Tendsto (fun L => VectorMeasure.etvDist (U' L) V) atTop (𝓝 0) := hlim.comp hStep
  have hTorus (L : ℝ) (hL : 1 ≤ s*L) :
      letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le hL⟩
      a * (∫⁻ x, referenceUV_torusSteinerWeight (s*L) κ x ∂(U' L).variation) ≤ B := by
    let : Fact (0 < s*L) := ⟨zero_lt_one.trans_le hL⟩
    let T : {T : ℝ // 1 ≤ T} := ⟨s*L, hL⟩
    have hEq : U' L = U T := congrArg U (Subtype.ext (max_eq_right hL))
    rw [hEq]
    exact (mul_le_mul' le_rfl (lintegral_mono
      (referenceUV_torusSteinerWeight_le_nativeUVWeight (s*L) κ hκ.le))).trans (hU T)
  have hPlane := receivingPlane_steinerMass_le_of_tendsto hs hκ.le U' V hTV a B hat hTorus
  refine ⟨hPlane, steinerVariation_half_tendsto hs hκ U' V hTV (a⁻¹*(B+B))
    (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) (ENNReal.add_ne_top.mpr ⟨hB, hB⟩)) ?_⟩
  intro L hL
  let : Fact (0 < s*L) := ⟨zero_lt_one.trans_le hL⟩
  let S := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin m) (s*L) κ
  have hDiff : a * (∫⁻ x, S x ∂(U' L - V).variation) ≤ B+B := by
    calc
      _ ≤ a * (∫⁻ x, S x ∂((U' L).variation + V.variation)) :=
        mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
      _ = a * (∫⁻ x, S x ∂(U' L).variation) + a * (∫⁻ x, S x ∂V.variation) := by
        rw [lintegral_add_measure, mul_add]
      _ ≤ _ := add_le_add (hTorus L hL) ((mul_le_mul' le_rfl
        (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar (s*L) κ hκ.le))).trans hPlane)
  have hPay := mul_le_mul' (le_refl a⁻¹) hDiff
  rwa [← mul_assoc, ENNReal.inv_mul_cancel ha hat, one_mul] at hPay

/-- The priced signed cutoff witnesses and their plane counterparts also
give the weighted volume comparison at every positive even field degree.
The physical period is converted to the normalized UV torus side before
taking the spatial norm. -/
theorem nativeUV_jointWords_cutoff_and_steinerLimit_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a)
    (top : NativeUVC3TopDilation) :
    ∃ κ γ : ℝ, 0 < κ ∧ 0 < γ ∧ ∃ A : ℝ≥0∞, A ≠ ⊤ ∧
      ∃ (U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → {T : ℝ // 1 ≤ T} → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin 2 → Bool) → (Fin f → Bool × Bool) →
          K → ℕ → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
      ∀ f hf χ α w r,
        (∀ T : {T : ℝ // 1 ≤ T},
          let hT := zero_lt_one.trans_le T.property
          letI : Fact (0 < T.val) := ⟨hT⟩
          IsFiniteMeasure (U f hf χ α w T r).variation ∧
          Tendsto (fun M : ℕ => VectorMeasure.etvDist (U f hf χ α w T r)
            (nativeUVC3TopCoefficient T w hT (hpos w.property) top 0 M r χ α
              (.inl ⟨0, zero_lt_two.trans_le hf.1⟩))) atTop (𝓝 0)) ∧
        (ENNReal.ofReal γ ^ r * ENNReal.ofReal (a^f)) *
          (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V f hf χ α w r).variation) ≤ A ∧
        (∀ s : ℝ, 0 < s → Tendsto (fun L : ℝ => if h : 1 ≤ s*L then
          letI : Fact (0 < s*L) := ⟨zero_lt_one.trans_le h⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (s*L) (κ/2) x ∂
            (U f hf χ α w ⟨s*L,h⟩ r - V f hf χ α w r).variation
          else 0) atTop (𝓝 0)) := by
  obtain ⟨κ₀, γ, hκ₀, hγ, A, hA, U, V, hCut, hVol, hMass⟩ :=
    nativeUV_jointPeriodMass_and_planeLimits_on_compact K hK hpos a ha top
  let κ := κ₀/2
  have hκ : 0 < κ := half_pos hκ₀
  have hκeq : 2*κ = κ₀ := by dsimp [κ]; ring
  refine ⟨κ, γ, hκ, hγ, A, hA, fun f hf => U f hf.1, fun f hf => V f hf.1, ?_⟩
  intro f hf χ α w r
  let q := ENNReal.ofReal γ ^ r * ENNReal.ofReal (a^f)
  have hq : q ≠ 0 := mul_ne_zero (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hγ).ne')
    (ENNReal.ofReal_pos.mpr (pow_pos ha _)).ne'
  have hqtop : q ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hBound (T : {T : ℝ // 1 ≤ T}) :
      letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
      q * (∫⁻ x, nativeUVWeight κ₀ (referenceUV_toSquareTorus T ∘ x) ∂(U f hf.1 χ α w T r).variation) ≤ A := by
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    let m (χ' : Fin 2 → Bool) (α' : Fin f → Bool × Bool) :=
      ∫⁻ x, nativeUVWeight κ₀ (referenceUV_toSquareTorus T ∘ x) ∂(U f hf.1 χ' α' w T r).variation
    have hTerm : m χ α ≤ ∑ χ', ∑ α', m χ' α' :=
      (Finset.single_le_sum (f := m χ) (fun _ _ => bot_le) (Finset.mem_univ α)).trans
        (Finset.single_le_sum (f := fun χ' => ∑ α', m χ' α') (fun _ _ => bot_le) (Finset.mem_univ χ))
    have hTotal := (ENNReal.le_tsum r).trans (hMass w T)
    refine (mul_le_mul' le_rfl hTerm).trans ?_
    unfold q
    rw [mul_assoc]
    apply le_trans (mul_le_mul' le_rfl (ENNReal.le_tsum f)) at hTotal
    simpa only [m, dite_eq_left hf] using hTotal
  have hSpatial (s : ℝ) (hs : 0 < s) := nativeUV_jointWord_steinerLimit_of_periodMass
    s κ hs hκ (fun T => U f hf.1 χ α w T r) (V f hf.1 χ α w r) q A hq hqtop hA
    (hVol f hf.1 χ α w r) (fun T => by simpa only [hκeq] using hBound T)
  refine ⟨?_, (hSpatial 1 zero_lt_one).1, ?_⟩
  · intro T
    let : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    have hOne (x : (Fin f ⊕ Fin 2) → ℝ × ℝ) :
        1 ≤ nativeUVWeight κ₀ (referenceUV_toSquareTorus T ∘ x) := nativeUVWeight_one_le _ hκ₀.le _
    refine ⟨⟨(referencePlanar_finiteVariation_of_weighted_bound _ _ hOne _ _ hq hqtop hA (hBound T)).lt_top⟩, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hCut f hf.1 χ α w T r) (fun _ => bot_le) fun M => ?_
    rw [VectorMeasure.etvDist, ← lintegral_one]
    exact lintegral_mono hOne
  · intro s hs
    refine (hSpatial s hs).2.congr fun L => ?_
    by_cases h : 1 ≤ s*L
    · simp only [dite_eq_left h]
      rw [show (⟨max 1 (s*L), le_max_left _ _⟩ : {T : ℝ // 1 ≤ T}) = ⟨s*L,h⟩ from
        Subtype.ext (max_eq_right h)]
    · simp only [dite_eq_right h]

end TiltedIsing.Impl.Reference.Packet7R1
