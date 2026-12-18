-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneEndpoint
public import TiltedIsing.Impl.Reference.C3WardSelectedUVGuard
public import TiltedIsing.Impl.Reference.C3AnnularRetainedProbe
public import TiltedIsing.Impl.Reference.ContinuumSelectedParameters
import TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumGuard
import Mathlib.Tactic

/-! # The selected C.3 start in the original coupling units -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open GMT20Parameters TwoBlock

/-- In the retained-field test, undoing the UV length dilation changes
each Fourier generator by one inverse area factor and one inverse
signed field conversion. Its momentum phase is unchanged. -/
theorem packet7C3RetainedPositionProbe_undilate
    (c L s : ℝ) (hL : 0 < L) (hs : 0 < s) (d : ℂ)
    (β : Bool × Bool) (x : ℝ × ℝ) :
    packet7C3RetainedPositionProbe c L (s * L) d β (s • x) =
      (((s : ℂ) ^ 2 * d)⁻¹) • packet7C3RetainedPositionProbe c L L 1 β x := by
  have hphase (n : ℤ × ℤ) (y : ℝ × ℝ) :
      referenceDensityTorusRawFourierPhase (s * L) n (s • y) =
        referenceDensityTorusRawFourierPhase L n y := by
    change -Complex.I * (dot (adaptedMode (s * L) n) (s • y) : ℂ) =
      -Complex.I * (dot (adaptedMode L n) y : ℂ)
    rw [nativeUVC3_adaptedMode_dilate s L hs hL]
    simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    congr 2
    field_simp [hs.ne']
  unfold packet7C3RetainedPositionProbe
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : decide (j.2 = 1) = β.1
  · simp only [ite_eq_left h]
    rw [show (if β.2 then s • x else -(s • x)) = s • (if β.2 then x else -x) by
        cases β.2 <;> simp, hphase]
    cases β.2 <;>
      simp only [Bool.false_eq_true, ↓reduceIte, smul_smul, Complex.ofReal_mul,
        mul_pow, mul_inv_rev, inv_one] <;> congr 1 <;> ring
  · simp only [ite_eq_right h, zero_smul, smul_zero]

/-- For an ordered retained word the change of UV units acts uniformly
on the generators. The exterior coefficient retains their original
ordering and receives one copy of the field conversion per generator. -/
theorem packet7C3RetainedWord_coord_undilate
    (c L s : ℝ) (hL : 0 < L) (hs : 0 < s) (d : ℂ)
    (S : Finset (Fin (4 * irDim c L)))
    (β : Fin S.card → Bool × Bool) (x : Fin S.card → ℝ × ℝ) :
    (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card
      (fun i => packet7C3RetainedPositionProbe c L (s * L) d (β i) (s • x i))) =
    ((((s : ℂ) ^ 2 * d)⁻¹) ^ S.card) *
      (basis _).coord S (ExteriorAlgebra.ιMulti ℂ S.card
        (fun i => packet7C3RetainedPositionProbe c L L 1 (β i) (x i))) := by
  simp only [packet7C3RetainedPositionProbe_undilate c L s hL hs, AlternatingMap.map_smul_univ,
    map_smul, smul_eq_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem selected_discriminant_ge
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) :
    s.val ^ 2 ≤ (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant := by
  rw [← (packet7C3Parameters (packet7C3SelectedChart P i)).sqrtDisc_sq]
  exact pow_le_pow_left₀ s.property.le (packet7C3SelectedChart_sqrtDisc_ge P i) 2

private theorem norm_selected_div_discriminant_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) :
    ‖g / ((packet7C3Parameters (packet7C3SelectedChart P i)).discriminant : ℂ)‖ ≤
      ‖g‖ / s.val ^ 2 := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg
    (packet7C3Parameters (packet7C3SelectedChart P i)).discriminant_pos'.le]
  exact div_le_div_of_nonneg_left (norm_nonneg g) (pow_pos s.property 2)
    (selected_discriminant_ge P i)

/-- The positive coupling orders of the labelled C.3 endpoint are
jointly small in the canonical width units. The family is
obtained from the signed UV-first coefficient limits, and the radius is
in the original selected coupling `g` (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem selectedNativeUV_positivePlaneMass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (a : ℝ) (ha : 0 < a) :
    let K := Icc (s.val / (4 * (1 + b * s.val))) (1 / 2)
    have hpos : K ⊆ Ioi 0 := fun _ hw => (div_pos s.property
      (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg zero_lt_one
        (mul_nonneg P.hb.le s.property.le)))).trans_le hw.1
    ∃ κ > 0, ∃ q > 0, ∃ d > 0, ∃ C > 0,
      ∃ V : (f m : ℕ) → 2 ≤ f → (Fin m → Bool) → (Fin f → Bool × Bool) →
          K → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ,
        (∀ f m hf χ α,
          let j : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
          ∃ (U : K → {L : ℝ // 1 ≤ L} → ℕ → VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ)
            (B δ : ℝ≥0∞), B ≠ ⊤ ∧ 0 < δ ∧
            (∀ (w : K) (L : {L : ℝ // 1 ≤ L}) top M,
              let hL := zero_lt_one.trans_le L.property
              letI : Fact (0 < L.val) := ⟨hL⟩
              (∑' r, δ ^ r * VectorMeasure.etvDist (U w L r)
                (nativeUVC3TopCoefficient L w hL (hpos w.property) top 0 M r χ α j)) ≤
                  B * (3 / 4 : ℝ≥0∞) ^ M) ∧
            (∀ r η, 0 < η → ∀ᶠ L in (atTop : Filter {L : ℝ // 1 ≤ L}), ∀ w : K,
              VectorMeasure.etvDist (U w L r) (V f m hf χ α w r) ≤ η) ∧
            ∀ w r, ∀ᵐ x ∂(V f m hf χ α w r).variation, x j = 0) ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ ≤ d →
          let D := packet7C3SelectedChart P i
          let w : K := ⟨packet7InitialRadius D / 2,
            (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
          let u := g / ((packet7C3Parameters D).discriminant : ℂ)
          let A (f m r : ℕ) : ℝ≥0∞ := if hf : 2 ≤ f then
            nativeUVFamilyMass (referencePlanar_steinerWeight κ) (fun χ α => V f m hf χ α w r)
            else 0
          (∑' f : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^f * q^m) *
            ∑' r : ℕ, ENNReal.ofReal (‖u‖^(r+1)) * A f m (r+1)) ≤
              ENNReal.ofReal (C * ‖g‖) := by
  intro K hpos
  obtain ⟨κ, hκ, q, hq, γ, hγ, B, hB, V, hlim, hmass⟩ :=
    nativeUVC3_planeEndpoint_on_compact K isCompact_Icc hpos a ha ⟨1, by norm_num⟩
  have hs : 0 < s.val ^ 2 := pow_pos s.property 2
  refine ⟨κ, hκ, q, hq, γ * s.val ^ 2, mul_pos hγ hs,
    (B / γ) / s.val ^ 2, div_pos (div_pos hB hγ) hs, V, hlim, ?_⟩
  intro i g hg D w u A
  have hu : ‖u‖ ≤ ‖g‖ / s.val ^ 2 := norm_selected_div_discriminant_le P i g
  have hγ' : ‖u‖ ≤ γ := hu.trans ((div_le_iff₀ hs).2 hg)
  refine ((hmass w).2 u hγ').trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ (B / γ) * (‖g‖ / s.val ^ 2) := mul_le_mul_of_nonneg_left hu (by positivity)
    _ = _ := by ring

/-- The selected ordinary UV vacuum is eventually nonzero on a single
complex disc, in the native cutoff index, with a period threshold common
to the selected charts. This is a guard for the UV restart and its
normalized signed coefficients (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem selectedNativeUV_vacuum_eventually_ne_zero
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ d > 0, ∃ L₀ : ℝ, ∀ (i : W.weights × DressedSourceParameter s.val b)
        (g : ℂ), ‖g‖ ≤ d → ∀ L ≥ L₀,
      let D := packet7C3SelectedChart P i
      ∀ᶠ N : ℤ in atTop,
        scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian g L N) ≠ 0 := by
  let l := s.val / (4 * (1 + b * s.val))
  let K := Icc l (1 / 2)
  have hl : 0 < l := div_pos s.property (mul_pos (by norm_num)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg P.hb.le s.property.le)))
  have hpos : K ⊆ Ioi 0 := fun _ hw => hl.trans_le hw.1
  obtain ⟨ε, hε, H⟩ := nativeUVC3TopVacuum_ne_zero_on_compact K isCompact_Icc hpos
  have hs : 0 < s.val ^ 2 := pow_pos s.property 2
  refine ⟨ε * s.val ^ 2, mul_pos hε hs, max 1 l⁻¹, ?_⟩
  intro i g hg L hL₀ D
  let c := packet7InitialRadius D / 2
  have hcK : c ∈ K := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  have hL : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL₀)
  have hside : 1 ≤ c * L := by
    have H₀ : l⁻¹ ≤ L := (le_max_right _ _).trans hL₀
    rw [inv_eq_one_div] at H₀
    exact ((div_le_iff₀ hl).mp H₀).trans (by
      rw [mul_comm L l]
      exact mul_le_mul_of_nonneg_right hcK.1 hL.le)
  have hu : ‖g / ((packet7C3Parameters D).discriminant : ℂ)‖ ≤ ε :=
    (norm_selected_div_discriminant_le P i g).trans ((div_le_iff₀ hs).2 hg)
  obtain ⟨hc, k, hk, t, ht⟩ := packet7C3_selectedTopCarrier D
  let hT : Fact (0 < c * L) := ⟨mul_pos hc hL⟩
  filter_upwards [eventually_ge_atTop (k + 2)] with N hN
  let M := (N - k - 1).toNat
  have hM : (M : ℤ) = N - k - 1 := Int.toNat_of_nonneg (by omega)
  have hM' : 1 ≤ M := by omega
  have he : N = (M : ℤ) + k + 1 := by omega
  rw [he, packet7C3WardUVVacuum_eq_transported D L hL k hc hk t M hM' (ht L hL M) g]
  exact H ⟨c, hcK⟩ (c * L) (mul_pos hc hL) hside t M _ hu

end TiltedIsing.Impl.Reference.Packet7R1
