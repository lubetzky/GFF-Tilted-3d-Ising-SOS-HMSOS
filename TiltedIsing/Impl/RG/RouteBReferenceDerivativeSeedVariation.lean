-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
import all TiltedIsing.Impl.Reference.PositionShellMassLimit
import TiltedIsing.Impl.Reference.PositionOrdinaryZeroSeed
import TiltedIsing.Impl.Reference.SelectedOrdinaryPlaneInput
public import TiltedIsing.Impl.RG.ReferencePlanarQuotientSteiner
import Mathlib.Tactic

/-! # Weighted comparison of the bare UV orders -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- At depth zero, convergence of every bare row in variation and a
summable torus bound at a stronger spatial price give convergence of
the full signed difference at half that price. The plane bound follows
from the same torus envelope. -/
theorem packet9RouteB_seedBareMass_tendsto_zero_of_envelope {I : Type*}
    (f : I → ℕ) (hp : ∀ i, 0 < f i) {t κ ρ : ℝ}
    (ht : 0 < t) (hκ : 0 < κ) (hρ : 1 ≤ ρ)
    (U : ℝ → (i : I) → VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (V : (i : I) → VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (M : I → ℝ≥0∞) (hM : (∑' i, M i) < ⊤)
    (hlim : ∀ i, Tendsto (fun L => VectorMeasure.etvDist (U L i) (V i)) atTop (𝓝 0))
    (hMass : ∀ (L : ℝ) (hL : 1 ≤ t*L) (i : I),
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      ENNReal.ofReal (ρ^(f i)) *
        (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L i).variation) ≤ M i) :
    (∀ i, ENNReal.ofReal (ρ^(f i)) *
      (∫⁻ x, referencePlanar_steinerWeight (κ/2) x ∂(V i).variation) ≤ M i) ∧
    Tendsto (fun L : ℝ => if hL : 1 ≤ t*L then
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      ∑' i, ENNReal.ofReal (ρ^(f i)) *
        (∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L i - V i).variation)
      else 0) atTop (𝓝 0) := by
  classical
  let price (i : I) := ENNReal.ofReal (ρ^(f i))
  have hFinite (i : I) : M i < ⊤ := (ENNReal.le_tsum i).trans_lt hM
  have hPlane (i : I) :
      price i * (∫⁻ x, referencePlanar_steinerWeight κ x ∂(V i).variation) ≤ M i := by
    letI : Nonempty (Fin (f i) ⊕ Fin 0) := ⟨.inl ⟨0,hp i⟩⟩
    exact receivingPlane_steinerMass_le_of_tendsto ht hκ.le (fun L => U L i) (V i)
      (hlim i) _ _ ENNReal.ofReal_ne_top (fun L hL => hMass L hL i)
  have hStrong (L : ℝ) (hL : 1 ≤ t*L) (i : I) :
      letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
      price i * (∫⁻ x, referenceUV_torusSteinerWeight (t*L) κ x ∂(U L i - V i).variation) ≤
        M i + M i := by
    letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
    letI : Nonempty (Fin (f i) ⊕ Fin 0) := ⟨.inl ⟨0,hp i⟩⟩
    let w := referenceUV_torusSteinerWeight (I := Fin (f i) ⊕ Fin 0) (t*L) κ
    calc
      _ ≤ price i * (∫⁻ x, w x ∂((U L i).variation + (V i).variation)) :=
        mul_le_mul' le_rfl (lintegral_mono' VectorMeasure.variation_sub_le le_rfl)
      _ = price i * (∫⁻ x, w x ∂(U L i).variation) +
          price i * (∫⁻ x, w x ∂(V i).variation) := by rw [lintegral_add_measure, mul_add]
      _ ≤ _ := add_le_add (hMass L hL i) <|
        (mul_le_mul' le_rfl (lintegral_mono (referencePlanar_torusSteinerWeight_le_planar
          (t*L) κ hκ.le))).trans (hPlane i)
  let W (L : ℝ) (i : I) := if hL : 1 ≤ t*L then
    letI : Fact (0 < t*L) := ⟨zero_lt_one.trans_le hL⟩
    ∫⁻ x, referenceUV_torusSteinerWeight (t*L) (κ/2) x ∂(U L i - V i).variation
    else 0
  have hW (i : I) : Tendsto (fun L => W L i) atTop (𝓝 0) := by
    letI : Nonempty (Fin (f i) ⊕ Fin 0) := ⟨.inl ⟨0,hp i⟩⟩
    have hprice : 1 ≤ price i := ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal (one_le_pow₀ hρ)
    exact steinerVariation_half_tendsto ht hκ (fun L => U L i) (V i) (hlim i)
      (M i + M i) (ENNReal.add_ne_top.mpr ⟨(hFinite i).ne, (hFinite i).ne⟩)
      (fun L hL => (le_mul_of_one_le_left' hprice).trans (hStrong L hL i))
  have hBound (L : ℝ) (i : I) : price i * W L i ≤ M i + M i := by
    unfold W
    split
    · rename_i hL
      refine (mul_le_mul' le_rfl (lintegral_mono fun x => ?_)).trans (hStrong L hL i)
      letI : Nonempty (Fin (f i) ⊕ Fin 0) := ⟨.inl ⟨0,hp i⟩⟩
      unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
      apply ENNReal.ofReal_le_ofReal
      gcongr
      · exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
      · linarith
    · rw [mul_zero]
      exact bot_le
  have hSum : (∑' i, (M i + M i)) < ⊤ := by
    rw [ENNReal.tsum_add]
    exact ENNReal.add_lt_top.mpr ⟨hM,hM⟩
  constructor
  · intro i
    letI : Nonempty (Fin (f i) ⊕ Fin 0) := ⟨.inl ⟨0,hp i⟩⟩
    exact (mul_le_mul' le_rfl (lintegral_mono fun x =>
      referencePlanar_steinerWeight_mono_parameter κ (κ/2) (by linarith) x)).trans (hPlane i)
  · refine (tendsto_massSum_zero_of_envelope (fun L i => price i * W L i)
      (fun i => M i + M i) hSum (Eventually.of_forall hBound) (fun i => ?_)).congr ?_
    · simpa only [mul_zero] using ENNReal.Tendsto.const_mul (hW i) (a := price i)
        (Or.inr ENNReal.ofReal_ne_top)
    · intro L
      by_cases hL : 1 ≤ t*L <;> simp [W, hL, price]

end TiltedIsing.Impl.Reference.Packet7R1
