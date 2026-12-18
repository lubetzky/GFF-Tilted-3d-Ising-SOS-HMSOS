-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT20UVKineticSeries
public import TiltedIsing.Impl.Reference.GMT20UVKineticMatching
import Mathlib.Tactic

/-! # The native four-mode restart and its matched planar coefficients -/

public section

namespace TiltedIsing.Impl.Reference

open GMT20Parameters TwoBlock TiltedIsing.Impl.RG MeasureTheory Filter Set
open scoped ENNReal Topology

private theorem signedMesh_hasSum
    (L : ℝ) (V : Alg (irDim 2 L))
    (T₁ T₂ : ℕ → VectorMeasure (ℝ × ℝ) ℂ) (c : ℕ → ℂ)
    (h : ∀ n, n = (0,0) ∨ n = (-1,0) ∨ n = (0,-1) ∨ n = (-1,-1) →
      HasSum (fun r => c r * (twoPointFourier (T₁ r) (adaptedMode L n) -
        twoPointFourier (T₂ r) (-adaptedMode L n))) (twoPointKernel 2 L V n 1)) :
    HasSum (fun r => c r * (twoPointFourierMeshTwo L (T₁ r) + twoPointFourierMeshTwo L (T₂ r)))
      ((finiteLocalValues 2 L V).grad 1).2 := by
  have h₁ := h (0,0) (Or.inl rfl)
  have h₂ := h (0,-1) (Or.inr (Or.inr (Or.inl rfl)))
  have h₃ := h (-1,0) (Or.inr (Or.inl rfl))
  have h₄ := h (-1,-1) (Or.inr (Or.inr (Or.inr rfl)))
  have hreflect (n : ℤ × ℤ) : -adaptedMode L n = adaptedMode L (-n.1-1, -n.2-1) := by
    ext <;> simp only [adaptedMode, Prod.fst_neg, Prod.snd_neg] <;> push_cast <;> ring
  have hSum := (((h₁.sub h₂).add h₃).sub h₄).mul_left ((L : ℂ) / (4 * Real.pi))
  refine hSum.congr_fun fun r => ?_
  simp only [twoPointFourierMeshTwo, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, hreflect]
  norm_num
  ring

/-- The actual UV restart on the large real periods has a signed
four-mode series. The orderwise planar comparator is chosen before the
period and the torus measures in the error estimate are the same ones
as in the series. -/
theorem gmt20NativeUVWidthGaussian_gradTwo_hasSum_with_planarMatching
    (α₁ α₂ β₁ β₂ Z : ℝ) (hΔ : 0 < α₁ * β₂ - α₂ * β₁) (hZ : 0 < Z)
    (w : ℝ) (hw : 0 < w) :
    ∃ R > (0 : ℝ), ∃ γ > (0 : ℝ), ∃ d > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      let D := fun y : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => y (.inl 1) - y (.inl 0)
      let b₁ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 0))
      let b₂ : Fin 2 → Bool × Bool := fun i => (true, decide (i = 1))
      ∃ A : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
        (∀ r β, IsFiniteMeasure (A r β).variation ∧
          Integrable (fun x : ℝ × ℝ => ‖x‖^2) ((A r β).map D).variation ∧
          Tendsto (fun N : ℕ => (A r β -
            referencePlanar_widthCoefficient (r := r+1) w Fin.elim0 β 0 N (.inl 0)).variation univ)
              atTop (𝓝 0)) ∧
        ∀ (s : ℝ) (hs : 0 < s), 1 ≤ s → 1 ≤ w*s → Real.pi ≤ w*s → ∀ g : ℂ, ‖g‖ < R →
          let L := w*s
          let P := gmt20ProjectParameters α₁ α₂ β₁ β₂ Z hΔ hZ
          let v := gmt20NativeUVWidthGaussian w hw
          let V := gmt20NativeUVRestart P gmt20ProjectNativeUVProfile 2 v g L
          ∃ T : ℕ → (Fin 2 → Bool × Bool) → VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ,
            HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) * (P.sqrtDisc : ℂ) *
              (twoPointFourierMeshTwo L ((T r b₁).map D) + twoPointFourierMeshTwo L ((T r b₂).map D)))
              ((finiteLocalValues 2 L V).grad 1).2 ∧
            ∀ r β, ‖twoPointFourierMeshTwo L ((T r β).map D) -
              twoPointFourierMeshTwo L ((A r β).map D)‖ ≤
                (L / Real.pi) * ((B / γ^(r+1)) * Real.exp (-d*√L)) := by
  obtain ⟨R, hR, Hker⟩ := gmt20NativeUVWidthGaussian_twoPointKernel_hasSum_of_cutoffLimits
    α₁ α₂ β₁ β₂ Z hΔ hZ w hw
  obtain ⟨γ,hγ,d,hd,B,hB,Hmatch⟩ := gmt20UVMatchingFourierMesh_order w hw
  refine ⟨R,hR,γ,hγ,d,hd,B,hB,?_⟩
  intro D b₁ b₂
  choose A hAf hAM hAC hAT using fun r β => Hmatch (r+1) (Nat.succ_pos r) β
  refine ⟨A,fun r β => ⟨hAf r β,hAM r β,hAC r β⟩,?_⟩
  intro s hs hs₁ hL₁ hπ g hg L P v V
  have hL : 0 < L := mul_pos hw hs
  have hratio : Real.pi / L ≤ 1 := (div_le_one hL).mpr hπ
  have hsq : 2 * (Real.pi / L)^2 < (2 : ℝ)^2 := by
    have hx := pow_le_pow_left₀ (by positivity : 0 ≤ Real.pi / L) hratio 2
    simp only [one_pow] at hx
    exact (mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)).trans_lt (by norm_num)
  choose T hTf hTC hTD using fun r β => hAT r β s hs hs₁ hL₁
  refine ⟨T,?_ ,hTD⟩
  apply signedMesh_hasSum
  intro n hn
  exact Hker s hs hs₁ hL₁ g hg T hTf hTC _ (minimalModes_mem 2 hL (by norm_num) hsq n hn)

end TiltedIsing.Impl.Reference

