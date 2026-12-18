-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthCoefficientTransfer
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarryAssembly

/-! # Planar limit of the shell increment on the pinned measure chart

At fixed finite upper band, the grouped single-input and nonlinear shell
contractions of the periodized Gaussian converge together in variation.
The two consecutive lower cutoffs can straddle zero or lie below zero.
-/

public section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The torus shell increment, written as incoming contractions on the
pinned chart, converges in total variation to the difference of the two
actual planar coefficients. The subtraction of the single-input carry
takes place before variation. -/
theorem referencePlanar_widthShellIncrement_contractions_tendsto
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    Tendsto (fun k =>
      let T := referencePlanar_side k / w
      let hT := div_pos (referencePlanar_side_pos k) hw
      let L := w * T
      let hL := mul_pos hw hT
      letI : Fact (0 < L) := ⟨hL⟩
      let v := referencePlanar_widthTorusPotential T w hT hw
      ((referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+n) j -
        referencePlanar_widthCoefficient (r := r) w χ α h n j) -
          ((referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u α j -
            referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u α j) +
            referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u α j)).variation
        univ) atTop (𝓝 0) := by
  have hM' : h - 1 + ((1 + n : ℕ) : ℤ) ≤ M := by omega
  let P₁ := referencePlanar_widthCoefficient (r := r) w χ α (h-1) (1+n) j
  let P₀ := referencePlanar_widthCoefficient (r := r) w χ α h n j
  let Q (k : ℕ) (l : ℤ) (m : ℕ) :=
    referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
      (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
      (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
        (div_pos (referencePlanar_side_pos k) hw) hw) χ α M l m j
  have h₁ := referencePlanar_widthCoefficient_tendsto (r := r) w hw M (h-1) (1+n) hM' χ α j
  have h₀ := referencePlanar_widthCoefficient_tendsto (r := r) w hw M h n hM χ α j
  have hc : Tendsto (fun k => ((P₁-P₀)-(Q k (h-1) (1+n)-Q k h n)).variation univ)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using h₁.add h₀) (fun _ => zero_le) (fun k => ?_)
    rw [sub_sub_sub_comm]
    exact VectorMeasure.variation_sub_le univ
  obtain ⟨_, _, _, _, _, _, hv⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  refine hc.congr' ?_
  filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
  let T := referencePlanar_side k / w
  have hT : 0 < T := div_pos (referencePlanar_side_pos k) hw
  have hL : 0 < w*T := mul_pos hw hT
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Fact (0 < w*T) := ⟨hL⟩
  have hside : 1 ≤ T := (one_le_div hw).2 hk
  have he := referenceUV_torusCoefficient_shellIncrement_eq (r := r) (w*T) hL M h n
    hM _ (hv T hT hside).continuous χ u α j
  dsimp only [Q, T] at he ⊢
  rw [he]

end TiltedIsing.Impl.RG
