-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawUnitStep
public import TiltedIsing.Impl.RG.WardFixedPlaneRawOrderSplit
public import TiltedIsing.Impl.RG.WardFixedPlaneRawPlaneReserve

/-! # The raw fixed-plane joint mass before the cutoff limit -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger.Raw

open TiltedIsing.Impl.Reference

set_option backward.isDefEq.respectTransparency false in
/-- The same fixed plane supplies the full positive-order cutoff mass
uniformly in width and dilation with constants chosen before the period. -/
theorem wardFixedPlane_rawCutoff_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hp : K ⊆ Ioi 0) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ κ : ℝ, 0 ≤ κ → κ ≤ δ → ∃ R > 0, ∃ J > 0, ∃ w > 0,
    ∀ (a : ℝ) (ha : a ∈ K) (L : ℝ) (hL : 0 < L), 1 ≤ L → 1 ≤ a*L →
    ∀ t : NativeUVC3TopDilation,
      let T := a*L
      let ht := mul_pos (hp ha) hL
      letI : Fact (0 < T) := ⟨ht⟩
      let A n f (hf : 2 ≤ f) (β : Fin f → Bool × Bool) r :=
        nativeUVC3TopCoefficient T a ht (hp ha) t 0 n r Fin.elim0 β (.inl ⟨0, by omega⟩)
      let B n f (_ : 2 ≤ f) (β : Fin f → Bool × Bool) r :=
        nativeUVC3TopPlaneCoefficient (r := r) t a 0 n Fin.elim0 β (.inl ⟨0, by omega⟩)
      let V n f := if hf : 2 ≤ f then
        ∑' r : ℕ, ENNReal.ofReal (R^r) *
          ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T κ x
            ∂(A n f hf β (r+1)-B n f hf β (r+1)).variation
        else 0
      ∀ᶠ n in atTop, (∑' f, ENNReal.ofReal ((ρ*2)^f) * V n f) ≤
        ENNReal.ofReal (J*Real.exp (-w*√L)) := by
  obtain ⟨δp, hδp, Hplane⟩ := wardFixedPlane_rawPlaneReserve_on_compact K hK hp
  obtain ⟨Rmax,hRmax,C,hC,Hplane⟩ := Hplane ρ hρ
  obtain ⟨δg,hδg,Htail⟩ := wrappedTail_on_compact K hK hp Rmax hRmax
  obtain ⟨a₀, ha₀, Hmin⟩ : ∃ x > 0, ∀ a ∈ K, x ≤ a := by
    by_cases hne : K.Nonempty
    · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne continuous_id.continuousOn
      exact ⟨x, hp hx, fun _ hy => hmin hy⟩
    · exact ⟨1, zero_lt_one, fun a hm => (hne ⟨a,hm⟩).elim⟩
  refine ⟨min δg (δp/2), lt_min hδg (half_pos hδp), ?_⟩
  intro κ hκ hκ'
  let η := δp-κ
  have hη : 0 < η := by
    have hh := hκ'.trans (min_le_right _ _)
    unfold η
    linarith
  obtain ⟨R,hR,hRR,J,hJ,w,hw,Htail⟩ := Htail κ ρ hκ (hκ'.trans (min_le_left _ _)) hρ.le
  let w' := min w (2*η*√(a₀/2))
  refine ⟨R,hR,J+2*C,by positivity,w',lt_min hw (by positivity),?_⟩
  intro a ha L hL hL₁ hside t T ht A B V
  letI : Fact (0 < T) := ⟨ht⟩
  have hwidth := Hmin a ha
  have hrate : w' ≤ min w (2*η*√(a/2)) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity))
  have hh := wardFixedPlane_rawCutoff_of_wrappedTail a L (hp ha) hL hL₁ t κ η ρ R J C w
    hκ hη hJ.le hC.le (Htail a ha L hL hside t)
    (Hplane ⟨a,ha⟩ t κ η (by unfold η; ring) R hR.le hRR)
  filter_upwards [hh] with n hn
  refine hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hrate (Real.sqrt_nonneg L)])

end TiltedIsing.Impl.RG.Weak51.WardMerger.Raw
