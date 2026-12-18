-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryDilation
import TiltedIsing.Impl.Reference.NativeUVInputC3TopDisplacementMoment
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.NativeUVInputC3TopSpatialReserve
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOneSourceBudget

/-! # A compact-width mass bound for the full ordinary window seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters

/-- The projected ordinary window seed in canonical units inherits the
prescribed degree and coupling-order weights of the C.3 endpoint. The
spatial exponent precedes the degree weight. The same period and cutoff
tail works at every positive order, even degree, colour and pin. The field
conversion stays explicit in the bound. -/
theorem finiteWindow_ordinarySeedMass_withSpatialReserve_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ κ > 0, ∀ a : ℝ, 0 < a → ∃ γ > 0, ∃ C > 0,
      ∀ D : AdaptedInfraredCutoffData, packet7InitialRadius D / 2 ∈ K →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          ∀ (r f : ℕ), 0 < r → 2 ≤ f → Even f →
          ∀ (β : Fin f → Bool × Bool) (o : Slots f 0),
          let s := packet7InitialRadius D / 2
          let T := s * L
          letI : Fact (0 < T) := ⟨mul_pos (Packet7R1.packet7InitialRadius_half_pos D) hL⟩
          let b := (packet7C3Parameters D).sqrtDisc
          let d := (-(s / b)) ^ ((4*r-f)/2) * ((s^2)^r * (s⁻¹^2)^(2*r-1))
          let μ := (lift ⟨D,L,hL,N⟩ r Fin.elim0 β o).torus.map (fun x => s • x)
          ENNReal.ofReal (a^f * γ^r) *
            (∫⁻ x, referenceUV_torusSteinerWeight T κ x ∂μ.variation) ≤
            ‖d‖ₑ * ENNReal.ofReal C := by
  obtain ⟨κ,hκ,Hnative⟩ := nativeUVC3Top_nativeEndpoint_withSpatialReserve_on_compact K hK hpos
  refine ⟨κ/2,half_pos hκ,?_⟩
  intro a ha
  obtain ⟨b,hb,γ,hγ,C,hC,H⟩ := Hnative a ha
  refine ⟨γ,hγ,C,hC,?_⟩
  intro D hWidth
  let s := packet7InitialRadius D / 2
  have hs : 0 < s := hpos hWidth
  obtain ⟨_, k,hk,top,htop⟩ := packet7C3_selectedTopCarrier D
  filter_upwards [eventually_ge_atTop (max 1 s⁻¹)] with L hLarge
  intro hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hLarge
  have hT₁ : 1 ≤ s*L := by
    have hh := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hLarge) hs.le
    rwa [mul_inv_cancel₀ hs.ne'] at hh
  filter_upwards [eventually_ge_atTop ((k+2).toNat)] with N hN r f hr hf he β o
  intro s' T b' d μ
  have hT : 0 < T := mul_pos hs hL
  letI : Fact (0 < T) := ⟨hT⟩
  letI : Nonempty (Fin (r+0)) := ⟨⟨0,by simpa only [Nat.add_zero] using hr⟩⟩
  let n := ((N : ℤ)-k-1).toNat
  have hn : 1 ≤ n := by dsimp [n]; omega
  have hcut : (N : ℤ) = (n : ℤ) + k + 1 := by dsimp [n]; omega
  have hTop (v : ℤ × ℤ) : (packet7C3Parameters D).uvCutoff L (N : ℤ) v =
      nativeUVC3TopCutoff T top n v := by
    rw [hcut]
    exact htop L hL n v
  let w : Window := ⟨D,L,hL,N⟩
  let ν (o : Slots f 0) :=
    nativeUVC3TopCoefficient T s hT hs top 0 n r Fin.elim0 β o
  have hd : μ = d • ν o :=
    finiteWindow_ordinaryTorus_map_smul w r hr he β o k top n hn hL₁ hT₁ hcut hk hTop
  obtain ⟨_,_,_,_,_,_,Hv⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv := (Hv T hT hT₁).continuous
  let V := nativeUVC3TopEndpointMass T s hT hs top n κ
  have hEnd := (H s hWidth T hT hT₁ top n).1
  change (∑' j : ℕ, ∑' m : ℕ, ENNReal.ofReal (a^j*b^m) *
    ∑' l : ℕ, ENNReal.ofReal (γ^l) * V j m l) ≤ ENNReal.ofReal C at hEnd
  have hPrice : ENNReal.ofReal (a^f * γ^r) * V f 0 r ≤ ENNReal.ofReal C := by
    have hfm := (ENNReal.le_tsum 0).trans ((ENNReal.le_tsum f).trans hEnd)
    simp only [pow_zero, mul_one] at hfm
    rw [ENNReal.ofReal_mul (pow_nonneg ha.le _), mul_assoc]
    exact (mul_le_mul' le_rfl (ENNReal.le_tsum r)).trans hfm
  let root : Slots f 0 := .inl ⟨0,zero_lt_two.trans_le hf⟩
  letI : Nonempty (Slots f 0) := ⟨root⟩
  have hRoot :
      (∫⁻ x, referenceUV_torusSteinerWeight T (κ/2) x ∂(ν root).variation) ≤ V f 0 r := by
    unfold V nativeUVC3TopEndpointMass
    rw [dite_eq_left hf]
    unfold nativeUVFamilyMass
    let F (χ : Fin 0 → Bool) (α : Fin f → Bool × Bool) :=
      ∫⁻ x, nativeUVWeight κ (referenceUV_toSquareTorus T ∘ x) ∂
        (nativeUVC3TopCoefficient T s hT hs top 0 n r χ α root).variation
    refine (lintegral_mono fun x => ?_).trans (show F Fin.elim0 β ≤ ∑ χ, ∑ α, F χ α from ?_)
    · simpa only [show 2*(κ/2) = κ by ring] using
        referenceUV_torusSteinerWeight_le_nativeUVWeight T (κ/2) (half_pos hκ).le x
    · exact (Finset.single_le_sum (f := F Fin.elim0) (fun _ _ => zero_le) (Finset.mem_univ β)).trans
        (Finset.single_le_sum (f := fun χ => ∑ α, F χ α) (fun _ _ => zero_le) (Finset.mem_univ Fin.elim0))
  have hAtPin :
      (∫⁻ x, referenceUV_torusSteinerWeight T (κ/2) x ∂(ν o).variation) ≤ V f 0 r := by
    unfold ν at hRoot ⊢
    rw [topCoefficient_steinerMass_reanchor T s hT hs top 0 n hv (κ/2) he Fin.elim0 β o root]
    exact hRoot
  rw [hd, VectorMeasure.variation_smul, lintegral_smul_measure]
  change ENNReal.ofReal (a^f * γ^r) *
    (‖d‖ₑ * (∫⁻ x, referenceUV_torusSteinerWeight T (κ/2) x ∂(ν o).variation)) ≤ _
  rw [mul_left_comm]
  exact mul_le_mul' le_rfl ((mul_le_mul' le_rfl hAtPin).trans hPrice)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
