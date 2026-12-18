-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardFixedPlaneRawCutoffMass
public import TiltedIsing.Impl.RG.WardFixedPlanePositiveNormalization
public import TiltedIsing.Impl.RG.WardFixedPlanePositiveCutoff
public import TiltedIsing.Impl.Reference.SelectedOrdinaryUVEndpoint
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness

/-! # Fixed-plane mass for the actual selected positive orders -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference Packet7R1

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-plane cutoff estimate passes to the selected positive
orders on a common disc. The torus family comes with its native cutoff
limit for each order. -/
theorem selectedWardFixedPlane_orders_le
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {u : ℝ // 0 < u}}
    (P : VacuumPacketOneMember W support s b) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ κ₀ > 0, ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
    ∃ d > 0, ∃ J > 0, ∃ w > 0,
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < d →
    ∀ (L : ℝ) (hL : 0 < L), 1 ≤ L →
      let D := packet7C3SelectedChart P i
      let a := packet7InitialRadius D/2
      let T := a*L
      let z := nativeStepRatio D g 0
      let γ := g / ((packet7C3Parameters D).discriminant : ℂ)
      ∀ hSide : 1 ≤ T,
      letI : Fact (0 < T) := ⟨zero_lt_one.trans_le hSide⟩
      ∃ U : (f : ℕ) → 2 ≤ f → (Fin f → Bool × Bool) → ℕ →
          VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ,
      (∀ f hf β r, Tendsto (fun n => VectorMeasure.etvDist (U f hf β r)
        (nativeUVC3TopCoefficient T a (zero_lt_one.trans_le hSide) (packet7C3PositionScale_pos D)
          Raw.unitTop 0 n r Fin.elim0 β (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) ∧
      let M (f : ℕ) := if hf : 2 ≤ f then
        ∑' r : ℕ, ‖(1+z)⁻¹ ^ (f/2) * γ^(r+1)‖ₑ *
          ∑ β, (∫⁻ x, referenceUV_torusSteinerWeight T κ x
            ∂(U f hf β (r+1)-selectedOrdinaryUVOrders P i f hf β (r+1)).variation)
        else 0
      (∑' f, ENNReal.ofReal (ρ^f) * M f) ≤
        ENNReal.ofReal (J*‖g‖*Real.exp (-w*√L)) := by
  classical
  let lo := s.val / (4 * (1 + b*s.val))
  have hlo : 0 < lo := div_pos s.property (by positivity [P.hb.le, s.property.le])
  let K := Icc lo (1/2 : ℝ)
  have hp : K ⊆ Ioi 0 := fun _ ha => hlo.trans_le ha.1
  obtain ⟨κ₀,hκ₀,Hraw⟩ := Raw.wardFixedPlane_rawCutoff_on_compact K isCompact_Icc hp ρ hρ
  refine ⟨κ₀,hκ₀,?_⟩
  intro κ hκ hκ₀'
  obtain ⟨R,hR,J,hJ,w,hw,Hraw⟩ := Hraw κ hκ hκ₀'
  obtain ⟨d,hd,Hnorm⟩ := selectedWardFixedPlane_positiveCutoff_of_radiusMass P ρ R hρ.le hR
  refine ⟨d,hd,J/(s.val^2),div_pos hJ (pow_pos s.property 2),w,hw,?_⟩
  intro i g hg L hL hL₁ D a T z γ hSide
  let hT := zero_lt_one.trans_le hSide
  letI : Fact (0 < T) := ⟨hT⟩
  let width : K := ⟨a, (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2⟩
  let period : Ici (1 : ℝ) := ⟨T,hSide⟩
  let hq := (selectedNativeUV_positivePlaneMass P 1 one_pos).choose_spec.2
  let hd₀ := hq.choose_spec.2
  let hC := hd₀.choose_spec.2
  let V := selectedOrdinaryUVOrders P i
  let A (n f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :=
    nativeUVC3TopCoefficient T a hT (hp width.property) Raw.unitTop 0 n r Fin.elim0 β (.inl ⟨0, by omega⟩)
  let B (n f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :=
    nativeUVC3TopPlaneCoefficient (r := r) Raw.unitTop a 0 n Fin.elim0 β (.inl ⟨0, by omega⟩)
  have hlim (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) :=
    hC.choose_spec.2.choose_spec.1 f 0 hf Fin.elim0 β
  choose U cap rad hcap hrad hCut hVol _ using hlim
  let U₀ (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) := U f hf β width period
  have hU (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
      Tendsto (fun n => VectorMeasure.etvDist (U₀ f hf β r) (A n f hf β r)) atTop (𝓝 0) :=
    packet7C3Seed_orderCutoff_tendsto_of_geometric (U₀ f hf β) (fun n r => A n f hf β r)
      (hrad f hf β) (hcap f hf β) (hCut f hf β width period Raw.unitTop) r
  have hV (f : ℕ) (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ) :
      Tendsto (fun n => VectorMeasure.etvDist (V f hf β (r+1)) (B n f hf β (r+1))) atTop (𝓝 0) := by
    let j : Fin f ⊕ Fin 0 := .inl ⟨0, by omega⟩
    let C (S : Ici (1 : ℝ)) (n : ℕ) :=
      let hS := zero_lt_one.trans_le S.property
      letI : Fact (0 < S.val) := ⟨hS⟩
      nativeUVC3TopCoefficient S a hS (hp width.property) Raw.unitTop 0 n (r+1) Fin.elim0 β j
    let X (S : Ici (1 : ℝ)) := U f hf β width S (r+1)
    let D := cap f hf β / (rad f hf β)^(r+1)
    have hD : D ≠ ⊤ := ENNReal.div_ne_top (hcap f hf β) (pow_ne_zero _ (hrad f hf β).ne')
    letI : Nonempty (Ici (1 : ℝ)) := ⟨⟨1, le_rfl⟩⟩
    apply wardFixedPlane_cutoff_tendsto_of_geometric (l := (atTop : Filter (Ici (1 : ℝ)))) C X (fun n => B n f hf β (r+1))
      (V f hf β (r+1)) D (3/4) hD (by norm_num [ENNReal.div_lt_iff])
    · intro S n
      rw [VectorMeasure.etvDist_comm]
      have hh := (ENNReal.le_tsum (r+1)).trans (hCut f hf β width S Raw.unitTop n)
      calc
        _ ≤ (cap f hf β * (3/4 : ℝ≥0∞)^n) / (rad f hf β)^(r+1) :=
          (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ (hrad f hf β).ne'))
            (Or.inr (ENNReal.mul_ne_top (hcap f hf β) (by finiteness)))).mpr (by
              rw [mul_comm]
              exact hh)
        _ = _ := by
          simp only [D, div_eq_mul_inv]
          ac_rfl
    · intro n ε hε
      obtain ⟨S₀, HS₀⟩ := nativeUVC3TopCoefficient_volume_on_interval (r := r+1)
        (hp width.property) le_rfl Raw.unitTop 0 n (Nat.zero_le _) Fin.elim0 β j ε hε
      filter_upwards [eventually_ge_atTop (⟨max 1 S₀, le_max_left _ _⟩ : Ici (1 : ℝ))] with S hS
      have hS₀ : S₀ ≤ S.val := (le_max_right _ _).trans hS
      have hS' := zero_lt_one.trans_le S.property
      letI : Fact (0 < S.val) := ⟨hS'⟩
      exact (HS₀ S hS' hS₀ a ⟨le_rfl,le_rfl⟩).le
    · exact ENNReal.tendsto_nhds_zero.mpr fun δ hδ => (hVol f hf β (r+1) δ hδ).mono fun _ hh => hh width
  refine ⟨U₀, hU, ?_⟩
  apply wardFixedPlane_positiveOrders_of_cutoff T κ ρ (J/(s.val^2)) w L g z γ U₀ V A B
    (fun f hf β r => hU f hf β (r+1)) hV
  exact Hnorm i g hg L κ J w hL A B
    (Hraw a width.property L hL hL₁ hSide Raw.unitTop)

end TiltedIsing.Impl.RG.Weak51.WardMerger
