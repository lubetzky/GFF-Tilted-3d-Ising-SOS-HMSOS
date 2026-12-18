-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import Mathlib.Tactic

/-! # The incoming ordinary price is bounded uniformly in the period

At depth `p`, the kinetic branch-contact split of
`selectedPositionOrdinaryKineticTest_eq_branchError_add_contacts` is
controlled by the price `E_L` of the incoming ordinary torus words at an
engineering weight `A`. When the torus words converge to a plane family
in the comparison mass at a weight `ρ ≥ A` (`Comparison(p)`), the price
is eventually below the plane mass plus any `δ > 0` (degree reserve with
unit divisor and the triangle inequality against the plane, as in
`nativePositionTorusTrackSizeBoundsAt_of_planeComparison`). Consequently
the branch error, of order `1/T`, tends to zero, and any limit of the
raw kinetic contact series obeys the contact bound at the plane mass. -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- **The price at `A ≤ ρ` is eventually below the plane mass plus `δ`.**
For families converging to a plane family in the comparison mass at
weight `ρ`, the torus mass at any weight `A ≤ ρ` is eventually bounded by
the plane mass at `ρ` plus any prescribed `δ > 0`. -/
theorem nativeJetFamilyMassAt_price_eventually_le_of_comparison
    {α I : Type*} {l : Filter α} {m : ℕ} (f : I → ℕ) (hf : ∀ i, Even (f i))
    (hSlots : ∀ i, Nonempty (Fin (f i) ⊕ Fin m))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (T : α → ℝ) (κ ρ A R : ℝ)
    (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hAρ : A ≤ ρ)
    (U : α → ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (P : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hCmp : Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L - P)) l (𝓝 0))
    (δ : ℝ≥0∞) (hδ : 0 < δ) :
    ∀ᶠ L in l, nativeJetFamilyMassAt f (T L) κ A R R dirs (U L) ≤
      nativeJetPlaneFamilyMass f κ ρ R R dirs P + δ := by
  filter_upwards [hCmp.eventually (gt_mem_nhds hδ)] with L hL
  have hPlane := nativeJetFamilyMassAt_le_plane f hSlots (T L) κ ρ R R hκ dirs P
  unfold nativeJetFamilyMassAt at hL hPlane ⊢
  split
  · rename_i h
    have : Fact (0 < R * T L) := ⟨h⟩
    rw [dite_eq_left h] at hL hPlane
    have hRes := nativePosition_scaledInputFamilyMass_le_of_degreeReserve f hf dirs (T L) κ R A ρ
      hA (1 : ℂ) (by simpa using hAρ) (U L)
    simp only [one_pow, one_smul] at hRes
    have hTri := nativeJetFamilyMass_sub_le f (T L) κ ρ R R dirs (U L) P 0
    simp only [Pi.zero_apply, sub_zero] at hTri
    calc
      _ ≤ nativeJetFamilyMass f (T L) κ ρ R R dirs (U L) := hRes
      _ ≤ _ := hTri
      _ ≤ δ + nativeJetPlaneFamilyMass f κ ρ R R dirs P := add_le_add hL.le hPlane
      _ = _ := add_comm _ _
  · exact bot_le

/-- The engineering prices `e` of the kinetic branch-contact split, summed
over the incoming ordinary words, are the ordinary family mass at the
price weight. -/
theorem tsum_ordinaryEngineeringPrice_eq_nativeJetFamilyMass
    {I : Type*} (f : I → ℕ) (T κ A R : ℝ) [Fact (0 < R*T)]
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin 0) → ℝ × ℝ) ℂ) :
    (∑' i, ENNReal.ofReal (A^(f i) * (Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i)) / R^2) *
        ∫⁻ y, referenceUV_torusSteinerWeight (R*T) κ (fun l => R • y l) ∂(U i).variation) =
      nativeJetFamilyMass f T κ A R R dirs U := rfl

/-- **The branch error vanishes.** A complex quantity bounded by
`sqrtDisc · 2π/(T (R/2) ρ²)` times fixed finite constants and an eventually
bounded budget tends to zero as the period tends to infinity. -/
theorem tendsto_zero_of_enorm_le_inversePeriod
    {α : Type*} {l : Filter α} {X : α → ℂ} {T : α → ℝ} (hT : Tendsto T l atTop)
    (Δ R ρ : ℝ) (hR : 0 < R) (hρ : 0 < ρ) (K₁ K₂ B₀ : ℝ≥0∞) (hK₁ : K₁ ≠ ⊤) (hK₂ : K₂ ≠ ⊤)
    (hB₀ : B₀ ≠ ⊤) (B : α → ℝ≥0∞) (hB : ∀ᶠ L in l, B L ≤ B₀)
    (hX : ∀ᶠ L in l, ‖X L‖ₑ ≤
      ENNReal.ofReal (Δ * (2 * Real.pi / (T L * (R/2) * ρ^2))) * K₁ * K₂ * B L) :
    Tendsto X l (𝓝 0) := by
  rw [tendsto_zero_iff_enorm_tendsto_zero]
  have hk : 0 < R/2 * ρ^2 := by positivity
  have hReal : Tendsto (fun L => Δ * (2 * Real.pi / (T L * (R/2) * ρ^2))) l (𝓝 0) := by
    have h := (tendsto_const_nhds (x := 2 * Real.pi)).div_atTop (hT.atTop_mul_const hk)
    have h' := h.const_mul Δ
    rw [mul_zero] at h'
    refine h'.congr fun L => ?_
    rw [mul_assoc (T L)]
  have hOf : Tendsto (fun L => ENNReal.ofReal (Δ * (2 * Real.pi / (T L * (R/2) * ρ^2)))) l
      (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hReal
  have hUpper : Tendsto (fun L => ENNReal.ofReal (Δ * (2 * Real.pi / (T L * (R/2) * ρ^2))) *
      K₁ * K₂ * B₀) l (𝓝 0) := by
    have h1 := ENNReal.Tendsto.mul_const hOf (Or.inr hK₁)
    rw [zero_mul] at h1
    have h2 := ENNReal.Tendsto.mul_const h1 (Or.inr hK₂)
    rw [zero_mul] at h2
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hB₀)
    rwa [zero_mul] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hX, hB] with L hXL hBL
  exact hXL.trans (mul_le_mul' le_rfl hBL)

/-- **The size of a limit of the contact series.** If a complex quantity
converges, and is eventually bounded by `K · R²(N E + 8 θ E²)` in a price
`E` that is eventually below `M + δ` for every `δ > 0`, then its limit obeys
the same bound at `E = M`. -/
theorem enorm_le_of_tendsto_of_priceBound
    {α : Type*} {l : Filter α} [l.NeBot] {Y : α → ℂ} {h : ℂ} (hY : Tendsto Y l (𝓝 h))
    (K : ℝ≥0∞) (hK : K ≠ ⊤) (r2 n t : ℝ) (E : α → ℝ≥0∞) (M : ℝ≥0∞) (hM : M ≠ ⊤)
    (hE : ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ L in l, E L ≤ M + δ)
    (hYb : ∀ᶠ L in l, ‖Y L‖ₑ ≤
      K * (ENNReal.ofReal r2 * (ENNReal.ofReal n * E L + 8 * ENNReal.ofReal t * E L * E L))) :
    ‖h‖ₑ ≤ K * (ENNReal.ofReal r2 * (ENNReal.ofReal n * M + 8 * ENNReal.ofReal t * M * M)) := by
  let G (x : ℝ≥0∞) : ℝ≥0∞ :=
    K * (ENNReal.ofReal r2 * (ENNReal.ofReal n * x + 8 * ENNReal.ofReal t * x * x))
  have hG : Monotone G := fun x y hxy => by
    dsimp only [G]
    gcongr
  have hδ (δ : ℝ≥0∞) (hδ : 0 < δ) : ‖h‖ₑ ≤ G (M + δ) := by
    refine le_of_tendsto hY.enorm ?_
    filter_upwards [hYb, hE δ hδ] with L hYL hEL
    exact hYL.trans (hG hEL)
  have hx : Tendsto (fun k : ℕ => M + (k : ℝ≥0∞)⁻¹) atTop (𝓝 M) := by
    simpa using (tendsto_const_nhds (x := M)).add ENNReal.tendsto_inv_nat_nhds_zero
  have hTop : (8 : ℝ≥0∞) * ENNReal.ofReal t ≠ ⊤ := by finiteness
  have hlin := ENNReal.Tendsto.const_mul hx (Or.inr (ENNReal.ofReal_ne_top (r := n)))
  have hq1 := ENNReal.Tendsto.const_mul hx (Or.inr hTop)
  have hq := ENNReal.Tendsto.mul hq1 (Or.inr hM) hx
    (Or.inr (ENNReal.mul_ne_top hTop hM))
  have hsum := hlin.add hq
  have hr := ENNReal.Tendsto.const_mul hsum (Or.inr (ENNReal.ofReal_ne_top (r := r2)))
  have hfin := ENNReal.Tendsto.const_mul hr (Or.inr hK)
  refine ge_of_tendsto' hfin fun k => ?_
  exact hδ _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k))

end TiltedIsing.Impl.Reference.Packet7R1
