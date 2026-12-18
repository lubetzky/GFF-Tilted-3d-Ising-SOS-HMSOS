-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowSuccessorSectorPrice

/-! # Joint colour selection for the outgoing variation bounds -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The three signed tables for one fixed allocation sector and colour.
The engineering price has a finite total before the two physical limits. -/
structure FiniteWindowSuccessorSectorPassage (D : AdaptedInfraredCutoffData)
    (j : ℕ) (κ κ' ρ : ℝ) (m : ℕ)
    (Signed : Window → (∀ q : SectorWord m, VM q.1 m) → Prop) where
  cutoff : {L : ℝ // 0 < L} → ℕ → ∀ q : SectorWord m, VM q.1 m
  physical : {L : ℝ // 0 < L} → ∀ q : SectorWord m, VM q.1 m
  plane : ∀ q : SectorWord m, VM q.1 m
  price : SectorWord m → ℝ≥0∞
  price_lt_top : (∑' q, price q) < ⊤
  plane_le : ∀ q,
    let R := ((2 : ℝ)^j)⁻¹ / 2
    nativeJetPlaneFamilyMass (fun _ : Unit => q.1) κ' ρ R R
      (fun _ => selectedPlaneDirections ∘ q.2.1) (fun _ => plane q) ≤ price q
  physical_rows :
    ∀ᶠ L : {L : ℝ // 0 < L} in comap Subtype.val atTop,
      let T := packet7InitialRadius D/2*L.val
      let R := ((2 : ℝ)^j)⁻¹ / 2
      letI : Fact (0 < R*T) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      (∀ q, 0 < q.1 → nativeJetMass T κ' ρ R R (selectedPlaneDirections ∘ q.2.1) (physical L q) ≤ price q) ∧
      (∀ᶠ N : ℕ in atTop, Signed ⟨D,L.val,L.property,N⟩ (cutoff L N) ∧
        ∀ q, 0 < q.1 → nativeJetMass T κ' ρ R R (selectedPlaneDirections ∘ q.2.1) (cutoff L N q) ≤ price q) ∧
      ∀ q, 0 < q.1 → Tendsto (fun N => VectorMeasure.etvDist (cutoff L N q) (physical L q)) atTop (𝓝 0)
  period_tendsto : ∀ q, Tendsto (fun L : {L : ℝ // 0 < L} =>
    let T := packet7InitialRadius D/2*L.val
    let R := ((2 : ℝ)^j)⁻¹ / 2
    letI : Fact (0 < R*T) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x) ∂(physical L q - plane q).variation)
      (comap Subtype.val atTop) (𝓝 0)

/-- The same period and cutoff tails suffice for the bounds and signed
grouping of every colour in a selected outgoing sector. -/
theorem FiniteWindowSuccessorSectorPassage.jointPrice {D : AdaptedInfraredCutoffData}
    {j : ℕ} {κ κ' ρ : ℝ} (hρ : 0 < ρ) {m : ℕ}
    {Signed : (Fin m → Fin 3) → Window → (∀ q : SectorWord m, VM q.1 m) → Prop}
    (S : ∀ col, FiniteWindowSuccessorSectorPassage D j κ κ' ρ m (Signed col)) :
    let R := ((2 : ℝ)^j)⁻¹ / 2
    let T (L : ℝ) := packet7InitialRadius D/2*L
    let tag (q : SectorWord m) : PlaneInputIndex := ⟨q.1,m,q.2⟩
    let Side := {L : ℝ // 0 < L}
    let ell : Filter Side := comap Subtype.val atTop
    let U (L : Side) (N : ℕ) (q : SectorWord m) := (S q.2.2).cutoff L N q
    let V (L : Side) (q : SectorWord m) := (S q.2.2).physical L q
    let Y (q : SectorWord m) := (S q.2.2).plane q
    let mass (η : ℝ) (L : Side) (q : SectorWord m) (μ : VM q.1 m) :=
      letI : Fact (0 < R*T L.val) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
        (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
      ∫⁻ x, referenceUV_torusSteinerWeight (R*T L.val) η (R • x) ∂μ.variation
    ∃ M : PlaneInputIndex → ℝ≥0∞, (∀ p, M p < ⊤) ∧
      (∑' p, envelopeActivity ρ 1 (j+1) M p) < ⊤ ∧
      (∀ q, (∫⁻ x, referencePlanar_steinerWeight κ' (R • x) ∂(Y q).variation) ≤ M (tag q)) ∧
      (∀ᶠ L in ell,
        (∀ q, 0 < q.1 → mass κ' L q (V L q) ≤ M (tag q)) ∧
        (∀ᶠ N : ℕ in atTop,
          (∀ col, Signed col ⟨D,L.val,L.property,N⟩ ((S col).cutoff L N)) ∧
          ∀ q, 0 < q.1 → mass κ' L q (U L N q) ≤ M (tag q)) ∧
        ∀ q, 0 < q.1 → Tendsto (fun N => VectorMeasure.etvDist (U L N q) (V L q)) atTop (𝓝 0)) ∧
      ∀ q, Tendsto (fun L => mass κ L q (V L q - Y q)) ell (𝓝 0) := by
  intro R T tag Side ell U V Y mass
  obtain ⟨M,hM,hAct,hTorus,hPlane⟩ := finiteWindowSuccessorSectorPrice_of_engineeringPrices
    κ' ρ hρ j (fun col => (S col).price) (fun col => (S col).price_lt_top)
  refine ⟨M,hM,hAct,fun q => hPlane q (Y q) ((S q.2.2).plane_le q),?_,?_⟩
  · filter_upwards [eventually_all.mpr (fun col => (S col).physical_rows)] with L hL
    letI : Fact (0 < R*T L.val) := ⟨mul_pos (half_pos (inv_pos.mpr (pow_pos zero_lt_two _)))
      (mul_pos (packet7InitialRadius_half_pos D) L.property)⟩
    refine ⟨fun q hq => hTorus q (T L.val) (V L q) ((hL q.2.2).1 q hq),?_,
      fun q hq => (hL q.2.2).2.2 q hq⟩
    filter_upwards [eventually_all.mpr (fun col => (hL col).2.1)] with N hN
    exact ⟨fun col => (hN col).1,fun q hq => hTorus q (T L.val) (U L N q) ((hN q.2.2).2 q hq)⟩
  · exact fun q => (S q.2.2).period_tendsto q

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
