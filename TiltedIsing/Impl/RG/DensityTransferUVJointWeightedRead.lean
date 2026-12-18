-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferUVJointSummedMass
public import TiltedIsing.Impl.RG.DensityTransferUVJointEvaluatedRead
import TiltedIsing.Impl.RG.DensityTransferUVJointEvaluatedLimit
import all TiltedIsing.Impl.Reference.C3QuarticOccupiedRestartMeasures
import TiltedIsing.Impl.RG.DensityTransferUVJointSelectedCutoff
import TiltedIsing.Impl.Reference.GMT17PureLocalFirstReadout

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set
open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open Weak51.FiniteWindow TwoRun
open scoped ENNReal Topology

/-- The degree-weighted evaluated UV joint words read the actual centered
cutoff mark and converge to their plane counterparts. All three reads
use the same first-field-pinned cutoff on the selected dilation. -/
theorem nativeUVJointCentered_weightedWords_and_cutoffRead_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (a : ℝ) (ha : 0 < a) :
    ∃ κ κp γ : ℝ, 0 < κ ∧ 0 < κp ∧ 0 < γ ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
    ∀ (D : AdaptedInfraredCutoffData), packet7InitialRadius D / 2 ∈ K →
      let c := packet7InitialRadius D
      let P := packet7C3Parameters D
      ∀ (g : ℂ), ‖g / (P.discriminant : ℂ)‖ < γ → ∀ ω : Fin 2 → ℤˣ,
      ∃ (U : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) →
          {T : ℝ // 1 ≤ T} → VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ)
        (V : (f : ℕ) → (2 ≤ f ∧ Even f) → (Fin f → Bool × Bool) →
          VectorMeasure ((Fin f ⊕ Fin 2) → ℝ × ℝ) ℂ),
        (∀ f hf β, Tendsto (fun L : ℝ => if h : 1 ≤ c/2*L then
          letI : Fact (0 < c/2*L) := ⟨zero_lt_one.trans_le h⟩
          ∫⁻ x, referenceUV_torusSteinerWeight (c/2*L) κp x ∂
            (U f hf β ⟨max 1 (c/2*L), le_max_left _ _⟩ - V f hf β).variation else 0)
          atTop (𝓝 0)) ∧
        (∀ T : {T : ℝ // 1 ≤ T},
          letI : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
          (∑' f : ℕ, if hf : 2 ≤ f ∧ Even f then
            ENNReal.ofReal (a^f) * ∑ β, ∫⁻ x, referenceUV_torusSteinerWeight T.val κ x
              ∂(U f hf β T).variation else 0) ≤ B) ∧
        ∀ (L : ℝ) (hL : 0 < L) (hSide : 1 ≤ c/2*L),
        let T := c/2*L
        let window : Window := ⟨D, L, hL, 0⟩
        let A : ℂ := (c/2 : ℝ) * (L : ℂ)^2 / ((P.sqrtDisc : ℂ) * (T : ℂ)^2)
        let b : ℂ := ((L : ℂ)^2)⁻¹ * (P.Z : ℂ)⁻¹
        ∀ (n : Fin 2 → ℤ × ℤ) (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card ∧ Even u.card),
          Tendsto (fun N =>
            let mode := nativeUVJointDensityMode D g L N (ω 0) (ω 1) (n 0) (n 1)
            (basis _).coord u (mode - algebraMap ℂ _ (scalarPart mode))) atTop
            (𝓝 ((A^2 * 2 * b^2) * ∑ β, (basis _).coord u
              (finiteWindowTransferWord window β (fun _ => []) n (U u.card hu β ⟨T,hSide⟩)))) := by
  classical
  obtain ⟨δ, hδ, hRead⟩ := nativeUVJointDensityMode_coord_tendsto_on_compact_of_fieldPin K hK hpos
  obtain ⟨κ, η, hκ, hη, B, hB, hMass⟩ :=
    nativeUV_jointWords_summedMass_on_compact_uniformTop K hK hpos a ha
  obtain ⟨κp, ηp, hκp, hηp, hVolume⟩ :=
    nativeUV_jointWords_cutoff_and_evaluatedSteinerLimit_on_compact_uniformTop K hK hpos a ha
  refine ⟨κ/2, κp, min δ (min η ηp), half_pos hκ, hκp, lt_min hδ (lt_min hη hηp), B, hB, ?_⟩
  intro D hWidth c P g hg ω
  obtain ⟨hσ, k, hk, top, hTop⟩ := packet7C3_selectedTopCarrier D
  obtain ⟨U, _, hCut, _, hBudget⟩ := hMass top
  obtain ⟨U', V, hCut', hLimit⟩ := hVolume top
  let width : K := ⟨c/2, hWidth⟩
  let χ (i : Fin 2) := decide (ω i = 1)
  let z := g / (P.discriminant : ℂ)
  have hPaid (T : {T : ℝ // 1 ≤ T}) :=
    hBudget width T z (hg.le.trans ((min_le_right ..).trans (min_le_left ..)))
  choose hA hNative hWeight using hPaid
  let E f (hf : 2 ≤ f ∧ Even f) β T :=
    referenceUV_sumCoefficients (fun r => z^r • U f hf.1 χ β width T r) (hA T f hf χ β)
  have hEq f (hf : 2 ≤ f ∧ Even f) β T r : U f hf.1 χ β width T r = U' f hf.1 χ β width T r :=
    eq_of_etvDist_cutoffLimits _ _ _ (hCut f hf χ β width T r).2 (hCut' f hf.1 χ β width T r)
  have hEval f (hf : 2 ≤ f ∧ Even f) β :=
    hLimit f hf χ β width (c/2) hσ z (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
  choose hTor hPlane hLimit' using hEval
  let F f (hf : 2 ≤ f ∧ Even f) β :=
    referenceUV_sumCoefficients (fun r => z^r • V f hf.1 χ β width r) (hPlane f hf β)
  refine ⟨E, F, ?_, ?_, ?_⟩
  · intro f hf β
    exact (hLimit' f hf β).congr fun L => by
      by_cases h : 1 ≤ c/2*L
      · simp only [dite_eq_left h, E, F, ← hEq f hf β]
      · simp only [dite_eq_right h]
  · intro T
    let _ : Fact (0 < T.val) := ⟨zero_lt_one.trans_le T.property⟩
    refine (ENNReal.tsum_le_tsum fun f => ?_).trans (hWeight T)
    split_ifs with hf
    · refine mul_le_mul' le_rfl (Finset.single_le_sum (f := fun χ' => ∑ β, ∫⁻ x,
          referenceUV_torusSteinerWeight T.val (κ/2) x ∂(referenceUV_sumCoefficients
            (fun r => z^r • U f hf.1 χ' β width T r) (hA T f hf χ' β)).variation)
          (fun _ _ => zero_le) (Finset.mem_univ χ))
    · exact le_rfl
  · intro L hL hSide T window A b n u hu
    let period : {T : ℝ // 1 ≤ T} := ⟨T, hSide⟩
    let row (β : Fin u.card → Bool × Bool) r := U u.card hu.1 χ β width period r
    let (β : Fin u.card → Bool × Bool) (r : ℕ) : IsFiniteMeasure (row β r).variation :=
      (hCut u.card hu χ β width period r).1
    have hCutoff := hRead D hWidth L hL hSide g (hg.trans_le (min_le_left ..)) k hk top
      (hTop L hL) ω n u hu.1 (fun r β => row β r)
      (fun r β => (hCut u.card hu χ β width period r).1)
      (fun r β => (hCut u.card hu χ β width period r).2)
    refine nativeUVJointCentered_coord_tendsto_evaluatedTransferWords window g ω n u row
      (hA period u.card hu χ) ?_
    refine hCutoff.congr fun N => ?_
    have hNonempty : u.Nonempty := Finset.card_pos.mp (zero_lt_two.trans_le hu.1)
    let mode := nativeUVJointDensityMode D g L N (ω 0) (ω 1) (n 0) (n 1)
    change (basis (irDim c L)).coord u mode =
      (basis (irDim c L)).coord u (mode - algebraMap ℂ _ (scalarPart mode))
    rw [map_sub, coord_algebraMap_of_nonempty hNonempty, sub_zero]

end TiltedIsing.Impl.Reference.Packet7R1
