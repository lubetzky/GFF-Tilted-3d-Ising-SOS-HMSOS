-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialWord
public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple

/-! # Summing the prepared stage-zero field words -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock Packet7R1
open TiltedIsing.Impl.Grassmann

/-- Positive even exterior degrees, ordered field colours and ordered source chiralities at UV. -/
abbrev StagedInitialWordIndex (m : ℕ) :=
  Σ f : {n : ℕ // Even n ∧ 0 < n}, (Fin f.val → Bool × Bool) × (Fin m → ℤˣ)

/-- A signed marked UV word read and its degree-reserved mass bound give
the stage-zero seminorm. The allowed exterior degrees in a finite window
suffice for the finite presentation, while the mass uses the full family. -/
theorem stagedInitialSeminorm_le_of_markedWordSums
    (w : Window) {m : ℕ} (H κ ρ : ℝ) (hH : 0 ≤ H) (hκ : 0 ≤ κ) (hHρ : H ≤ ρ)
    (U : ∀ p : StagedInitialWordIndex (m+1), VM p.1.val (m+1))
    [∀ p, IsFiniteMeasure (U p).variation]
    (J : (Fin (m+1) → ℤˣ) → Fin (m+1) → ReferenceUVSquareTorus (stagedTorus w) → ℂ)
    (hJ : ∀ ω i, Measurable (J ω i)) (C : Fin (m+1) → ℝ)
    (hC : ∀ ω i x, ‖J ω i x‖ ≤ C i)
    (B : ℝ≥0∞) (a : PreparedCoords w) :
    let T := stagedTorus w
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
    letI : Fact (0 < (1 : ℝ)*T) := ⟨mul_pos zero_lt_one (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
    let mass (p : StagedInitialWordIndex (m+1)) :=
      nativeJetMass T κ ρ 1 1 (fun _ => []) (U p)
    let read (p : StagedInitialWordIndex (m+1)) (S : Finset (Fin (4*irDim (packet7InitialRadius w.D) w.L))) :=
      ∫ᵛ x, (basis _).coord S (stagedWedge w p.2.1 (fun _ => []) (x ∘ Sum.inl)) *
        ∏ i, J p.2.2 i (referenceUV_toSquareTorus T (x (.inr i)))
        ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U p)]
    (∀ ω, (∫⁻ x, ‖J ω 0 x‖ₑ) * (∏ i : Fin m, ENNReal.ofReal (C i.succ)) ≤ B) →
    B * (∑' p, mass p) < ⊤ →
    (∀ S, HasSum (fun p => read p S) (a S)) →
    stagedSeminormOf w H 0 a ≤ (B * ∑' p, mass p).toReal := by
  classical
  intro T mass read hB hFin hRead
  letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos w.D) w.pos⟩
  letI : Fact (0 < (1 : ℝ)*T) := ⟨mul_pos zero_lt_one (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
  let I := StagedInitialWordIndex (m+1)
  have hDegree (p : I) : 2 ≤ p.1.val := by
    have hp := p.1.property.2
    obtain ⟨k, hk⟩ := p.1.property.1
    omega
  have hWord (p : I) := stagedInitialWord_presentation_of_profileBounds w H (hDegree p)
    p.1.property.1 p.2.1 (U p) (J p.2.2) (hJ p.2.2) C (hC p.2.2)
  choose t ht hWordValue hPrice using hWord
  have hValue (p : I) : (t p).value = read p := hWordValue p
  let N := 4 * irDim (packet7InitialRadius w.D) w.L
  let words (n : ℕ) : Finset I := if h : Even n ∧ 0 < n then
    Finset.univ.image (fun d : (Fin n → Bool × Bool) × (Fin (m+1) → ℤˣ) => ⟨⟨n, h⟩, d⟩)
    else ∅
  let keys := (Finset.range (N+1)).biUnion words
  have hKey (p : I) (hp : p.1.val ≤ N) : p ∈ keys := by
    obtain ⟨⟨n, hn⟩, d⟩ := p
    refine Finset.mem_biUnion.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hp), ?_⟩
    rw [show words n = _ from dite_eq_left hn]
    exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩
  have hPresent : stagedListValue (keys.toList.map t) = a := by
    funext S
    rw [stagedListValue, List.map_map, Finset.sum_map_toList, Finset.sum_apply]
    have hOff (p : I) (hp : p ∉ keys) : read p S = 0 := by
      rw [← congrFun (hValue p) S]
      apply StagedTerm.value_apply_of_card_ne
      intro hEq
      rw [ht p] at hEq
      exact hp (hKey p (hEq ▸ (S.card_le_univ.trans_eq (Fintype.card_fin N))))
    have hSum : HasSum (fun p : I => read p S) (∑ p ∈ keys, read p S) :=
      hasSum_sum_of_ne_finset_zero hOff
    calc
      _ = ∑ p ∈ keys, read p S := Finset.sum_congr rfl (fun p _ => congrFun (hValue p) S)
      _ = a S := hSum.unique (hRead S)
  have hEach (p : I) : (t p).mass H 0 ≤ B * mass p := by
    have hVar : (U p).variation Set.univ ≤
        ∫⁻ x, referenceUV_torusSteinerWeight ((1:ℝ)*T) κ
          (fun i => (1 : ℝ) • x i) ∂(U p).variation := by
      haveI : Nonempty (Fin p.1.val ⊕ Fin (m+1)) := ⟨Sum.inr 0⟩
      rw [← lintegral_one]
      exact lintegral_mono fun _ => referenceUV_torusSteinerWeight_one_le _ κ hκ _
    have hWeight : ENNReal.ofReal (H^p.1.val) * (U p).variation Set.univ ≤ mass p := by
      unfold mass nativeJetMass
      simp only [Real.sqrt_one, one_pow, mul_one, div_one]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hH hHρ _)) hVar
    refine (hPrice p).trans ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (H^p.1.val)), mul_assoc]
    exact mul_le_mul' (hB p.2.2) hWeight
  rw [stagedSeminormOf_apply, show stagedLowModeProjection w a = stagedListValue (keys.toList.map t) by
    rw [← hPresent, stagedListValue_projection]]
  apply ENNReal.toReal_mono hFin.ne
  refine (stagedNuExt_le H 0 _ rfl).trans ?_
  rw [stagedListMass, List.map_map, Finset.sum_map_toList, ← ENNReal.tsum_mul_left]
  exact (Finset.sum_le_sum fun p _ => hEach p).trans (ENNReal.sum_le_tsum keys)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
