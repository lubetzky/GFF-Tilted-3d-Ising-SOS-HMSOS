-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingSum
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingPairing
import Mathlib.Tactic

/-! # Weighted outgoing states and their signed low-field pairings -/

public section

namespace TiltedIsing.Impl.RG

/-- A jointly absolutely summable series of weighted outgoing
coefficients defines a source state by taking the signed series at
each output coordinate (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceOutgoingState_of_coordinateMass
    {A : Type*} (F : A → SourceRGRawSourceIndex → ℂ)
    (hF : Summable fun z : A × SourceRGRawSourceIndex => ‖F z.1 z.2‖) :
    ∃ v : SourceRGRawSourceSpace,
      ‖v‖ ≤ (∑' z : A × SourceRGRawSourceIndex, ‖F z.1 z.2‖) ∧
        ∀ i, v i = ∑' a, F a i := by
  let G (z : SourceRGRawSourceIndex × A) := ‖F z.2 z.1‖
  have hG : Summable G := hF.prod_symm
  let b (i : SourceRGRawSourceIndex) := ∑' a, G (i, a)
  have hb : Summable b := hG.prod
  let V (i : SourceRGRawSourceIndex) := ∑' a, F a i
  have hV (i : SourceRGRawSourceIndex) : ‖V i‖ ≤ b i := norm_tsum_le_tsum_norm (hG.prod_factor i)
  have hVS := hb.of_nonneg_of_le (fun i => norm_nonneg (V i)) hV
  let v : SourceRGRawSourceSpace := ⟨V, memℓp_gen (by simpa using hVS)⟩
  refine ⟨v, ?_, fun _ => rfl⟩
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
  change (∑' i, ‖V i‖) ≤ _
  calc
    _ ≤ ∑' i, b i := hVS.tsum_le_tsum hV hb
    _ = ∑' z, G z := hG.tsum_prod.symm
    _ = _ := (Equiv.prodComm SourceRGRawSourceIndex A).tsum_eq
      (fun z : A × SourceRGRawSourceIndex => ‖F z.1 z.2‖)

/-- A summable signed outgoing series determines a state in the fixed
weighted source space. Its positional coefficients and its low-field
tests come from the same signed series. The test is subtracted at the
marked origin, which makes the zero-weight contact immaterial
(the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem hmsosSampledSourceOutgoingState_of_representativeMass
    {A : Type*} (n k : A → ℕ) (hn : ∀ a, n a = 2 * k a + 2)
    (raw : (a : A) → (Fin (n a) → JetLeg) → (Fin (n a) → ℤ × ℤ) → ℂ)
    (ζ : ℂ) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) :
    let X (l : ℕ) := (Fin (2 * l + 2) → JetLeg) × (Fin (2 * l + 2) → ℤ × ℤ)
    let F (u : Σ a, X (k a)) := sourceRGBilinearOutgoingTerm (raw u.1) ζ κ ρ s (k u.1) u.2
    let W (i : SourceRGRawSourceIndex) := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2) i
    let T (a : A) := sourceRGRawNormalize ζ (sourceRGRawSector (raw a))
    let K : SourceRGRawKernel := fun m α x => ∑' a, T a m α x
    Summable F →
    ∃ v : SourceRGRawSourceSpace,
      ‖v‖ ≤ ∑' u, F u ∧ (∀ i, v i = (W i : ℂ) * K (2 * i.1 + 2) i.2.1 i.2.2) ∧
      ∀ (l : ℕ) {R : ℝ} (φ : JetLowFamily R (2 * l + 2)) (α : Fin (2 * l + 2) → JetLeg),
        let ψ := sourceRGRawOutgoingLowTest φ α
        Summable (fun x => K (2 * l + 2) α x * ψ x) ∧
        (∑' x, K (2 * l + 2) α x * ψ x) =
          ∑' a, ∑' x, T a (2 * l + 2) α x * ψ x := by
  intro X F W T K hF
  obtain ⟨hMass, _, hSum, hBound⟩ :=
    sourceRGBilinearOutgoingSum_le_of_representativeMass n k hn raw ζ hρ.le hs.le hF
  have hW (i : SourceRGRawSourceIndex) : 0 ≤ W i := by
    unfold W sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  let V (i : SourceRGRawSourceIndex) := (W i : ℂ) * K (2 * i.1 + 2) i.2.1 i.2.2
  have hV (i : SourceRGRawSourceIndex) :
      ‖V i‖ = W i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖ := by
    change ‖(W i : ℂ) * K (2 * i.1 + 2) i.2.1 i.2.2‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW i)]
  have hVS : Summable (fun i => ‖V i‖) := hSum.congr (fun i => (hV i).symm)
  let v : SourceRGRawSourceSpace := ⟨V, memℓp_gen (by simpa using hVS)⟩
  refine ⟨v, ?_, fun _ => rfl, ?_⟩
  · rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    change (∑' i, ‖V i‖) ≤ _
    simp_rw [hV]
    exact hBound
  · intro l R φ α ψ
    let T' (i : SourceRGRawSourceIndex) (a : A) := T a (2 * i.1 + 2) i.2.1 i.2.2
    have h := sourceRGRawOutgoingLowTest_tsum_eq_of_weightedMass hκ hρ hs T' hMass l φ α
    refine ⟨?_, h.2⟩
    let G (x : Fin (2 * l + 2) → ℤ × ℤ) (a : A) := T a (2 * l + 2) α x * ψ x
    have hG : Summable (fun z : (Fin (2 * l + 2) → ℤ × ℤ) × A => ‖G z.1 z.2‖) := h.1
    obtain ⟨hFibre, hOuter⟩ := (summable_prod_of_nonneg (fun z => norm_nonneg (G z.1 z.2))).mp hG
    apply Summable.of_norm
    refine hOuter.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_)
    change ‖(∑' a, T a (2 * l + 2) α x) * ψ x‖ ≤ ∑' a, ‖G x a‖
    rw [← tsum_mul_right]
    exact norm_tsum_le_tsum_norm (hFibre x)

end TiltedIsing.Impl.RG
