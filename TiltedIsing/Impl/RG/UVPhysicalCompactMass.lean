-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVSignedPinnedTaylor
public import TiltedIsing.Impl.RG.UVNativeCellCompactMass
import TiltedIsing.Impl.RG.UVProjectionMass
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic

/-! # Period-uniform coupling weights on the physical UV Taylor series -/

public section

open MeasureTheory Set
open scoped ENNReal TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference Grassmann TwoBlock GMT20Parameters

/-- The physical retained Taylor coefficient has joint fugacities chosen before the
chart and period. The cell weight enters the prefactor for the selected period. -/
theorem packet9UV_signedTaylor_weighted_bound_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (ε : ℝ)
    (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64) :
    ∃ a > (0 : ℝ≥0∞), ∃ b > (0 : ℝ≥0∞), ∃ γ > (0 : ℝ≥0∞), ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ (D : AdaptedInfraredCutoffData) (hWidth : packet7InitialRadius D / 2 ∈ K),
    let c := packet7InitialRadius D
    let s := c / 2
    let P := packet7C3Parameters D
    let F : ℂ := Real.sqrt (s^3 * P.sqrtDisc)
    let B := max ‖((P.discriminant : ℂ)⁻¹)‖ₑ ‖((P.sqrtDisc : ℂ) * (s : ℂ))⁻¹‖ₑ
      ∀ {L : ℝ}, 0 < L → 1 ≤ s * L → ∀ [Fact (0 < s * L)],
      let T := s * L
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation) (M : ℕ), 1 ≤ M →
      c ≤ gmt20NativeUVRadius ((M : ℤ)+k+1) →
      (∀ n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff T top M n) →
      ∀ (d m r : ℕ) [Nonempty (Fin (r+m))], ∀ (u : Finset (Fin (2*d))),
        Even u.card → 2 ≤ u.card → ∀ (v : Fin u.card → IRPair c L × Bool), Function.Injective v →
        ∀ (w : Fin m → ℤˣ) (n : Fin m → ℤ × ℤ),
        let J := fun i => packet8UVPlaneWave L (w i) (packet8UVTransfer D L (n i))
        let ix i := (irEquiv c L) (v i).1
        let S := Finset.univ.image fun i => phiIdx (ix i) (v i).2
        let sign := (basis _).repr ((List.ofFn fun i => phi (v i).2 (ix i)).prod) S
        let raw g t := coordV2 S (gmt20NativeRestrictModes c c L
          (gmt20SignedUVWeight P packet7C3UVProfile c packet7Gaussian g J L ((M : ℤ)+k+1) t))
        γ^r * b^m * a^u.card * ‖sign * taylorV2 r raw‖ₑ ≤
          B^(m+r) * (‖F / (T : ℂ)^2‖ₑ^u.card *
            (2 * ‖(u.card.factorial : ℂ) * (T : ℂ)^2‖ₑ *
              (ENNReal.ofReal ((1 + packet8UVTorusSize D L)^2) * C))) := by
  classical
  obtain ⟨a, ha, b, hb, γ, hγ, C, hC, hMass⟩ :=
    packet9UV_nativeCell_jointMass_on_compact K hK hpos ε hε hsmall
  refine ⟨a, ha, b, hb, γ, hγ, C, hC, ?_⟩
  intro D hWidth c s P F B L hL hT₁ _ T k hk top M hM hN hc d m r _ u hu hf v hv w n J ix S sign raw
  have hs : 0 < s := hpos hWidth
  let hT := mul_pos hs hL
  let C₀ := ENNReal.ofReal ((1 + packet8UVTorusSize D L)^2) * C
  let α := fun i => (decide ((v i).1.2 = 1), !(v i).2)
  let χ := fun i => decide (w i = 1)
  let μ := packet9UVNativeCellMeasure L (L/T)
    (nativeUVC3TopCoefficient T s hT hs top 0 M r χ α (packet8UVNativeAnchor (by omega)))
  let Z (i : Fin (m+r)) : ℂ :=
    if i.val < r then (P.discriminant : ℂ)⁻¹ else (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2)
  let G (i : Fin u.card) : ℂ := (if (v i).2 then F else -F) / (T : ℂ)^2
  let area := (L : ℂ)^(2*u.card)*(T : ℂ)^2/(L : ℂ)^2
  let scale := (u.card.factorial : ℂ) * (L : ℂ)^2 / (L : ℂ)^(2*u.card)
  let kz i := if (v i).2 then adaptedMode L (v i).1.1.val else -adaptedMode L (v i).1.1.val
  let kJ (i : Fin m) := (2*Real.pi/L*(n i).1, 2*Real.pi/L*(n i).2)
  have hProjection := packet9UV_signedTaylor_eq_pinnedProjection D hL k hs hk hT₁ top M hM hN hc
    w n r u hu (by omega) v hv
  change sign * taylorV2 r raw = (∏ i, Z i) * (∏ i, G i) * area *
    projectionV2 L kz kJ μ at hProjection
  have hμ : γ^r * b^m * a^u.card * tvV2 D 0 L univ μ ≤ C₀ := by
    have H := hMass D s hWidth hL hT hT₁ top M
    have hTerm := (ENNReal.le_tsum u.card).trans ((ENNReal.le_tsum m).trans
      ((ENNReal.le_tsum r).trans H))
    rw [dite_eq_left ⟨hf, hu⟩] at hTerm
    apply le_trans ?_ hTerm
    apply mul_le_mul' le_rfl
    let W (χ' : Fin m → Bool) (α' : Fin u.card → Bool × Bool) := tvV2 D 0 L univ
      (packet9UVNativeCellMeasure L (L/T) (nativeUVC3TopCoefficient T s hT hs top 0 M r χ' α'
        (packet8UVNativeAnchor (by omega))))
    change W χ α ≤ ∑ χ', ∑ α', W χ' α'
    exact (Finset.single_le_sum (f := W χ) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun χ' => ∑ α', W χ' α')
        (fun _ _ => zero_le) (Finset.mem_univ χ))
  have hZ : ‖∏ i, Z i‖ₑ ≤ B^(m+r) := by
    simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    rw [← Fin.prod_const]
    apply Finset.prod_le_prod'
    intro i _
    unfold Z B
    split
    · exact le_max_left _ _
    · rw [show (s : ℂ)*(L : ℂ)^2/((P.sqrtDisc : ℂ)*(T : ℂ)^2) =
          ((P.sqrtDisc : ℂ) * (s : ℂ))⁻¹ from by
        dsimp [T]
        push_cast
        by_cases hd : (P.sqrtDisc : ℂ) = 0
        · simp [hd]
        field_simp [hd, Complex.ofReal_ne_zero.mpr hs.ne',
          Complex.ofReal_ne_zero.mpr hL.ne']]
      exact le_max_right _ _
  have hG : ‖∏ i, G i‖ₑ = ‖F / (T : ℂ)^2‖ₑ^u.card := by
    simp only [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    rw [← Fin.prod_const]
    apply Finset.prod_congr rfl
    intro i _
    cases h : (v i).2 <;> simp [G, h]
  have harea : area * scale = (u.card.factorial : ℂ) * (T : ℂ)^2 := by
    dsimp [area, scale]
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne'] <;> ring
  rw [hProjection, enorm_mul, enorm_mul, enorm_mul, hG]
  calc
    _ ≤ γ^r * b^m * a^u.card * (B^(m+r) * ‖F / (T : ℂ)^2‖ₑ^u.card * ‖area‖ₑ *
      (‖scale‖ₑ * (2 * tvV2 D 0 L univ μ))) := by
        gcongr
        exact enorm_projectionV2_le_weightedVariation D le_rfl L kz kJ μ
    _ = B^(m+r) * (‖F / (T : ℂ)^2‖ₑ^u.card *
        (2 * ‖area * scale‖ₑ * (γ^r * b^m * a^u.card * tvV2 D 0 L univ μ))) := by
      rw [enorm_mul]
      ac_rfl
    _ ≤ _ := by rw [harea]; gcongr

end TiltedIsing.Impl.RG.Weak51
