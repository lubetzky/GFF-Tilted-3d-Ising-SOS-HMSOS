-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.WardTerminalUVCutoffBudget
public import TiltedIsing.Impl.RG.WardTerminalFromPointShell
public import TiltedIsing.Impl.RG.WardRowFamilyUVProfileLimit
import TiltedIsing.Impl.RG.WardNormalizedMarksCompact
import TiltedIsing.Impl.Reference.C3WardCompactProfiles
import Mathlib.Tactic

public section

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.WardMerger

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- For the supported profiles used by the terminal supplier the
ultraviolet mass, cutoff limits and vacuum guard follow from the
compact chart bounds. The local shell and tested profile estimates
feed the same terminal scalar. -/
theorem packet8Ward_terminal_supportedProfiles_of_pointShell_and_profileMass
    {lo hi d₀ : ℝ} (hlo : 0 < lo) (hd₀ : 0 < d₀)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000*ε ≤ 1/64) :
    ∃ δ κ₀ : ℝ, 0 < δ ∧ 0 < κ₀ ∧
    ∀ (D : AdaptedInfraredCutoffData),
      packet7InitialRadius D / 2 ∈ Icc lo hi → d₀ ≤ (packet7C3Parameters D).discriminant →
    ∀ (κ g r : ℝ), κ ≤ κ₀ → ‖(g : ℂ)‖ < δ →
    ∀ (a b : Bool) (ψ : ℝ × ℝ → ℝ) (J₁ J₂ : 𝓢(ReferenceSamplingPlane, ℂ)),
      Packet8WardTestProfiles (packet8NativeBall r) ψ J₁ J₂ →
      let s := packet7InitialRadius D/2
      let hT (L : Ici (1 : ℝ)) : Fact (0 < s*L.val) :=
        ⟨mul_pos (packet7C3PositionScale_pos D) (zero_lt_one.trans_le L.property)⟩
      let ω : Fin 2 → ℤˣ := ![packet8ChiralitySign a,packet8ChiralitySign b]
      let f (i : Fin 2) (L : Ici (1 : ℝ)) :=
        packet7C3WardPeriodizedFourier D L.val (packet8ProfileFourier (if i = 0 then J₁ else J₂))
      (∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop, @PointShellDecay D g L.val (hT L) κ ε H) →
      ∀ (A : ℝ) (B : Fin 2 → ℝ), 0 ≤ A → (∀ i, 0 ≤ B i) →
      (∀ᶠ L : Ici (1 : ℝ) in atTop, ∃ S : Fin 2 → Finset (ℤ × ℤ),
        let J i := packet7C3WardSpatialProfile (s*L.val) (S i) (f i L)
        (∀ i p, p ∉ S i → f i L p = 0) ∧
        (∀ i, ‖wordFactor D g L.val (fun _ : Fin 1 => ω i) 0‖ₑ *
          (∫⁻ z, ‖J i z‖ₑ) ≤ ENNReal.ofReal (B i)) ∧
        (∃ P : ℝ≥0∞, (∀ z, ‖J 1 z‖ₑ ≤ P) ∧
          ‖wordFactor D g L.val ω 0‖ₑ * ((∫⁻ z, ‖J 0 z‖ₑ)*P) ≤ ENNReal.ofReal A)) →
      ∃ C q : ℝ, 0 ≤ q ∧ q < 1 ∧
        ∀ H, ∀ᶠ L : Ici (1 : ℝ) in atTop,
          ‖packet7C3WardTestedTerminalScalar D (g : ℂ) L.val (ω 0) (ω 1) (f 0 L) (f 1 L) H‖ ≤ C*q^H := by
  classical
  let K := Icc lo hi
  have hKpos : K ⊆ Ioi (0 : ℝ) := fun _ hx => hlo.trans_le hx.1
  obtain ⟨κ₀, d, G, Z, C, hκ₀, hd, hG, hZ, hC, hCut⟩ :=
    packet8Ward_terminalUVCutoffBudget_on_compact K isCompact_Icc hKpos d₀ ε hd₀ hε hsmall
  obtain ⟨dm, hdm, hMixed⟩ := packet8WardUV_normalizedMixed_tendstoAlg_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  obtain ⟨ds, hds, hSingle⟩ := packet8WardUV_normalizedSingleton_tendsto_on_compact (hi := hi) hlo hd₀ ε hε hsmall
  let δ := min d (min (dm : ℝ) (ds : ℝ))
  refine ⟨δ, κ₀, lt_min hd (lt_min (NNReal.coe_pos.mpr hdm) (NNReal.coe_pos.mpr hds)), hκ₀, ?_⟩
  intro D hw hDisc κ g r hκ hg a b ψ J₁ J₂ hTest s hT ω f hLocal A B hA hB hProfile
  obtain ⟨hDiscRatio, hData⟩ := hCut κ hκ D hw hDisc g (hg.trans_le (min_le_left ..))
  have hdm' : ‖(g : ℂ)‖₊ < dm := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    exact hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hds' : ‖(g : ℂ)‖₊ < ds := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    exact hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hV : Tendsto (Subtype.val : Ici (1 : ℝ) → ℝ) atTop atTop :=
    (tendsto_comp_val_Ici_atTop (f := id) (a := (1 : ℝ))).mpr tendsto_id
  have hm := hV.eventually (hMixed D hw hDisc g r hdm' a b ψ J₁ J₂ hTest)
  have hs := hV.eventually (hSingle D hw hDisc g r hds' a b ψ J₁ J₂ hTest)
  let S (i : Fin 2) (L : Ici (1 : ℝ)) :=
    if h : ∃ S : Fin 2 → Finset (ℤ × ℤ),
      (∀ i p, p ∉ S i → f i L p = 0) ∧
      (∀ i, ‖wordFactor D g L.val (fun _ : Fin 1 => ω i) 0‖ₑ *
        (∫⁻ z, ‖packet7C3WardSpatialProfile (s*L.val) (S i) (f i L) z‖ₑ) ≤ ENNReal.ofReal (B i)) ∧
      (∃ P : ℝ≥0∞, (∀ z, ‖packet7C3WardSpatialProfile (s*L.val) (S 1) (f 1 L) z‖ₑ ≤ P) ∧
        ‖wordFactor D g L.val ω 0‖ₑ *
          ((∫⁻ z, ‖packet7C3WardSpatialProfile (s*L.val) (S 0) (f 0 L) z‖ₑ)*P) ≤ ENNReal.ofReal A)
    then h.choose i else ∅
  apply packet8Ward_terminal_of_pointShell_and_UVBudgets D g κ ε
    (ENNReal.ofReal G) (ENNReal.ofReal Z) (ENNReal.ofReal_pos.mpr hZ) hDiscRatio ω f S
    (A/(Z^2)) C (fun i => B i/Z) (div_nonneg hA (sq_nonneg Z)) hC.le
    (fun i => div_nonneg (hB i) hZ.le) hLocal
  · filter_upwards [hProfile, hData] with L hP hDataL
    have hS := hP.choose_spec
    dsimp only at hS
    refine ⟨hDataL.1, ?_, ?_, ?_, hDataL.2⟩
    · simpa only [S, dif_pos hP] using hS.1
    · intro i
      have hh : ENNReal.ofReal (B i/Z) * ENNReal.ofReal Z^1 = ENNReal.ofReal (B i) := by
        rw [pow_one, ← ENNReal.ofReal_mul (div_nonneg (hB i) hZ.le), div_mul_cancel₀ _ hZ.ne']
      rw [hh]
      simpa only [S, dif_pos hP] using hS.2.1 i
    · have hh : ENNReal.ofReal (A/Z^2) * ENNReal.ofReal Z^2 = ENNReal.ofReal A := by
        rw [← ENNReal.ofReal_pow hZ.le, ← ENNReal.ofReal_mul (div_nonneg hA (sq_nonneg Z)),
          div_mul_cancel₀ _ (pow_ne_zero _ hZ.ne')]
      rw [hh]
      simpa only [S, dif_pos hP] using hS.2.2
  · simpa only [ω, f, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero, ite_false] using hm
  · simpa only [ω, f, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, one_ne_zero, ite_false] using hs

end TiltedIsing.Impl.RG.Weak51.WardMerger
