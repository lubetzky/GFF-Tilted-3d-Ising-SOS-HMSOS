-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4UniformPositiveBirthInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineCovarianceEnvelope

import Mathlib.Tactic

/-! # The three positive-shell birth envelopes on one reserve -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- The endpoint, unary and branching birth estimates share a ball, the
stronger ordinary prefix, the working degree weight and the outgoing trim.
The Taylor and sine counting tests use the same half-degree reserve.
In the sine case the ordinary pencil and the marked pairing share a
displacement radius, and the signed displacement sums stay inside each label. -/
theorem KernelChart.item4_positiveBirthEnvelopes_of_joinedPrefix (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ L₀ L₁ : ℝ, 0 < L₀ ∧ 0 < L₁ ∧
      ∀ (P : Item4Pencil D) {J : ℕ} {Q : JetKernelTreeNormParameters} (k : ℕ) (_hk : k < J) (r : ℝ),
        0 ≤ P.activity → @JetSamplingKernel.Valid D.sampler D.shell (k + 2) →
        ∀ {c₁ cΓ ε m : ℝ}, 0 < c₁ → 0 < cΓ → 0 ≤ ε → ε ≤ 1 → 0 < m →
        0 < P.relativeActivity (k + 1) →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        1 / Real.sqrt (2 * (95 / 96 : ℝ)) + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5 →
        1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1 →
        let E := Item4EndpointCoordinates D.p Q J
        let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
        let u (y : E) := P.history + (a y).history
        let s := infraredScale D.shell (k + 1)
        let t := infraredScale D.shell (k + 2)
        let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
        let gOld (y : E) := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) ((a y).1.covariance (k + 1))
        let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
        let O (j : ℕ) (y : E) := D.item4AddressedOut (V y) (u y) (g y) j
        let G := ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * (b / (2 * b)) ^ (n + 2)
        let L := M * (b ^ 4 * (10 + 2 * ∑ wa : Fin 2 × Fin 2, ‖D.unitJet wa.1 wa.2‖)) * ε
        let C := (16 * 6 * Fintype.card JetLeg ^ 4 * 25 : ℝ) * L
        (c₁ / cΓ) * ((∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)) * (2 * m + L₀ * ε)) ≤ 1 →
        (2 * (c₁ / cΓ)) * (G * (m + 3 * L₁ * ε)) ≤ 1 →
        (2 * (c₁ / cΓ)) * (3 * C + G * m) ≤ 1 →
        (∀ y ∈ ball (0 : E) r, ‖(u y (k + 1)).1‖ ≤ ε ∧ ‖(u y (k + 1)).2‖ ≤ ε ∧
          ‖(u y (k + 1)).2‖ ≤ 1 / 96) →
        (∀ y ∈ ball (0 : E) r, Nonempty (JetKernelTreeShellControl (gOld y)
          (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
        JetKernelTreeShellControl (P.covarianceDirection (k + 1)) (κ * Real.sqrt (Real.sqrt 2)) s
          (P.relativeActivity (k + 1) * c₁) (P.relativeActivity (k + 1) * cΓ) →
        (D.loc = .sine → ∃ radius : ℝ, 0 < radius ∧
          (∀ y ∈ ball (0 : E) r, ∃ S : SineBranchShellControl (gOld y) κ s c₁ cΓ M, S.radius = radius) ∧
          ∃ T : SineBranchShellControl (P.covarianceDirection (k + 1)) κ s
            (P.relativeActivity (k + 1) / 2 * c₁) (P.relativeActivity (k + 1) / 2 * cΓ) M,
            T.radius = radius) →
        ∀ w₀ : Item4RootIx k → ℝ, Summable w₀ → (∀ i, 0 ≤ w₀ i) → (∑' i, w₀ i) ≤ m →
        (∀ y ∈ ball (0 : E) r, ∀ i, wickJoinedNormAt (D.rem (k + 1) ((O k y).term i))
          κ (2 * b) s ≤ ENNReal.ofReal (w₀ i)) →
        ∀ v₁ w₁ : Item4RootIx (k + 1) → ℝ, Summable v₁ → Summable w₁ →
        (∀ i, 0 ≤ v₁ i ∧ 0 ≤ w₁ i) →
        (∀ y ∈ ball (0 : E) r, ∀ i, ((O (k + 1) y).term i).normAt κ (2 * b) t ≤ ENNReal.ofReal (v₁ i) ∧
          wickJoinedNormAt (D.rem (k + 2) ((O (k + 1) y).term i)) κ (2 * b) t ≤ ENNReal.ofReal (w₁ i)) →
        ∀ c : Item4BirthChannel,
          let I := Item4SeedIx D.loc (k + 1) c
          ∃ v w : I → ℝ, Summable v ∧ Summable w ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
            ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
              let Z := (P.seed x d (k + 1) c).term i
              Z.normAt κ b t ≤ ENNReal.ofReal (v i) ∧
                wickJoinedNormAt (D.rem (k + 2) Z) κ b t ≤ ENNReal.ofReal (w i) := by
  classical
  obtain ⟨cap₀, hcap₀, hTrim⟩ := D.item4_seedEnvelope_of_pretrim
  obtain ⟨cap₁, hcap₁, hEndpoint⟩ := D.item4_uniformPositiveEndpointBirth_envelope_of_joined
  refine ⟨min cap₀ cap₁, lt_min hcap₀ hcap₁, ?_⟩
  intro κ hκ hcap b M hb hM
  have hb₀ := zero_lt_one.trans_le hb
  have hbB : b < 2 * b := by linarith
  obtain ⟨L₀, hL₀, hEndpoint⟩ := hEndpoint κ hκ (hcap.trans (min_le_right _ _)) b M hb hM
  obtain ⟨L₁, hL₁, hPlain⟩ := D.item4_uniformPositivePlainBirths_pretrimEnvelope_of_ordinaryReserve κ b (2 * b)
    hb₀ (hb.trans hbB.le) hbB hκ.le
  refine ⟨L₀, L₁, hL₀, hL₁, ?_⟩
  intro P J Q k hk r hP hv c₁ cΓ ε m hc₁ hcΓ hε hε₁ hm hη hτ hSelf hBranch
    E a u s t V gOld g O G L C hEndpointSmall hTaylorSmall hSineSmall hH hG hT hSine
    w₀ hw₀ hn₀ hMass hPrefix v₁ w₁ hv₁ hw₁ hn₁ hWide c
  have hs : 0 ≤ s := (div_pos D.shell.dStar.property (by positivity)).le
  have hPrefixSmall (x : E) (hx : x ∈ ball 0 r) (i : Item4RootIx k) :
      wickJoinedNormAt (D.rem (k + 1) ((O k x).term i)) κ b s ≤ ENNReal.ofReal (w₀ i) :=
    (item4_joined_mono_reserve _ le_rfl hb₀.le hbB.le hs).trans (hPrefix x hx i)
  have htrim := hTrim κ hκ (hcap.trans (min_le_left _ _)) (J := J) (Q := Q) P b r hb (k + 1)
  cases c with
  | endpoint =>
    let radius (h : D.loc = .sine) := Classical.choose (hSine h)
    let R := if h : D.loc = .sine then radius h else 0
    have hRad : 0 ≤ R := by
      by_cases h : D.loc = .sine
      · simpa only [R, dite_eq_left h, radius] using (Classical.choose_spec (hSine h)).1.le
      · simp only [R, dite_eq_right h, le_refl]
    apply hEndpoint P k hk (2 * b) r hbB hP hv hc₁ hcΓ hRad hε hε₁ hm hτ hEndpointSmall hH
      _ _ w₀ hw₀ hn₀ hMass hPrefixSmall v₁ w₁ hv₁ hw₁ hn₁ hWide
    · intro y hy
      by_cases h : D.loc = .sine
      · obtain ⟨S, hS⟩ := (Classical.choose_spec (hSine h)).2.1 y hy
        refine ⟨S.shell, fun _ => ?_⟩
        simpa only [R, dite_eq_left h, radius, ← hS] using S.displacement
      · obtain ⟨S⟩ := hG y hy
        exact ⟨S, fun he => (h he).elim⟩
    · intro h
      obtain ⟨T, hR⟩ := (Classical.choose_spec (hSine h)).2.2
      refine ⟨?_, ?_⟩
      · simpa only [R, dite_eq_left h, radius, ← hR] using T.radius_le
      · intro y hy l n a b
        obtain ⟨S, hS⟩ := (Classical.choose_spec (hSine h)).2.1 y hy
        simpa only [R, dite_eq_left h, radius, ← hS] using S.lines l n a b
  | unary =>
    apply htrim .unary hv
    exact (hPlain P k hk r hc₁ hcΓ hε hε₁ hm.le hη hSelf hBranch hH hG hT w₀ hw₀ hn₀ hMass hPrefix).1
  | branch =>
    apply htrim .branch hv
    by_cases hD : D.loc = .sine
    · obtain ⟨R, hR, hS, T, hT⟩ := hSine hD
      apply P.item4_positiveSineBirth_pretrimEnvelope_of_ordinaryReserve hD k hk κ b (2 * b) M r
        hκ.le hb hbB hM hc₁ hcΓ hR hε hε₁ (by positivity : 0 < P.relativeActivity (k + 1) / 2) hη
        hBranch hH hS T hT w₀ hw₀ hn₀ _ hPrefix
      have hG₀ : 0 ≤ G := tsum_nonneg (fun n => by positivity)
      have hRatio : 0 ≤ 2 * (c₁ / cΓ) := by positivity
      have hm' := mul_le_mul_of_nonneg_left hMass hG₀
      exact (mul_le_mul_of_nonneg_left (add_le_add (le_refl (3 * C)) hm') hRatio).trans hSineSmall
    · have hTaylor : D.loc = .taylor := by
        cases h : D.loc
        · rfl
        · exact (hD h).elim
      exact (hPlain P k hk r hc₁ hcΓ hε hε₁ hm.le hη hSelf hBranch hH hG hT w₀ hw₀ hn₀ hMass hPrefix).2
        hTaylor hTaylorSmall

end TiltedIsing.Impl.RG.Packet3
