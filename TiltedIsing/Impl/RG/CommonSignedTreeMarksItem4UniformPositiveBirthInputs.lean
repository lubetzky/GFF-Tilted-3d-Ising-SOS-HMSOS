-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4EndpointBirthEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4BranchBirthAddress

import Mathlib.Tactic

/-! # Uniform positive birth reserves before the pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- On the actual moving pencil, the finite-support local directions
and the stronger ordinary envelope pay the two parts of the positive
endpoint birth. The reserve constants precede the pencil. The ratio
part keeps the full ordinary root address. See §5.4.1 [`sec:infrared-scales`]. -/
theorem KernelChart.item4_uniformPositiveEndpointBirth_envelope_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ (P : Item4Pencil D) {J : ℕ} {Q : JetKernelTreeNormParameters} (k : ℕ) (_hk : k < J) (B r : ℝ),
        b < B → 0 ≤ P.activity → @JetSamplingKernel.Valid D.sampler D.shell (k + 2) →
        ∀ {c₁ cΓ radius ε m : ℝ}, 0 < c₁ → 0 < cΓ → 0 ≤ radius → 0 ≤ ε → ε ≤ 1 → 0 < m →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        (c₁ / cΓ) * ((∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)) * (2 * m + L₀ * ε)) ≤ 1 →
        let E := Item4EndpointCoordinates D.p Q J
        let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
        let u (y : E) := P.history + (a y).history
        let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
        let gOld (y : E) := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) ((a y).1.covariance (k + 1))
        let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
        let O (j : ℕ) (y : E) := D.item4AddressedOut (V y) (u y) (g y) j
        let s := infraredScale D.shell (k + 1)
        let t := infraredScale D.shell (k + 2)
        (∀ y ∈ ball (0 : E) r, ‖(u y (k + 1)).1‖ ≤ ε ∧ ‖(u y (k + 1)).2‖ ≤ ε ∧
          ‖(u y (k + 1)).2‖ ≤ 1 / 96) →
        (∀ y ∈ ball (0 : E) r, ∃ S : JetKernelTreeShellControl (gOld y)
            (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
            D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M * s ∧
          ∀ y ∈ ball (0 : E) r, ∀ (l n : JetLeg) (a b : Option (Fin 2)),
            let G (z : Pt) := ‖sineWickCovariance (gOld y).value a b (l, z) (n, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s z
            Summable G ∧ (∑' z, G z) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) * ((b.elim 1 (fun _ => radius)) * s ^ n.2.order)) →
        ∀ w₀ : Item4RootIx k → ℝ, Summable w₀ → (∀ i, 0 ≤ w₀ i) → (∑' i, w₀ i) ≤ m →
        (∀ y ∈ ball (0 : E) r, ∀ i, wickJoinedNormAt (D.rem (k + 1) ((O k y).term i)) κ b s ≤
          ENNReal.ofReal (w₀ i)) →
        ∀ v₁ w₁ : Item4RootIx (k + 1) → ℝ, Summable v₁ → Summable w₁ →
          (∀ i, 0 ≤ v₁ i ∧ 0 ≤ w₁ i) →
          (∀ y ∈ ball (0 : E) r, ∀ i, ((O (k + 1) y).term i).normAt κ B t ≤ ENNReal.ofReal (v₁ i) ∧
            wickJoinedNormAt (D.rem (k + 2) ((O (k + 1) y).term i)) κ B t ≤ ENNReal.ofReal (w₁ i)) →
          ∃ v w : Item4SeedIx D.loc (k + 1) .endpoint → ℝ, Summable v ∧ Summable w ∧
            (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
            ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
              let Z := (P.seed x d (k + 1) .endpoint).term i
              Z.normAt κ b t ≤ ENNReal.ofReal (v i) ∧
                wickJoinedNormAt (D.rem (k + 2) Z) κ b t ≤ ENNReal.ofReal (w i) := by
  obtain ⟨cap, hcap, hLocal⟩ := D.item4_localReplacementEnvelope_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap b M hb hM => ?_⟩
  obtain ⟨L₀, hL₀, hLocal⟩ := hLocal κ hκ hκcap b M hb hM
  refine ⟨L₀, hL₀, ?_⟩
  intro P J Q k hk B r hbB hP hv c₁ cΓ radius ε m hc₁ hcΓ hr hε hε₁ hm hτ hsmall E a u V gOld g O s t
    hH hG hLine w₀ hw₀ hn₀ hMass hPrefix v₁ w₁ hv₁ hw₁ hn₁ hWide
  have hb₀ : 0 < b := zero_lt_one.trans_le hb
  obtain ⟨A, hA, hDir⟩ := P.item4_localInputVariation_joinedBound (Q := Q) k hk κ b r hb₀ hP
    (fun x hx => ⟨(hH x hx).1.trans hε₁, (hH x hx).2.1.trans hε₁⟩)
  let U : Set (E × E) := {y | y.1 ∈ ball (0 : E) r ∧ ‖y.2‖ ≤ 1}
  let H (y : E × E) : Hist (k + 1) := fun l => u y.1 l.val
  let K (i : Item4RootIx k) (y : E × E) := D.rem (k + 1) ((O k y.1).term i)
  let L (i : Bool) (y : E × E) := P.localInputVariation k y.1 y.2 i
  obtain ⟨vL, wL, hvL, hwL, hnL, hV⟩ :=
    hLocal U H K L (fun y => (O k y.1).initialR) (fun y => gOld y.1) hv hc₁ hcΓ hr hε hε₁ hm hτ
      (fun y hy => hH y.1 hy.1) (fun y hy => hG y.1 hy.1)
      (fun hD => ⟨(hLine hD).1, fun y hy => (hLine hD).2 y.1 hy.1⟩)
      w₀ hw₀ hn₀ hMass (fun _ => A * P.activity) Summable.of_finite (fun _ => mul_nonneg hA.le hP)
      (fun y hy i => hPrefix y.1 hy.1 i) (fun y hy i => hDir y.1 hy.1 y.2 hy.2 i)
      (fun y _ i n hn α z => P.localInputVariation_value_eq_zero_of_lt_degree _ y.1 y.2 i n hn α z) hsmall
  obtain ⟨vR, wR, hvR, hwR, hnR, hR⟩ := P.item4_ratioBirth_envelopes_of_wide k hk κ b B r hb₀ hbB hP
    (fun x hx => (hH x hx).2.2) v₁ w₁ hv₁ hw₁ hn₁ hWide
  refine ⟨Sum.elim vL vR, Sum.elim wL wR, Summable.sum _ hvL hvR, Summable.sum _ hwL hwR,
    (by intro i; rcases i with i | i; exact hnL i; exact hnR i), ?_⟩
  intro x hx d hd i
  rcases i with i | i
  · have hζ : (1 : ℂ) + (u x (k + 1)).2 ≠ 0 := by
      intro hz
      have hz' : (u x (k + 1)).2 = -1 := eq_neg_of_add_eq_zero_right hz
      have h := (hH x hx).2.2
      rw [hz', norm_neg, norm_one] at h
      norm_num at h
    rw [P.item4_localBirth_eq_prepared x d k i hζ]
    exact hV (x, d) ⟨hx, hd⟩ i
  · exact hR x hx d hd i

/-- The canonical positive-shell covariance births delegate to the
complete-label estimates in old units. The unary channel is common to
both charts. This branching channel applies to the Taylor chart.
The local-budget constant is chosen before the pencil. See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_uniformPositivePlainBirths_pretrimEnvelope_of_ordinaryReserve
    (D : KernelChart) (κ b B : ℝ) (hb : 0 < b) (hB : 1 ≤ B) (hbB : b < B) (hκ : 0 ≤ κ) :
    ∃ L : ℝ, 0 < L ∧
    ∀ (P : Item4Pencil D) {J : ℕ} {Q : JetKernelTreeNormParameters} (k : ℕ) (_hk : k < J) (r : ℝ)
      {c₁ cΓ ε m : ℝ} (_hc₁ : 0 < c₁) (_hcΓ : 0 < cΓ) (_hε : 0 ≤ ε) (_hε₁ : ε ≤ 1) (_hm : 0 ≤ m)
      (_hη : 0 < P.relativeActivity (k + 1))
      (_hSelf : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) + Real.sqrt ((5 / 4) * cΓ) / b ≤ 4 / 5)
      (_hBranch : 1 / Real.sqrt (2 * (95 / 96 : ℝ)) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1),
      let E := Item4EndpointCoordinates D.p Q J
      let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
      let u (y : E) := P.history + (a y).history
      let s := infraredScale D.shell (k + 1)
      let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
      let gOld (y : E) := (P.basePair (k + 1)).perturb (P.covarianceDirection (k + 1)) ((a y).1.covariance (k + 1))
      let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
      let O (y : E) := D.item4AddressedOut (V y) (u y) (g y) k
      (∀ y ∈ ball (0 : E) r, ‖(u y (k + 1)).1‖ ≤ ε ∧ ‖(u y (k + 1)).2‖ ≤ ε ∧
        ‖(u y (k + 1)).2‖ ≤ 1 / 96) →
      (∀ y ∈ ball (0 : E) r, Nonempty (JetKernelTreeShellControl (gOld y)
        (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)) →
      JetKernelTreeShellControl (P.covarianceDirection (k + 1)) (κ * Real.sqrt (Real.sqrt 2)) s
        (P.relativeActivity (k + 1) * c₁) (P.relativeActivity (k + 1) * cΓ) →
      ∀ w : Item4RootIx k → ℝ, Summable w → (∀ i, 0 ≤ w i) → (∑' i, w i) ≤ m →
      (∀ y ∈ ball (0 : E) r, ∀ i,
        wickJoinedNormAt (D.rem (k + 1) ((O y).term i)) κ B s ≤ ENNReal.ofReal (w i)) →
      let G := ∑' n : ℕ, (((n + 2 : ℕ) + 1 : ℝ) ^ (Fintype.card JetLeg + 2)) * (b / B) ^ (n + 2)
      (∃ w : Item4SeedIx D.loc (k + 1) .unary → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
        ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
          (wickJoinedReweight ((P.seed x v (k + 1) .unary).term i) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i)) ∧
      (D.loc = .taylor → (2 * (c₁ / cΓ)) * (G * (m + 3 * L * ε)) ≤ 1 →
        ∃ w : Item4SeedIx D.loc (k + 1) .branch → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
          ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
            (wickJoinedReweight ((P.seed x v (k + 1) .branch).term i) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i)) := by
  obtain ⟨L, hL, he⟩ := D.item4_positivePlainBirths_pretrimEnvelope_of_joined κ b B hb hB hbB hκ
  refine ⟨L, hL, ?_⟩
  intro P J Q k hk r c₁ cΓ ε m hc₁ hcΓ hε hε₁ hm hη hSelf hBranch E a u s V gOld g O hH hG T w
    hw hw₀ hMass hPrefix G
  let U : Set (E × E) := {y | y.1 ∈ ball (0 : E) r ∧ ‖y.2‖ ≤ 1}
  let H (y : E × E) : Hist (k + 1) := fun l => u y.1 l.val
  let K (i : Item4RootIx k) (y : E × E) := D.rem (k + 1) ((O y.1).term i)
  let dG (y : E × E) := rescalePairing (P.covarianceDirection (k + 1)) ((a y.2).1.covariance (k + 1))
  obtain ⟨⟨wU, hwU₀, hwU, hU⟩, hB⟩ := he U H K (fun y => (O y.1).initialR) (fun y => gOld y.1) dG
    hc₁ hcΓ zero_lt_one hε hε₁ hm hSelf hBranch w hw hw₀ hMass
    (fun y hy => hH y.1 hy.1) (fun y hy => hG y.1 hy.1)
    (fun y hy => ⟨P.item4_unitDirection_shellControl (k + 1) (Nat.succ_le_of_lt hk) hη y.2 hy.2 T⟩)
    (fun y hy i => hPrefix y.1 hy.1 i)
  have hζ (x : E) (hx : x ∈ ball (0 : E) r) : (1 : ℂ) + (u x (k + 1)).2 ≠ 0 := by
    intro hz
    have hz' : (u x (k + 1)).2 = -1 := eq_neg_of_add_eq_zero_right hz
    have h := (hH x hx).2.2
    rw [hz', norm_neg, norm_one] at h
    norm_num at h
  refine ⟨⟨wU, hwU, hwU₀, ?_⟩, ?_⟩
  · intro x hx v hv i
    rw [P.item4_unaryBirth_eq_of_oldUnits x v k i (hζ x hx)]
    exact hU (x, v) ⟨hx, hv⟩ i
  · intro hD hSmall
    obtain ⟨wB, hwB₀, hwB, hV⟩ := hB hD hSmall
    let e := item4TaylorBranchBirthEquiv D k hD
    refine ⟨wB ∘ e, e.summable_iff.mpr hwB, fun i => hwB₀ (e i), ?_⟩
    intro x hx v hv i
    have hi := P.item4_taylorBranchBirth_eq_of_oldUnits hD x v k (e i) (hζ x hx)
    have heq := e.symm_apply_apply i
    change (P.seed x v (k + 1) .branch).term (e.symm (e i)) = _ at hi
    rw [heq] at hi
    rw [hi]
    exact hV (x, v) ⟨hx, hv⟩ (e i)

end TiltedIsing.Impl.RG.Packet3
