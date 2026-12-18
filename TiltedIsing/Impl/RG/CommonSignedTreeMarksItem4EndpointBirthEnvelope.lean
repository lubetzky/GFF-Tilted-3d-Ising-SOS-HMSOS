-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalReplacementEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4RatioBirth
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4FirstEndpointValues
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4OrdinaryReserve

/-! # Normal envelopes for the endpoint and prescribed-history birth channel -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- One fixed trim sends a summable pretrim envelope of an actual birth
to summable envelopes of its two outgoing values. -/
theorem KernelChart.item4_seedEnvelope_of_pretrim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
    ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (P : Item4Pencil D) (b r : ℝ) (hb : 1 ≤ b)
      (k : ℕ) (c : Item4BirthChannel), @JetSamplingKernel.Valid D.sampler D.shell (k + 1) →
      let E := Item4EndpointCoordinates D.p Q J
      let I := Item4SeedIx D.loc k c
      let s := infraredScale D.shell k
      let t := infraredScale D.shell (k + 1)
      (∃ w : I → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
        ∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
          (wickJoinedReweight ((P.seed x v k c).term i) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i)) →
      ∃ v w : I → ℝ, Summable v ∧ Summable w ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
        ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
          let Z := (P.seed x d k c).term i
          Z.normAt κ b t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (k + 1) Z) κ b t ≤ ENNReal.ofReal (w i) := by
  obtain ⟨cap, hcap, htrim⟩ := D.item4_rootEnvelope_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hκcap
  intro J Q P b r hb k c hv E I s t hPre
  obtain ⟨w, hw, hw₀, hK⟩ := hPre
  let U : Set (E × E) := {y | y.1 ∈ ball (0 : E) r ∧ ‖y.2‖ ≤ 1}
  let K (i : I) (y : E × E) := (P.seed y.1 y.2 k c).term i
  refine ⟨w, fun i => C * w i, hw, hw.mul_left C, fun i => ⟨hw₀ i, mul_nonneg hC.le (hw₀ i)⟩, ?_⟩
  intro x hx d hd i
  exact htrim b hb k hv U K w hw₀ (fun y hy i => hK y.1 hy.1 y.2 hy.2 i) (x, d) ⟨hx, hd⟩ i

/-- On the actual moving pencil, the finite-support local directions
and the stronger ordinary envelope pay the two parts of the positive
endpoint birth. The ratio part keeps the full ordinary root address. -/
theorem Item4Pencil.item4_positiveEndpointBirth_envelope_of_joined
    {D : KernelChart} (P : Item4Pencil D) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ L₀ : ℝ, 0 < L₀ ∧
      ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (k : ℕ) (hk : k < J) (B r : ℝ),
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
  intro J Q k hk B r hbB hP hv c₁ cΓ radius ε m hc₁ hcΓ hr hε hε₁ hm hτ hsmall E a u V gOld g O s t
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

end TiltedIsing.Impl.RG.Packet3
