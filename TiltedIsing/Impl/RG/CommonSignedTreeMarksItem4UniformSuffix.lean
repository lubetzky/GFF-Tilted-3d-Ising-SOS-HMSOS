-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixEnvelope

/-! # The marked suffix reserve before the primitive pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Metric
open scoped ENNReal

/-- A common birth envelope propagates through all visited shells on the
literal addressed pencil. Ordinary siblings use the same common prefix
envelopes at every parameter point, and the marked child passes through
each fixed spatial trim. The rate cap and local-budget constant depend
on the chart alone before choosing the pencil and depth.
See the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
theorem KernelChart.item4_uniformSuffixEnvelope_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ C : ℝ, 0 < C ∧
      ∀ (P : Item4Pencil D) {J : ℕ} {Q : JetKernelTreeNormParameters} {I : Type} (k : ℕ) (r : ℝ)
        (K : Item4EndpointCoordinates D.p Q J → Item4EndpointCoordinates D.p Q J → I → JetKernel D.p),
        (∀ j ≤ J, @JetSamplingKernel.Valid D.sampler D.shell (j + 1)) →
        ∀ {c₁ cΓ ε m : ℝ},
        0 < c₁ → 0 < cΓ → 0 ≤ ε → ε ≤ 1 → 0 < m →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        (c₁ / cΓ) * ((∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)) * (2 * m + C * ε)) ≤ 1 →
        let E := Item4EndpointCoordinates D.p Q J
        let a (y : E) := y.pencil P.activity P.relativeActivity P.ratio
        let u (y : E) := P.history + (a y).history
        let V (y : E) := P.V.add (y.endpoint.smul (P.activity : ℂ))
        let gOld (j : ℕ) (y : E) := (P.basePair j).perturb (P.covarianceDirection j) ((a y).1.covariance j)
        let g (y : E) := D.item4Pair P.history (u y) P.covarianceDirection (a y).1.covariance
        let O (j : ℕ) (y : E) := D.item4AddressedOut (V y) (u y) (g y) j
        (∀ j < J, ∀ y ∈ ball (0 : E) r, ‖(u y (j + 1)).1‖ ≤ ε ∧
          ‖(u y (j + 1)).2‖ ≤ ε ∧ ‖(u y (j + 1)).2‖ ≤ 1 / 96) →
        (∀ j < J, ∃ radius : ℝ, 0 ≤ radius ∧
          (∀ y ∈ ball (0 : E) r, ∃ S : JetKernelTreeShellControl (gOld (j + 1) y)
            (κ * Real.sqrt (Real.sqrt 2)) (infraredScale D.shell (j + 1)) c₁ cΓ,
            D.loc = .sine → S.HasDisplacementBound radius) ∧
          (D.loc = .sine → radius ≤ M * infraredScale D.shell (j + 1) ∧
            ∀ y ∈ ball (0 : E) r, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
              let s := infraredScale D.shell (j + 1)
              let G (z : Pt) := ‖sineWickCovariance (gOld (j + 1) y).value a b (l, z) (m, 0)‖ *
                jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s z
              Summable G ∧ (∑' z, G z) ≤ (c₁ / s) *
                ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) * ((b.elim 1 (fun _ => radius)) * s ^ m.2.order))) →
        (∀ j < J, ∃ w : Item4RootIx j → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧ (∑' i, w i) ≤ m ∧
          ∀ y ∈ ball (0 : E) r, ∀ i, wickJoinedNormAt (D.rem (j + 1) ((O j y).term i))
            κ b (infraredScale D.shell (j + 1)) ≤ ENNReal.ofReal (w i)) →
        ∀ v₀ w₀ : I → ℝ, Summable v₀ → Summable w₀ → (∀ i, 0 ≤ v₀ i ∧ 0 ≤ w₀ i) →
        (∀ x ∈ ball (0 : E) r, ∀ v : E, ‖v‖ ≤ 1 → ∀ i,
          let t := infraredScale D.shell (k + 1)
          (K x v i).normAt κ b t ≤ ENNReal.ofReal (v₀ i) ∧
            wickJoinedNormAt (D.rem (k + 1) (K x v i)) κ b t ≤ ENNReal.ofReal (w₀ i)) →
        ∀ n : ℕ, k + n ≤ J →
          ∃ v w : Item4SuffixIx k I n → ℝ, Summable v ∧ Summable w ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
            ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
              let t := infraredScale D.shell (k + n + 1)
              let Z := D.item4Propagate (V x) (u x) (g x) k (K x d) n i
              Z.normAt κ b t ≤ ENNReal.ofReal (v i) ∧
                wickJoinedNormAt (D.rem (k + n + 1) Z) κ b t ≤ ENNReal.ofReal (w i) := by
  obtain ⟨cap, hcap, hstep⟩ := D.item4_inheritedEnvelope_of_joined
  refine ⟨cap, hcap, fun κ hκ hκcap b M hb hM => ?_⟩
  obtain ⟨C, hC, hstep⟩ := hstep κ hκ hκcap b M hb hM
  refine ⟨C, hC, ?_⟩
  intro P J Q I k r K hv c₁ cΓ ε m hc₁ hcΓ hε hε₁ hm hτ hsmall E a u V gOld g O hH hS hPrefix
    v₀ w₀ hv₀ hw₀ hn₀ hSeed n
  induction n with
  | zero =>
    intro _
    exact ⟨v₀, w₀, hv₀, hw₀, hn₀, hSeed⟩
  | succ n ih =>
    intro hJ
    let j := k + n
    have hj : j < J := by dsimp only [j]; omega
    have hj₀ : k + n ≤ J := by omega
    obtain ⟨v, w, hsv, hsw, hn, hW⟩ := ih hj₀
    obtain ⟨wOrd, hwOrd, hwOrd₀, hMass, hOrd⟩ := hPrefix j hj
    obtain ⟨radius, hr, hShell, hLine⟩ := hS j hj
    let U : Set (E × E) := {y | y.1 ∈ ball (0 : E) r ∧ ‖y.2‖ ≤ 1}
    let H (y : E × E) : Hist (j + 1) := fun l => u y.1 l.val
    let A (i : Item4RootIx j) (y : E × E) := D.rem (j + 1) ((O j y.1).term i)
    let B (i : Item4SuffixIx k I n) (y : E × E) :=
      D.rem (j + 1) (D.item4Propagate (V y.1) (u y.1) (g y.1) k (K y.1 y.2) n i)
    obtain ⟨v', w', hv', hw', hn', hVal⟩ :=
      hstep U H A B (fun y => (O j y.1).initialR) (fun y => gOld (j + 1) y.1) (hv (j + 1) hJ) hc₁ hcΓ hr hε hε₁ hm hτ
        (fun y hy => hH j hj y.1 hy.1) (fun y hy => hShell y.1 hy.1)
        (fun hD => ⟨(hLine hD).1, fun y hy => (hLine hD).2 y.1 hy.1⟩)
        wOrd hwOrd hwOrd₀ hMass w hsw (fun i => (hn i).2)
        (fun y hy i => ⟨D.rem_isIrrelevant _ _, hOrd y.1 hy.1 i⟩)
        (fun y hy i => ⟨D.rem_isIrrelevant _ _, (hW y.1 hy.1 y.2 hy.2 i).2⟩) hsmall
    refine ⟨v', w', hv', hw', hn', ?_⟩
    intro x hx d hd i
    exact hVal (x, d) ⟨hx, hd⟩ i

end TiltedIsing.Impl.RG.Packet3
