-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuffixEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4MarkedLift

/-! # Summation of the normally dominated marked prefix over its births -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Metric
open scoped ENNReal

private def item4BirthChannelEquiv : Fin 3 ≃ Item4BirthChannel where
  toFun := ![.endpoint, .unary, .branch]
  invFun
    | .endpoint => 0
    | .unary => 1
    | .branch => 2
  left_inv i := by fin_cases i <;> rfl
  right_inv c := by cases c <;> rfl

/-- Combine the ordinary action bound and the joined trim bound on every
marked suffix. The born scale and the three channels remain in the
address index, including a birth at the observation shell. -/
theorem Item4Pencil.item4_markedValueEnvelope_of_suffixes
    {D : KernelChart} {J : ℕ} {Q : JetKernelTreeNormParameters}
    (P : Item4Pencil D) (κ b r : ℝ) (hκ : 0 ≤ κ) :
    let E := Item4EndpointCoordinates D.p Q J
    let t := infraredScale D.shell (J + 1)
    (∀ k : Fin (J + 1), ∀ c : Item4BirthChannel,
      let I := Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val)
      ∃ v w : I → ℝ, Summable v ∧ Summable w ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
        ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i : I,
          let Z := P.mark x d ⟨k, c, i⟩
          Z.normAt κ b t ≤ ENNReal.ofReal (v i) ∧
            wickJoinedNormAt (D.rem (J + 1) Z) κ b t ≤ ENNReal.ofReal (w i)) →
    ∃ w : Item4MarkedIx D J → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
      ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
        (P.mark x d i).normAt κ b t + (D.rem (J + 1) (P.mark x d i)).normAt κ b t ≤
          ENNReal.ofReal (w i) := by
  intro E t h
  choose v w hv hw h₀ hVal using h
  let m (i : Item4MarkedIx D J) := v i.1 i.2.1 i.2.2 + w i.1 i.2.1 i.2.2
  have hm i : 0 ≤ m i := add_nonneg (h₀ i.1 i.2.1 i.2.2).1 (h₀ i.1 i.2.1 i.2.2).2
  letI channelFintype : Fintype Item4BirthChannel := Fintype.ofEquiv _ item4BirthChannelEquiv
  have hSum : (∑' i, ENNReal.ofReal (m i)) ≠ ⊤ := by
    change (∑' i : (k : Fin (J + 1)) × (c : Item4BirthChannel) ×
      Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val), _) ≠ ⊤
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro k _
    rw [ENNReal.tsum_sigma', tsum_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro c _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hm ⟨k, c, i⟩) ((hv k c).add (hw k c))]
    exact ENNReal.ofReal_ne_top
  refine ⟨m, (ENNReal.summable_toReal hSum).congr (fun i => ENNReal.toReal_ofReal (hm i)), hm, ?_⟩
  intro x hx d hd i
  have h := hVal i.1 i.2.1 x hx d hd i.2.2
  have ht : 0 ≤ t := (div_pos D.shell.dStar.property (by positivity)).le
  refine (add_le_add h.1 ((wickNormAt_le_joinedNormAt _ _ _ _ hκ ht).trans h.2)).trans_eq ?_
  exact (ENNReal.ofReal_add (h₀ i.1 i.2.1 i.2.2).1 (h₀ i.1 i.2.1 i.2.2).2).symm

/-- Once the common prefix and birth estimates have been verified, all
canonical marked values and trims have one majorant on the same ball.
The cutoff and the direction both vary in the original marked family. -/
theorem Item4Pencil.item4_markedValueEnvelope_of_births_and_joinedPrefix
    {D : KernelChart} (P : Item4Pencil D) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ C : ℝ, 0 < C ∧
      ∀ {J : ℕ} {Q : JetKernelTreeNormParameters} (r : ℝ),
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
        (∀ k : Fin (J + 1), ∀ c : Item4BirthChannel,
          let I := Item4SeedIx D.loc k.val c
          ∃ v w : I → ℝ, Summable v ∧ Summable w ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ w i) ∧
            ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
              let Z := (P.seed x d k.val c).term i
              let t := infraredScale D.shell (k.val + 1)
              Z.normAt κ b t ≤ ENNReal.ofReal (v i) ∧
                wickJoinedNormAt (D.rem (k.val + 1) Z) κ b t ≤ ENNReal.ofReal (w i)) →
        ∃ w : Item4MarkedIx D J → ℝ, Summable w ∧ (∀ i, 0 ≤ w i) ∧
          ∀ x ∈ ball (0 : E) r, ∀ d : E, ‖d‖ ≤ 1 → ∀ i,
            let t := infraredScale D.shell (J + 1)
            (P.mark x d i).normAt κ b t + (D.rem (J + 1) (P.mark x d i)).normAt κ b t ≤
              ENNReal.ofReal (w i) := by
  obtain ⟨cap, hcap, hSuffix⟩ := P.item4_suffixEnvelope_of_birth_and_joinedPrefix
  refine ⟨cap, hcap, fun κ hκ hκcap b M hb hM => ?_⟩
  obtain ⟨C, hC, hSuffix⟩ := hSuffix κ hκ hκcap b M hb hM
  refine ⟨C, hC, ?_⟩
  intro J Q r hv c₁ cΓ ε m hc₁ hcΓ hε hε₁ hm hτ hsmall E a u V gOld g O hH hShell hPrefix hBirth
  apply P.item4_markedValueEnvelope_of_suffixes κ b r hκ.le
  intro k c
  obtain ⟨v, w, hv₀, hw₀, hn₀, hVal⟩ := hBirth k c
  let K (x d : E) := (P.seed x d k.val c).term
  have hJ : k.val + (J - k.val) = J := Nat.add_sub_of_le (Nat.le_of_lt_succ k.isLt)
  obtain ⟨v', w', hv', hw', hn', hVal'⟩ := hSuffix k.val r K hv hc₁ hcΓ hε hε₁ hm hτ hsmall
    hH hShell hPrefix v w hv₀ hw₀ hn₀ hVal (J - k.val) hJ.le
  refine ⟨v', w', hv', hw', hn', ?_⟩
  intro x hx d hd i
  simpa only [hJ, Item4Pencil.mark, K] using hVal' x hx d hd i

end TiltedIsing.Impl.RG.Packet3
