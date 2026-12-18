-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositivePreparedEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveRootEnvelope
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalCarryRaw
import Mathlib.Tactic

/-! # Quantitative raw envelopes for the physical item-4 lift -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The raw positive-shell root envelope has a controlled total,
including the three literal local carries and all contracted rows.
The constants in the contracted bound come from the ordinary reserve.
A depth-dependent bound on the raw carried locals suffices at the fixed
observation shell for Banach-valued Cauchy estimates. -/
theorem KernelChart.item4Physical_positiveRawEnvelope_of_joined (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ (b M : ℝ), 1 ≤ b → 1 ≤ M →
      ∃ L : ℝ, 0 < L ∧ ∀ j : ℕ,
        ∃ B : ℝ, 0 ≤ B ∧
        ∀ {I Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
          (K : I → Y → JetKernel D.p) (tag : I → Bool) (g : Y → JetKernelOneStepPairingData D.p),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ radius ε x : ℝ},
        0 < c₁ → 0 < cΓ → 0 ≤ radius → 0 ≤ ε → ε ≤ 1 → 0 ≤ x →
        Real.sqrt cΓ / b ≤ 6 / 125 →
        let s := infraredScale D.shell (j + 1)
        let t := infraredScale D.shell (j + 2)
        let ζ (y : Y) := 1 + KernelChart.z (H y)
        (∀ y ∈ U, ‖(H y (Fin.last (j + 1))).1‖ ≤ ε ∧ ‖KernelChart.z (H y)‖ ≤ ε ∧
          ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
        (∀ y ∈ U, ∃ S : JetKernelTreeShellControl (g y) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ,
          D.loc = .sine → S.HasDisplacementBound radius) →
        (D.loc = .sine → radius ≤ M * s ∧
          ∀ y ∈ U, ∀ (l m : JetLeg) (a b : Option (Fin 2)),
            let F (u : Pt) := ‖sineWickCovariance (g y).value a b (l, u) (m, 0)‖ *
              jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s u
            Summable F ∧ (∑' u, F u) ≤ (c₁ / s) *
              ((a.elim 1 (fun _ => radius)) * s ^ l.2.order) *
              ((b.elim 1 (fun _ => radius)) * s ^ m.2.order)) →
        ∀ m : I → ℝ, Summable m → (∀ i, 0 ≤ m i) → (∑' i, m i) ≤ x →
        (∀ y ∈ U, ∀ i, (K i y).IsIrrelevant ∧ wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) →
        let G := ∑' n : ℕ, (24 / 25 : ℝ) ^ (n + 2)
        let τ := Real.sqrt cΓ / b / (24 / 25)
        let z := G * (x + L * ε)
        (c₁ / cΓ) * z ≤ 1 →
        let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag⟩
        let O (y : Y) := (D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))).contract
          (rescalePairing (g y) (ζ y))
        ∃ v : ContractIx (Unit ⊕ Unit ⊕ Unit ⊕ I) → ℝ, Summable v ∧
          (∀ i, 0 ≤ v i) ∧
          (∑' i, v i) ≤ 3 * B + (2 : ℝ) ^ (-(15 / 16 : ℝ)) * x +
            (4 * jetKernelOneStepSelfConstant * τ ^ 2 * z + 2 * (c₁ / cΓ) * z ^ 2) ∧
          ∀ y ∈ U, ∀ i, ((O y).term i).normAt κ b t ≤ ENNReal.ofReal (v i)
    := by
  obtain ⟨a, ha, hPrepared⟩ := D.item4_positivePreparedEnvelope_of_joined
  obtain ⟨d, hd, hRaw⟩ := D.item4_rootEnvelope_of_joinedPretrim
  refine ⟨min a d, lt_min ha hd, ?_⟩
  intro κ hκ hCap b M hb hM
  obtain ⟨L, hL, hPrepared⟩ := hPrepared κ hκ (hCap.trans (min_le_left _ _)) b M hb hM
  obtain ⟨_, _, hRaw⟩ := hRaw κ hκ (hCap.trans (min_le_right _ _))
  refine ⟨L, hL, fun j => ?_⟩
  obtain ⟨B, hB, hLocal⟩ := D.item4_localCarry_rawEnvelope j κ b hκ.le (zero_lt_one.trans_le hb)
  refine ⟨B, hB, ?_⟩
  intro I Y U H K tag g hv c₁ cΓ radius ε x hc₁ hcΓ hr hε hε₁ hx hτ s t ζ hH hS hLine
    m hm hm₀ hmx hK G τ z hsmall R O
  obtain ⟨w, hw, hw₀, hBudget, hW⟩ :=
    hPrepared U H K tag g hv hc₁ hcΓ hr hε hε₁ hx hτ hH hS hLine
      m hm hm₀ hmx (fun y hy i => (hK y hy i).2) hsmall
  let J := Unit ⊕ Unit ⊕ Unit ⊕ I
  let W := (JetKernelOneStepCanonicalSelfIndex × J) ⊕
    ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → J))
  let F (i : W) (y : Y) : JetKernel D.p := (O y).term (.inr i)
  have hPretrim (y : Y) (hy : y ∈ U) (i : W) :
      (wickJoinedReweight (F i y) κ s).pretrimNorm κ b s ≤ ENNReal.ofReal (w i) := hW y hy i
  have hRaw' (y : Y) (hy : y ∈ U) (i : W) :
      (F i y).normAt κ b t ≤ ENNReal.ofReal (w i) :=
    (hRaw b hb (j + 1) hv (I := W) (Y := Y) U F w hw₀ hPretrim y hy i).1
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let carry : J → ℝ := Sum.elim (fun _ => B)
    (Sum.elim (fun _ => B) (Sum.elim (fun _ => B) (fun i => c * m i)))
  have hcarry (i : J) : 0 ≤ carry i := by
    rcases i with i | i | i | i
    · exact hB
    · exact hB
    · exact hB
    · exact mul_nonneg hc (hm₀ i)
  obtain ⟨hCarrySum, hCarryMass⟩ := item4_positiveCarry_sum m hm B c
  let v : ContractIx J → ℝ := Sum.elim carry w
  have hV : Summable v := Summable.sum v hCarrySum hw
  have hTotal := Summable.tsum_sum (f := v) hCarrySum hw
  change (∑' i, v i) = (∑' i, carry i) + ∑' i, w i at hTotal
  refine ⟨v, hV, Sum.rec hcarry hw₀, ?_, ?_⟩
  · rw [hTotal, show (∑' i, carry i) = _ from hCarryMass]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmx hc)) hBudget
  · intro y hy i
    rcases i with i | i
    · change ((D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))).term i).normAt κ b t ≤
        ENNReal.ofReal (carry i)
      have hLoc := hLocal (H y) ((hH y hy).1.trans hε₁) (hH y hy).2.2
      rcases i with i | i | i | i
      · exact hLoc (.inl i)
      · exact hLoc (.inr (.inl i))
      · exact hLoc (.inr (.inr (.inl i)))
      · have hz : ‖ζ y - 1‖ ≤ 1 / 96 := by
          simpa only [ζ, add_sub_cancel_left] using (hH y hy).2.2
        exact (D.item4_inheritedCarry_bound_of_joined (j + 1) (K i y) (hK y hy i).1 _ hz κ b hκ
          (zero_lt_one.trans_le hb) (m i) (hm₀ i) (hK y hy i).2).1
    · exact hRaw' y hy i

end TiltedIsing.Impl.RG.Packet3
