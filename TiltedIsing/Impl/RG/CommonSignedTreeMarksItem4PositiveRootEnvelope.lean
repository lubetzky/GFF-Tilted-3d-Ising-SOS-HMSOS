-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PositiveCarryEnvelope

/-! # Assembling the positive-shell root and remainder envelopes -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- Sum a constant majorant on each of the three local addresses and a
scaled version of the inherited majorant on the remaining addresses. -/
theorem item4_positiveCarry_sum {I : Type} (m : I → ℝ) (hm : Summable m)
    (a c : ℝ) :
    let w : Unit ⊕ Unit ⊕ Unit ⊕ I → ℝ :=
      Sum.elim (fun _ => a) (Sum.elim (fun _ => a) (Sum.elim (fun _ => a) (fun i => c * m i)))
    Summable w ∧ (∑' i, w i) = 3 * a + c * ∑' i, m i := by
  intro w
  let F (_ : Unit) := a
  let T (i : I) := c * m i
  let S₂ := Sum.elim F T
  let S₁ := Sum.elim F S₂
  have hF : Summable F := Summable.of_finite
  have hT : Summable T := hm.mul_left c
  have h₂ : Summable S₂ := Summable.sum _ hF hT
  have h₁ : Summable S₁ := Summable.sum _ hF h₂
  refine ⟨Summable.sum w hF h₁, ?_⟩
  have hw := Summable.tsum_sum (f := w) hF h₁
  have hS₁ := Summable.tsum_sum (f := S₁) hF h₂
  have hS₂ := Summable.tsum_sum (f := S₂) hF hT
  change (∑' i, w i) = (∑' i, F i) + (∑' i, S₁ i) at hw
  change (∑' i, S₁ i) = (∑' i, F i) + (∑' i, S₂ i) at hS₁
  change (∑' i, S₂ i) = (∑' i, F i) + (∑' i, T i) at hS₂
  rw [hw, hS₁, hS₂]
  simp only [F, tsum_fintype (L := SummationFilter.unconditional Unit), Fintype.sum_unique, T, tsum_mul_left]
  ring

/-- Keep the local carries on the raw root profile and use the
irrelevant damping for inherited carries. All contracted profiles
pass through the same fixed trim, independent of the base point. -/
theorem KernelChart.item4_positiveRootEnvelope_of_pretrim (D : KernelChart) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 1 ≤ b → ∀ j : ℕ,
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {I Y : Type} (U : Set Y) (H : Y → Hist (j + 1))
          (K : I → Y → JetKernel D.p) (tag : I → Bool)
          (g : Y → JetKernelOneStepPairingData D.p) (m : I → ℝ) (L : ℝ),
          Summable m → (∀ i, 0 ≤ m i) → 0 ≤ L →
          let s := infraredScale D.shell (j + 1)
          let t := infraredScale D.shell (j + 2)
          let R (y : Y) : KernelRoots D.p := ⟨I, fun i => K i y, tag⟩
          let V (y : Y) := D.rootInput (H y) ((R y).insert (D.oldLocal (H y)))
          let O (y : Y) := (V y).contract (g y)
          let V₀ (y : Y) := D.rootInput (H y)
            ((KernelRoots.mk Empty Empty.elim Empty.elim).insert (D.oldLocal (H y)))
          (∀ y ∈ U, ‖KernelChart.z (H y)‖ ≤ 1 / 96) →
          (∀ y ∈ U, ∀ i, (K i y).IsIrrelevant ∧ wickJoinedNormAt (K i y) κ b s ≤ ENNReal.ofReal (m i)) →
          (∀ y ∈ U, ∀ i, ((V₀ y).term i).normAt κ b t ≤ ENNReal.ofReal L) →
          let J := Unit ⊕ Unit ⊕ Unit ⊕ I
          let W := (JetKernelOneStepCanonicalSelfIndex × J) ⊕
            ((k : ℕ) × JetKernelOneStepColorDatum (k + 2) × (Fin (k + 2) → J))
          ∀ w : W → ℝ, Summable w → (∀ i, 0 ≤ w i) →
          (∀ y ∈ U, ∀ i, (wickJoinedReweight ((O y).term (.inr i)) κ s).pretrimNorm κ b s ≤
            ENNReal.ofReal (w i)) →
          ∃ v r : ContractIx J → ℝ, Summable v ∧ Summable r ∧ (∀ i, 0 ≤ v i ∧ 0 ≤ r i) ∧
            (∑' i, r i) ≤ (2 : ℝ) ^ (-(15 / 16 : ℝ)) * (∑' i, m i) + C * ∑' i, w i ∧
            ∀ y ∈ U, ∀ i, ((O y).term i).normAt κ b t ≤ ENNReal.ofReal (v i) ∧
              wickJoinedNormAt (D.rem (j + 2) ((O y).term i)) κ b t ≤ ENNReal.ofReal (r i) := by
  obtain ⟨cap, hcap, htrim⟩ := D.item4_rootEnvelope_of_joinedPretrim
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  obtain ⟨C, hC, htrim⟩ := htrim κ hκ hk
  refine ⟨C, hC, ?_⟩
  intro b hb j hv I Y U H K tag g m L hm hm₀ hL s t R V O V₀ hz hK hLoc J W w hw hw₀ hW
  let c := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let carry (a : ℝ) : J → ℝ :=
    Sum.elim (fun _ => a) (Sum.elim (fun _ => a) (Sum.elim (fun _ => a) (fun i => c * m i)))
  let v : ContractIx J → ℝ := Sum.elim (carry L) w
  let r : ContractIx J → ℝ := Sum.elim (carry 0) (fun i => C * w i)
  have hCw : Summable (fun i => C * w i) := hw.mul_left C
  have hcarry₀ (a : ℝ) (ha : 0 ≤ a) (i : J) : 0 ≤ carry a i := by
    rcases i with i | i | i | i
    · exact ha
    · exact ha
    · exact ha
    · exact mul_nonneg hc (hm₀ i)
  have hvL := (item4_positiveCarry_sum m hm L c).1
  have hvr := item4_positiveCarry_sum m hm 0 c
  have hrsum : (∑' i, r i) = c * (∑' i, m i) + C * ∑' i, w i := by
    have h := Summable.tsum_sum (f := r) hvr.1 hCw
    change (∑' i, r i) = (∑' i, carry 0 i) + ∑' i, C * w i at h
    rw [h, hvr.2, tsum_mul_left, mul_zero, zero_add]
  refine ⟨v, r, Summable.sum v hvL hw, Summable.sum r hvr.1 hCw, ?_, hrsum.le, ?_⟩
  · rintro (i | i)
    · exact ⟨hcarry₀ L hL i, hcarry₀ 0 le_rfl i⟩
    · exact ⟨hw₀ i, mul_nonneg hC.le (hw₀ i)⟩
  intro y hy i
  rcases i with i | i
  · change ((V y).term i).normAt κ b t ≤ ENNReal.ofReal (carry L i) ∧
      wickJoinedNormAt (D.rem (j + 2) ((V y).term i)) κ b t ≤ ENNReal.ofReal (carry 0 i)
    have hLocal (i : (V₀ y).Ix) :
        ((V₀ y).term i).normAt κ b t ≤ ENNReal.ofReal L ∧
        wickJoinedNormAt (D.rem (j + 2) ((V₀ y).term i)) κ b t ≤ ENNReal.ofReal 0 := by
      refine ⟨hLoc y hy i, ?_⟩
      simpa only [ENNReal.ofReal_zero] using
        (D.item4_localCarry_trimMass_zero (H y) κ b hκ (zero_lt_one.trans_le hb) (hz y hy) i).le
    rcases i with i | i | i | i
    · exact hLocal (.inl i)
    · exact hLocal (.inr (.inl i))
    · exact hLocal (.inr (.inr (.inl i)))
    · have hζ : ‖(1 + KernelChart.z (H y)) - 1‖ ≤ 1 / 96 := by
        simpa only [add_sub_cancel_left] using hz y hy
      exact D.item4_inheritedCarry_bound_of_joined (j + 1) (K i y) (hK y hy i).1 _ hζ κ b hκ
        (zero_lt_one.trans_le hb) (m i) (hm₀ i) (hK y hy i).2
  · let F (i : W) (y : Y) := (O y).term (.inr i)
    change (F i y).normAt κ b t ≤ ENNReal.ofReal (w i) ∧
      wickJoinedNormAt (D.rem (j + 2) (F i y)) κ b t ≤ ENNReal.ofReal (C * w i)
    exact htrim b hb (j + 1) hv U F w hw₀ hW y hy i

end TiltedIsing.Impl.RG.Packet3
