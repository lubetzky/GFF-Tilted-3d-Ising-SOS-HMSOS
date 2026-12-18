-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBirthLabel
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PlainBirthEnvelope
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchPropagation

import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SineBranchEnvelope

/-! # Common majorant for the complete positive-shell sine covariance addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

/-- The common incoming label profile is evaluated at the exact child
word of the selected Wick history. Component and cofactor slots remain
in the index. -/
@[expose] noncomputable def item4SineBirthEnvelope {I : Type}
    (b s c₁ cΓ η : ℝ) (ζmin : ℂ)
    (F : (i : Unit ⊕ Unit ⊕ Unit ⊕ I) → (n : ℕ) → (Fin (n + 2) → Bool) →
      sineAddressComponents i → (Fin (n + 2) → JetLeg) → ℝ)
    (i : FreshBranchMarkIndex I) : ℝ :=
  let d := i.1.2.1
  let ch := i.1.2.2
  item4MarkedLabelEnvelope d b s c₁ cΓ η ζmin
    (fun l a => F (ch l) (d.degree l) (d.color l) (i.2.1 l)
      (fun v => a (Fin.cast (d.length l).symm v))) i.2.2

private theorem item4SineBirthEnvelope_nonneg {I : Type}
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hη : 0 ≤ η)
    (ζ : ℂ)
    (F : (i : Unit ⊕ Unit ⊕ Unit ⊕ I) → (n : ℕ) → (Fin (n + 2) → Bool) →
      sineAddressComponents i → (Fin (n + 2) → JetLeg) → ℝ)
    (hF : ∀ i n c u l, 0 ≤ F i n c u l) (i : FreshBranchMarkIndex I) :
    0 ≤ item4SineBirthEnvelope b s c₁ cΓ η ζ F i :=
  item4MarkedLabelEnvelope_nonneg i.1.2.1 hb hs hc₁ hcΓ hη ζ _ (fun _ _ => hF _ _ _ _ _) i.2.2

/-- Sum the positive-shell sine majorant over ordered child tuples, their
components, compatible histories, complete labels, and marked slots. -/
theorem item4_sineBirthEnvelope_summable_of_colorProfile {I : Type}
    {b s c₁ cΓ η : ℝ} (hb : 0 < b) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hη : 0 ≤ η)
    (ζ : ℂ) (hζ : ζ ≠ 0)
    (hBranch : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt ((5 / 4) * cΓ) / b) ≤ 1) :
    let J := Unit ⊕ Unit ⊕ Unit ⊕ I
    ∀ (F : (i : J) → (n : ℕ) → (Fin (n + 2) → Bool) →
        sineAddressComponents i → (Fin (n + 2) → JetLeg) → ℝ)
      (hF : ∀ i n c u l, 0 ≤ F i n c u l)
      (A : J → ℕ → ℝ) (hA : ∀ i n, 0 ≤ A i n) (hAs : ∀ i, Summable (A i))
      (m : ℝ) (hm : 0 ≤ m) (hsmall : 2 * (c₁ / cΓ) * m ≤ 1),
      (∑' i, ENNReal.ofReal (∑' n, A i n)) ≤ ENNReal.ofReal m →
      (∀ i n, (∑ c : Fin (n + 2) → Bool, ∑ u : sineAddressComponents i, ∑ l : Fin (n + 2) → JetLeg,
         ((((n + 2 : ℕ) + 1 : ℝ) ^ 2) * (F i n c u l * sineBranchDegreeWeight b s (n + 2)))) ≤ A i n) →
      let w := item4SineBirthEnvelope b s c₁ cΓ η ζ F
      (∀ i : FreshBranchMarkIndex I, 0 ≤ w i) ∧ Summable w := by
  intro J F hF A hA hAs m hm hsmall hMass hProfile w
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt ((5 / 4) * cΓ) / b
  let lam := 2 * (c₁ / cΓ)
  let L (i : J) (n : ℕ) (c : Fin (n + 2) → Bool) (u : sineAddressComponents i) : ℝ :=
    ∑ l : Fin (n + 2) → JetLeg,
      (((n + 2 : ℕ) + 1 : ℝ) ^ 2) * (F i n c u l * sineBranchDegreeWeight b s (n + 2))
  let C (i : J) (n : ℕ) (c : Fin (n + 2) → Bool) := ∑ u : sineAddressComponents i, L i n c u
  have hL i n c u : 0 ≤ L i n c u := by
    dsimp only [L]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _)
      (mul_nonneg (hF i n c u l) (by unfold sineBranchDegreeWeight; positivity))
  have hC i n c : 0 ≤ C i n c := Finset.sum_nonneg fun u _ => hL i n c u
  let B := (r : ℕ) × JetKernelOneStepColorDatum (r + 2) × (Fin (r + 2) → J)
  let v (z : B) := sineBranchWeight z.2.1 a τ lam * ∏ l, C (z.2.2 l) (z.2.1.degree l) (z.2.1.color l)
  have hv z : 0 ≤ v z :=
    mul_nonneg (by dsimp only [sineBranchWeight, a, τ, lam]; positivity)
      (Finset.prod_nonneg fun l _ => hC _ _ _)
  have hsum : Summable v := (item4_sineBranchEnvelope_sum_of_colorProfile A hA hAs C hC hProfile
    (a := a) (τ := τ) (lam := lam) (by dsimp only [a]; positivity)
    (by dsimp only [τ]; positivity) (by dsimp only [lam]; positivity) hBranch hm hsmall hMass).1
  have hw i : 0 ≤ w i := item4SineBirthEnvelope_nonneg hb hs hc₁ hcΓ hη ζ F hF i
  have hrow (z : B) (u : (i : Fin (z.1 + 2)) → sineAddressComponents (z.2.2 i)) :
      (∑ i : WickMarkedRootIndex z.2.1.family, w ⟨z, u, i⟩) ≤
        (250 * η) * (sineBranchWeight z.2.1 a τ lam *
          ∏ i, L (z.2.2 i) (z.2.1.degree i) (z.2.1.color i) (u i)) := by
    let d := z.2.1
    let ch := z.2.2
    let P (i : Fin (z.1 + 2)) (l : Fin (d.family.words i).length → JetLeg) :=
      F (ch i) (d.degree i) (d.color i) (u i) (fun v => l (Fin.cast (d.length i).symm v))
    let M i := (∑ l, P i l) * sineBranchDegreeWeight b s (d.degree i + 2)
    refine (item4_markedLabelEnvelope_sum_le d hb hs hc₁ hcΓ hη ζ hζ P (fun _ _ => hF _ _ _ _ _)
      M (fun _ => le_rfl)).trans_eq ?_
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    dsimp only [M, L]
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 2
    let e := Equiv.arrowCongr (finCongr (d.length i)).symm (Equiv.refl JetLeg)
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [P]
    have he : (fun j => (e l) (Fin.cast (d.length i).symm j)) = l := by
      funext j
      simp [e, Equiv.arrowCongr, finCongr]
    rw [he]
  have hfinite : (∑' i, ENNReal.ofReal (w i)) < ⊤ := by
    change (∑' i : FreshBranchMarkIndex I, ENNReal.ofReal (w i)) < ⊤
    rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' z : B, ENNReal.ofReal (250 * η) * ENNReal.ofReal (v z) := by
        apply ENNReal.tsum_le_tsum
        intro z
        rw [ENNReal.tsum_sigma', tsum_fintype, ← ENNReal.ofReal_mul (by positivity)]
        simp_rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw ⟨z, _, i⟩)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => hw ⟨z, _, _⟩))]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ ≤ ∑ u : (i : Fin (z.1 + 2)) → sineAddressComponents (z.2.2 i),
              (250 * η) * (sineBranchWeight z.2.1 a τ lam *
                ∏ i, L (z.2.2 i) (z.2.1.degree i) (z.2.1.color i) (u i)) :=
            Finset.sum_le_sum fun u _ => hrow z u
          _ = _ := by
            rw [← Finset.mul_sum, ← Finset.mul_sum, ← Fintype.prod_sum]
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_left, ← ENNReal.ofReal_tsum_of_nonneg hv hsum]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  exact ⟨hw, (ENNReal.summable_toReal hfinite.ne).congr (fun i => ENNReal.toReal_ofReal (hw i))⟩

end TiltedIsing.Impl.RG.Packet3
