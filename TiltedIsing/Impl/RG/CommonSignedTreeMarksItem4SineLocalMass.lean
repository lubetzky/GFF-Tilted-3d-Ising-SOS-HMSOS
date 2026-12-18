-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineLocalBranch
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksTaylorCovarianceSeed

import TiltedIsing.Impl.RG.CommonSignedTreeMarksBranchSlots
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import Mathlib.Tactic

/-! # A local sine birth at the actual moving pairing -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

/-- A resolved family of local replacements and its ordinary siblings
pay the split sine mass on a moving pairing. The charged directional slope uses
its signed displacement before the absolute value, so its cost is
bounded in the dimensionless shell units. -/
theorem KernelChart.item4_sineLocalResolvedBranch_pretrim_of_splitBudget
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p)
        {T : Type} (L : T → Type) [∀ t, Fintype (L t)]
        (mark : ∀ t, L t → SineLocalMark) (coef : ∀ t, L t → ℂ),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ M b : ℝ},
          let s := infraredScale D.shell (j + 1)
          ∀ S : SineBranchShellControl g κ s c₁ cΓ M,
            1 ≤ b → 0 ≤ M →
          let ζ := 1 + KernelChart.z H
          ζ ≠ 0 →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
          ∀ x : ℝ, 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
          (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents a,
            D.sineInputActivity H R a u κ b s S.radius) ≤ ENNReal.ofReal x →
          ∀ A : ℝ, 0 ≤ A →
          (∑' t, ∑ w : L t, ENNReal.ofReal (D.sineLocalMarkActivity H (mark t w) (coef t w) b M)) ≤
            ENNReal.ofReal A →
          let K (t : T) := JetKernel.tsum (fun w : L t => D.sineLocalMarkKernel H (mark t w) (coef t w))
          let U := D.taylorMarkInput H R
          let B (a : SingleMarkBranchIx U.Ix T) :=
            let children := Fin.insertNth a.2.2.1 (α := fun _ => JetKernel D.p) (K a.2.2.2.1)
              (fun i => U.term (a.2.2.2.2 i))
            ((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1 children).smul
              ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ
          (∑' a, (wickJoinedReweight (B a) κ s).pretrimNorm κ b s) ≤
            ENNReal.ofReal (2 * (c₁ / cΓ) * x * A) := by
  let sampler : JetSamplingKernel := D.sampler
  obtain ⟨cap, hcap, htuple⟩ := sineBranchChild_tuple_pretrimMass_le_of_finiteAt
  refine ⟨cap, hcap, fun κ hκ hk => ?_⟩
  have htuple := htuple κ hκ hk
  intro j H R g T L instL mark coef hvalid c₁ cΓ M b s S hb hM ζ hζ hreserve hR x hx hsmall hinput
    A hA hCost K U B
  have hb' : 0 < b := zero_lt_one.trans_le hb
  let J := Unit ⊕ Unit ⊕ Unit ⊕ R.Ix
  let I : J ⊕ T → Type
    | .inl a => sineAddressComponents a
    | .inr t => L t
  letI instI (a : J ⊕ T) : Fintype (I a) := by
    cases a with
    | inl a => exact sineAddressComponentsFintype a
    | inr t => exact instL t
  let X (a : J ⊕ T) : I a → SineBranchChild D.p := by
    cases a with
    | inl a => exact D.sineOrdinaryBranchChild H R a
    | inr t => exact fun w => D.sineLocalBranchChild H (mark t w) (coef t w)
  let G (a : J ⊕ T) := ∑ u : I a, wickSineLabelActivity b s
    (fun _ => (X a u).chargedSlice κ s S.radius)
  have hX (a : J ⊕ T) (u : I a) : (X a u).FiniteAt κ b s := by
    cases a with
    | inl a => exact D.sineOrdinaryBranchChild_finiteAt_of_joined H R a u S.shell.scale_pos hR
    | inr t => exact D.sineLocalBranchChild_finiteAt H (mark t u) (coef t u) κ b
  have hOrd (a : J) : G (.inl a) =
      ∑ u : sineAddressComponents a, D.sineInputActivity H R a u κ b s S.radius := by
    apply Finset.sum_congr rfl
    intro u _
    exact D.sineOrdinaryBranchChild_activity H R a u κ b s S.radius
  have hMark (t : T) : G (.inr t) ≤
      ∑ w : L t, ENNReal.ofReal (D.sineLocalMarkActivity H (mark t w) (coef t w) b M) := by
    exact Finset.sum_le_sum fun w _ =>
      D.sineLocalBranchChild_activity_le H (mark t w) (coef t w) κ b S.radius M
        hb' S.radius_nonneg S.radius_le
  have hOrdSum : (∑' a : J, G (.inl a)) ≤ ENNReal.ofReal x := by
    simpa only [hOrd] using hinput
  have hMarkSum : (∑' t : T, G (.inr t)) ≤ ENNReal.ofReal A :=
    (ENNReal.tsum_le_tsum hMark).trans hCost
  have hG (a : J ⊕ T) : G a < ⊤ := by
    cases a with
    | inl a =>
      exact (ENNReal.le_tsum a).trans_lt (hOrdSum.trans_lt ENNReal.ofReal_lt_top)
    | inr t =>
      exact (ENNReal.le_tsum t).trans_lt (hMarkSum.trans_lt ENNReal.ofReal_lt_top)
  have hOS (a : J) : JetKernel.tsum (fun u : I (.inl a) => (X (.inl a) u).kernel) = U.term a := by
    apply JetKernel.ext_value
    funext n l y
    have h := D.oldUnitSineInput_value_eq_sum hD H R n l y
    simpa only [JetKernel.tsum, tsum_fintype, X, D.sineOrdinaryBranchChild_kernel,
      U, KernelChart.taylorMarkInput] using (h.2 a).symm
  have hMS (t : T) :
      JetKernel.tsum (fun w : I (.inr t) => (X (.inr t) w).kernel) = K t := by
    apply JetKernel.ext_value
    funext n l y
    change (∑' w : L t, (D.sineLocalBranchChild H (mark t w) (coef t w)).kernel.value n l y) = _
    simp only [K, JetKernel.tsum, D.sineLocalBranchChild_kernel]
  let F (a : SingleMarkBranchIx J T) := (wickJoinedReweight (B a) κ s).pretrimNorm κ b s
  have hFtuple (r : ℕ) (slot : Fin (r + 2)) (selected : T) (siblings : Fin (r + 1) → J) :
      (∑' d, F ⟨r, d, slot, selected, siblings⟩) ≤
        ENNReal.ofReal (4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
          ∏ i, G (singleMarkChildren Sum.inl Sum.inr slot selected siblings i) := by
    let a : Fin (r + 2) → J ⊕ T := singleMarkChildren Sum.inl Sum.inr slot selected siblings
    let Cmp (i : Fin (r + 2)) := I (a i)
    letI instT (i : Fin (r + 2)) : Fintype (Cmp i) := instI (a i)
    let P (v : J ⊕ T) := JetKernel.tsum (fun u : I v => (X v u).kernel)
    have hwords : (fun i => JetKernel.tsum (fun u : Cmp i => (X (a i) u).kernel)) =
        Fin.insertNth slot (α := fun _ => JetKernel D.p) (K selected)
          (fun i => U.term (siblings i)) := by
      funext i
      refine Fin.succAboveCases slot ?_ (fun l => ?_) i
      · have ha : a slot = .inr selected := Fin.insertNth_apply_same (α := fun _ => J ⊕ T) slot _ _
        rw [Fin.insertNth_apply_same]
        exact (congrArg P ha).trans (hMS selected)
      · have ha : a (slot.succAbove l) = .inl (siblings l) :=
          Fin.insertNth_apply_succAbove (α := fun _ => J ⊕ T) slot _ _ l
        rw [Fin.insertNth_apply_succAbove]
        exact (congrArg P ha).trans (hOS (siblings l))
    have he := htuple D.shell (j + 1) hvalid S.shell S.displacement S.radius_nonneg rfl hb'
      S.lines ζ hζ hreserve Cmp (fun i u => X (a i) u) (fun i u => hX (a i) u)
      (fun i => hG (a i))
    dsimp only at he
    rw [hwords] at he
    simpa only [F, B, a, G, one_div, inv_pow] using he
  have hlam : 0 ≤ c₁ / cΓ := div_nonneg S.shell.line_pos.le S.shell.gram_pos.le
  have hF : (∑' a, F a) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x * A) :=
    singleMarkBranchSeries_le_of_tuple_mass Sum.inl Sum.inr G (c₁ / cΓ) x A hlam hx hA hsmall
      hOrdSum hMarkSum F hFtuple
  exact hF

/-- One local replacement and its ordinary siblings pay the split
sine mass on a moving pairing. The charged directional slope uses
its signed displacement before the absolute value, so its cost is
bounded in the dimensionless shell units. -/
theorem KernelChart.item4_sineLocalMarkedBranch_pretrim_of_splitBudget
    (D : KernelChart) (hD : D.loc = .sine) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∀ {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p)
        (g : JetKernelOneStepPairingData D.p) (m : SineLocalMark) (c : ℂ),
        @JetSamplingKernel.Valid D.sampler D.shell (j + 2) →
        ∀ {c₁ cΓ M b : ℝ},
          let s := infraredScale D.shell (j + 1)
          ∀ S : SineBranchShellControl g κ s c₁ cΓ M,
            1 ≤ b → 0 ≤ M →
          let ζ := 1 + KernelChart.z H
          ζ ≠ 0 →
          1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
          (∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤) →
          ∀ x : ℝ, 0 ≤ x → (c₁ / cΓ) * x ≤ 1 →
          (∑' a : Unit ⊕ Unit ⊕ Unit ⊕ R.Ix, ∑ u : sineAddressComponents a,
            D.sineInputActivity H R a u κ b s S.radius) ≤ ENNReal.ofReal x →
          let A := D.sineLocalMarkActivity H m c b M
          let U := D.taylorMarkInput H R
          let B (a : SingleMarkBranchIx U.Ix Unit) :=
            let K := Fin.insertNth a.2.2.1 (α := fun _ => JetKernel D.p) (D.sineLocalMarkKernel H m c)
              (fun i => U.term (a.2.2.2.2 i))
            ((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1 K).smul
              ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ
          (∑' a, (wickJoinedReweight (B a) κ s).pretrimNorm κ b s) ≤
            ENNReal.ofReal (2 * (c₁ / cΓ) * x * A) := by
  obtain ⟨cap, hcap, hMass⟩ := D.item4_sineLocalResolvedBranch_pretrim_of_splitBudget hD
  refine ⟨cap, hcap, fun κ hκ hκcap => ?_⟩
  intro j H R g m c hvalid c₁ cΓ M b s S hb hM ζ hζ hreserve hR x hx hsmall hinput A U B
  have hA : 0 ≤ A := D.sineLocalMarkActivity_nonneg H m c b M hM
  have hCost : (∑' _ : Unit, ∑ _ : Unit, ENNReal.ofReal A) ≤ ENNReal.ofReal A := by
    rw [tsum_fintype, Fintype.sum_unique, Fintype.sum_unique]
  have h := hMass κ hκ hκcap H R g (fun _ : Unit => Unit)
    (fun _ _ => m) (fun _ _ => c) hvalid S hb hM hζ hreserve hR x hx hsmall hinput A hA hCost
  have hK : JetKernel.tsum (fun _ : Unit => D.sineLocalMarkKernel H m c) = D.sineLocalMarkKernel H m c := by
    apply JetKernel.ext_value
    funext n l y
    simp only [JetKernel.tsum, tsum_fintype, Fintype.sum_unique]
  simpa only [hK, B] using h

end TiltedIsing.Impl.RG.Packet3
