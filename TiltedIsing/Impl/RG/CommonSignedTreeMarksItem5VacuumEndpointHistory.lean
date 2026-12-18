-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEndpointChildren
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumEngineering

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumProductionSlices

/-! # Count the shell-zero vacuum label in endpoint norm units -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

private theorem vacuumInitialLabelBudget_cast {D : KernelChart} (B : Item5PrimitivePrefix D)
    (κ s : ℝ) (w : SourceWord) {n m : ℕ} (h : n = m) (l : Fin n → JetLeg) :
    B.vacuumInitialLabelBudget κ s w n l =
      B.vacuumInitialLabelBudget κ s w m (fun j => l (Fin.cast h.symm j)) := by
  cases h
  rfl

/-- The complete-label mask on the original input-word length agrees with
the color mask on the corresponding degree. -/
private theorem vacuumMaskedBudget_eq {D : KernelChart} (B : Item5PrimitivePrefix D)
    {r : ℕ} (c : SourceRGVacuumColorDatum r) (i : Fin r) (κ s : ℝ) (w : SourceWord) :
    (∑ l, if c.mask i l then B.vacuumInitialLabelBudget κ s w (c.family.words i).length l else 0) =
      ∑ l, if jetKernelOneStepWordColorMask (c.color i) l then
        B.vacuumInitialLabelBudget κ s w (c.degree i + 2) l else 0 := by
  let f := c.family.words i
  let n := c.degree i + 2
  let h : f.length = n := c.length i
  let E : (Fin f.length → JetLeg) ≃ (Fin n → JetLeg) :=
    Equiv.arrowCongr (finCongr h) (Equiv.refl JetLeg)
  refine Fintype.sum_equiv E _ _ (fun l => ?_)
  have hm : c.mask i l ↔ jetKernelOneStepWordColorMask (c.color i) (E l) := by
    unfold SourceRGVacuumColorDatum.mask jetKernelOneStepWordColorMask
    constructor
    · intro H j
      change (l (Fin.cast h.symm j)).1.val % 2 = 0 ↔ c.color i j = true
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using H (Fin.cast h.symm j)
    · intro H j
      have H' := H (Fin.cast h j)
      change (l (Fin.cast h.symm (Fin.cast h j))).1.val % 2 = 0 ↔ _ at H'
      simpa only [Fin.cast_cast, Fin.cast_eq_self] using H'
  exact if_congr hm (vacuumInitialLabelBudget_cast B κ s w h l) rfl

/-- At one canonical vacuum colour, ordered allocation, and complete
Wick history, the measured shell-zero label sums in its center. Each
child carries only the endpoint label budget selected by its colour.
The root selected by the first source pays the common translation. -/
theorem vacuumLabel_zero_sum_le_of_endpointMass
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0)
    (e : PosWord) (d : Item5VacuumColor)
    (owner : Fin (e.1 :: e.2).length → Fin (d.1 + 1)) (h : ChannelIx d.2.family)
    {κ b ρ c₁ cΓ : ℝ} (hb : 0 < b) (hρ : 0 < ρ)
    (S : JetKernelTreeShellControl (B.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    {C : ENNReal} (hC : C < ⊤) :
    let c := d.2
    let s := infraredScale D.shell 0
    let f : SourceWord := e.1 :: e.2
    let q := vacuumPairs c
    wickJoinedNormAt B.ordinary κ b s < ⊤ →
    item5EndpointMass (Item5Expansion.positiveWords B.initial) κ b s ρ ≤ C →
    let lab (z : Fin (q + q) → JetLeg × Pt) : d.Label e := ⟨owner, h, z, fun _ _ => .regular⟩
    let row (z : Fin (q + q) → JetLeg × Pt) :=
      ‖(lab z).coefficient c.mask (B.paired 0).value
        (fun w _ => (B.centeredProductionState 0).component (fun i : Fin 1 => B.history i.val)
          (B.source 0) w) (fun i => (Fin.cast c.vacuum i).elim0) (fun i => (Fin.cast c.vacuum i).elim0)‖
    let mass (i : Fin (d.1 + 1)) :=
      ∑ l, if jetKernelOneStepWordColorMask (c.color i) l then
        B.vacuumInitialLabelBudget κ s (subword f owner i) (c.degree i + 2) l else 0
    Summable row ∧ (∑' z, row z) ≤
      ((f.length.factorial : ℝ)⁻¹ * ∏ i, ((subword f owner i).length.factorial : ℝ)) *
        (((d.1 + 1).factorial : ℝ)⁻¹ * ‖jetKernelOneStepDatumNormalization c.family‖ *
          ((cΓ * s) ^ (q - d.1) * (c₁ / s) ^ d.1)) * ∏ i, mass i := by
  intro c s f q hO hMass lab row mass
  let I := Fin (d.1 + 1)
  let root := owner 0
  let word := subword f owner
  let n (i : I) := (c.family.words i).length
  let pivot (i : I) : Fin (n i) := ⟨0, by dsimp only [n]; rw [c.length]; omega⟩
  let P (i : I) := {z : Fin (n i) → JetLeg × Pt // (z (pivot i)).2 = 0}
  let K (i : I) (l : Fin (n i) → JetLeg) (x : Fin (n i) → Pt) :=
    (s : ℂ) ^ jetWordOrder l *
      (if c.mask i l then B.sourcePrepared 0 (word i) (n i) l x else 0)
  let M (i : I) :=
    ∑ l, if c.mask i l then B.vacuumInitialLabelBudget κ s (word i) (n i) l else 0
  have hchild (w : SourceWord) {k : ℕ} (hk : 2 ≤ k) (p : Fin k)
      (mask : (Fin k → JetLeg) → Prop) :
      let U (l : Fin k → JetLeg) (x : Fin k → Pt) :=
        (s : ℂ) ^ jetWordOrder l * (if mask l then B.sourcePrepared 0 w k l x else 0)
      let N := ∑ l, if mask l then B.vacuumInitialLabelBudget κ s w k l else 0
      (∃ A : {z : Fin k → JetLeg × Pt // (z p).2 = 0} → ℝ,
        (∀ z, 0 ≤ A z) ∧ Summable A ∧
        (∀ t z, ‖U (Prod.fst ∘ z.val) (fun j => (z.val j).2 + t)‖ ≤ A z) ∧
        (∑' z, A z) = N) ∧
      (w ≠ [] → Summable (fun z => ‖U (Prod.fst ∘ z) (Prod.snd ∘ z)‖) ∧
        (∑' z, ‖U (Prod.fst ∘ z) (Prod.snd ∘ z)‖) = N) := by
    obtain ⟨k, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
    exact B.vacuumInitialMaskedEnvelope_of_endpointMass hz w k p mask S.kappa_nonneg hb hρ hC hO hMass
  have hchild' (i : I) := hchild (word i)
    (show 2 ≤ n i by dsimp only [n]; rw [c.length]; omega) (pivot i) (c.mask i)
  have hex (i : I) :
      ∃ A : P i → ℝ, (∀ z, 0 ≤ A z) ∧ Summable A ∧
        (∀ t z, ‖K i (Prod.fst ∘ z.val) (fun j => (z.val j).2 + t)‖ ≤ A z) ∧
        (∑' z, A z) = M i := (hchild' i).1
  choose A hA hAs hK hM using hex
  have hroot : word root ≠ [] := subword_ownerAt_ne_nil f owner 0
  have hR : Summable (fun z => ‖K root (Prod.fst ∘ z) (Prod.snd ∘ z)‖) ∧
      (∑' z, ‖K root (Prod.fst ∘ z) (Prod.snd ∘ z)‖) = M root := (hchild' root).2 hroot
  have H := B.vacuumLabel_zero_sum_le_of_childSlices e d owner h S pivot A hA hAs
    (fun i _ => hK i) hR.1
  dsimp only at H
  have hN (i : I) : (if i = root then ∑' z, ‖K root (Prod.fst ∘ z) (Prod.snd ∘ z)‖
      else ∑' z, A i z) = mass i := by
    have he : M i = mass i := vacuumMaskedBudget_eq B c i κ s (word i)
    by_cases hi : i = root
    · subst i
      exact (ite_eq_left rfl).trans (hR.2.trans he)
    · exact (ite_eq_right hi).trans ((hM i).trans he)
  let fac : ℂ := (f.length.factorial : ℂ)⁻¹ * ((d.1 + 1).factorial : ℂ)⁻¹ *
    jetKernelOneStepDatumNormalization c.family * ∏ i, ((word i).length.factorial : ℂ)
  have hbound := H.2
  change (∑' z, row z) ≤ ‖fac‖ *
    ((cΓ * s) ^ (q - d.1) * (∏ i, if i = root then
      ∑' z, ‖K root (Prod.fst ∘ z) (Prod.snd ∘ z)‖ else ∑' z, A i z) * (c₁ / s) ^ d.1) at hbound
  simp_rw [hN] at hbound
  refine ⟨H.1, hbound.trans_eq ?_⟩
  unfold fac word
  simp only [norm_mul, norm_inv, Complex.norm_natCast, norm_prod]
  ring

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
