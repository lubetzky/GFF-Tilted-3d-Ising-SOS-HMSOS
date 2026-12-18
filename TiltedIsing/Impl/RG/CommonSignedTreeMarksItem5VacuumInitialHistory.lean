-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumInitialMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRegularMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredPrefix
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5CenteredRegular
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PreparedSineComponents
import TiltedIsing.Impl.RG.CommonSignedTreeMarksFirstPencilBudget

/-! # The actual shell-zero vacuum label as a regular Wick history -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- With zero incoming ratio, the prepared shell-zero word is exactly
the ordinary endpoint at the empty word or the corresponding ordered
positive endpoint. -/
theorem Item5PrimitivePrefix.sourcePrepared_zero_eq_endpoint
    {D : KernelChart} (B : Item5PrimitivePrefix D) (hz : (B.history 0).2 = 0) (f : SourceWord) :
    B.sourcePrepared 0 f =
      match f with
      | [] => B.ordinary.value
      | e :: es => B.initial (e, es) := by
  let H : Hist 0 := fun i => B.history i.val
  have hζ : KernelChart.z H = 0 := hz
  have hS := congrFun (B.centeredProductionState_prepared 0) f
  rw [← hS]
  change (⟨B.ordinary, B.initial⟩ : Item5CenteredState D).prepared H (B.source 0) f = _
  cases f with
  | nil =>
    change (D.input H B.ordinary).value = B.ordinary.value
    rw [D.first_input_eq_endpoint H hζ]
  | cons e es =>
    funext n l x
    change sourceRGRawAdd (sourceRGRawNormalize (1 + KernelChart.z H) (B.initial (e, es)))
      (if (0 : ℕ) ≠ 0 ∧ es = [] then sourceLocal e (B.source 0 e) else 0) n l x =
        B.initial (e, es) n l x
    simp [hζ, sourceRGRawAdd, sourceRGRawNormalize]

/-- At shell zero a selected complete vacuum label reads the literal
prepared input on each allocated source word. Its complex coefficient
contains the original input, sibling and source factorials. -/
theorem Item5PrimitivePrefix.vacuumLabel_zero_eq_regularHistory
    {D : KernelChart} (B : Item5PrimitivePrefix D) (e : PosWord)
    (d : Item5VacuumColor) (a : d.Label e)
    (hc : ∀ i, a.2.2.2 i (Finset.mem_univ i) = .regular) :
    let c := d.2
    let f : SourceWord := e.1 :: e.2
    let z := a.2.2.1
    let l (i : Fin _) : JetLeg := (Fin.cast c.vacuum i).elim0
    let x (i : Fin _) : Pt := (Fin.cast c.vacuum i).elim0
    let K (i : Fin (d.1 + 1)) := B.sourcePrepared 0 (subword f a.1 i)
    a.coefficient c.mask (B.paired 0).value
      (fun w _ => (B.centeredProductionState 0).component (fun i : Fin 1 => B.history i.val)
        (B.source 0) w) l x =
      ((f.length.factorial : ℂ)⁻¹ * ((d.1 + 1).factorial : ℂ)⁻¹ *
        jetKernelOneStepDatumNormalization c.family *
        (∏ i, ((subword f a.1 i).length.factorial : ℂ))) *
        (jetKernelOneStepInputProduct c.family (sourceRGRawMaskedInput c.family c.mask K)
            (jetKernelOneStepOccurrences z l x) *
          renormalizedVertexBBFChannel c.family (jetKernelOneStepCovariance (B.paired 0).value z)
            a.2.1.1.val a.2.1.2.val) := by
  intro c f z l x K
  let H : Hist 0 := fun i => B.history i.val
  have hU (i : Fin (d.1 + 1)) :
      (B.centeredProductionState 0).component H (B.source 0) (subword f a.1 i)
        (a.2.2.2 i (Finset.mem_univ i)) = ⟨K i, none⟩ := by
    rw [hc]
    have hprep := congrFun (B.centeredProductionState_prepared 0) (subword f a.1 i)
    have hs : ¬ (D.loc = .sine ∧ (0 : ℕ) ≠ 0 ∧ subword f a.1 i = []) := fun h => h.2.1 rfl
    simp only [Item5CenteredState.component, ite_eq_right hs]
    exact congrArg (fun W => (⟨W, none⟩ : Item5InputComponent.Value)) hprep
  unfold Item5CenteredUnmarkedAddress.coefficient
  change _ * item5CenteredRow c.family a.2.1 c.mask (B.paired 0).value
    (fun i => (B.centeredProductionState 0).component H (B.source 0) (subword f a.1 i)
      (a.2.2.2 i (Finset.mem_univ i))) (jetKernelOneStepOccurrences z l x) = _
  rw [show (fun i => (B.centeredProductionState 0).component H (B.source 0) (subword f a.1 i)
    (a.2.2.2 i (Finset.mem_univ i))) = fun i => ⟨K i, none⟩ from funext hU]
  rw [item5_centeredRow_regular c.family a.2.1 c.mask (B.paired 0).value K z l x]
  rfl

/-- Quantitative integration of the actual shell-zero vacuum labels at a
fixed ordered allocation and complete Wick history. The first source
selects the absolute child and every other child uses a relative slice.
The original Taylor allocation and both field and sibling factorials
remain on the result. -/
theorem Item5PrimitivePrefix.vacuumLabel_zero_sum_le_of_childSlices
    {D : KernelChart} (B : Item5PrimitivePrefix D) (e : PosWord) (d : Item5VacuumColor)
    (owner : Fin (e.1 :: e.2).length → Fin (d.1 + 1)) (h : ChannelIx d.2.family)
    {κ c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (B.paired 0) κ (infraredScale D.shell 0) c₁ cΓ)
    (pivot : (i : Fin (d.1 + 1)) → Fin (d.2.family.words i).length)
    (A : (i : Fin (d.1 + 1)) →
      {z : Fin (d.2.family.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} → ℝ)
    (hA : ∀ i z, 0 ≤ A i z) (hAs : ∀ i, Summable (A i)) :
    let c := d.2
    let s := infraredScale D.shell 0
    let f : SourceWord := e.1 :: e.2
    let q := vacuumPairs c
    let root := owner 0
    let K := sourceRGRawMaskedInput c.family c.mask (fun i => B.sourcePrepared 0 (subword f owner i))
    let K' (i : Fin (d.1 + 1)) (l : Fin (c.family.words i).length → JetLeg)
        (x : Fin (c.family.words i).length → Pt) := (s : ℂ) ^ jetWordOrder l * K i l x
    (∀ (i : Fin (d.1 + 1)), i ≠ root → ∀ (t : Pt)
        (z : {z : Fin (c.family.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}),
      ‖K' i (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖ ≤ A i z) →
    Summable (fun z : Fin (c.family.words root).length → JetLeg × Pt =>
      ‖K' root (Prod.fst ∘ z) (Prod.snd ∘ z)‖) →
    let N (i : Fin (d.1 + 1)) := if i = root then
      ∑' z : Fin (c.family.words root).length → JetLeg × Pt,
        ‖K' root (Prod.fst ∘ z) (Prod.snd ∘ z)‖
      else ∑' z, A i z
    let fac : ℂ :=
      (f.length.factorial : ℂ)⁻¹ * ((d.1 + 1).factorial : ℂ)⁻¹ *
        jetKernelOneStepDatumNormalization c.family * (∏ i, ((subword f owner i).length.factorial : ℂ))
    let lab (z : Fin (q + q) → JetLeg × Pt) : d.Label e := ⟨owner, h, z, fun _ _ => .regular⟩
    let row (z : Fin (q + q) → JetLeg × Pt) :=
      ‖(lab z).coefficient c.mask (B.paired 0).value
        (fun w _ => (B.centeredProductionState 0).component (fun i : Fin 1 => B.history i.val)
          (B.source 0) w) (fun i => (Fin.cast c.vacuum i).elim0) (fun i => (Fin.cast c.vacuum i).elim0)‖
    Summable row ∧ (∑' z, row z) ≤ ‖fac‖ * ((cΓ * s) ^ (q - d.1) * (∏ i, N i) * (c₁ / s) ^ d.1) := by
  classical
  intro c s f q root K K' hK hRoot N fac lab row
  let n := firstTreeRoleCount (jetKernelOneStepInputRole c.selection
    (fun i j => jetKernelOneStepColorRepresentative (c.color i j))) .external
  let H : Hist 0 := fun i => B.history i.val
  let l (i : Fin n) : JetLeg := (Fin.cast c.vacuum i).elim0
  let x (i : Fin n) : Pt := (Fin.cast c.vacuum i).elim0
  let C := jetKernelOneStepCovariance (B.paired 0).value (q := q)
  let F (u : Fin (q + q + n) → JetLeg × Pt) :=
    ‖jetKernelOneStepInputProduct c.family K u *
      renormalizedVertexBBFChannel c.family (C (fun i => u (Fin.castAdd n i))) h.1.val h.2.val‖
  have hF : Summable F ∧ (∑' u, F u) ≤ (cΓ * s) ^ (q - d.1) * (∏ i, N i) * (c₁ / s) ^ d.1 :=
    item5_vacuumHistory_mass_le_of_shellControl S c.vacuum c.family h K root pivot A hA hAs hK hRoot
  let hn : q + q + n = q + q := (congrArg (q + q + ·) c.vacuum).trans (Nat.add_zero _)
  let E : (Fin (q + q) → JetLeg × Pt) ≃ (Fin (q + q + n) → JetLeg × Pt) :=
    Equiv.arrowCongr (finCongr hn.symm) (Equiv.refl _)
  have hz (z : Fin (q + q) → JetLeg × Pt) :
      jetKernelOneStepOccurrences z l x = E z :=
    Fin.append_right_nil z (fun i => (l i, x i)) c.vacuum
  have hcov (z : Fin (q + q) → JetLeg × Pt) : C (fun i => E z (Fin.castAdd n i)) = C z := by
    apply congrArg C
    funext i
    change z (Fin.cast hn (Fin.castAdd n i)) = z i
    exact congrArg z (Fin.ext rfl)
  have he (z : Fin (q + q) → JetLeg × Pt) : row z = ‖fac‖ * F (E z) := by
    have hreg : ∀ i, (lab z).2.2.2 i (Finset.mem_univ i) = .regular := fun _ => rfl
    have hlabel := B.vacuumLabel_zero_eq_regularHistory e d (lab z) hreg
    change (lab z).coefficient c.mask (B.paired 0).value _ l x =
      fac * (jetKernelOneStepInputProduct c.family K (jetKernelOneStepOccurrences z l x) *
        renormalizedVertexBBFChannel c.family (C z) h.1.val h.2.val) at hlabel
    change ‖(lab z).coefficient c.mask (B.paired 0).value _ l x‖ = _
    rw [hlabel, norm_mul, hz, ← hcov z]
  have hE : Summable (fun z => F (E z)) := E.summable_iff.mpr hF.1
  refine ⟨(hE.mul_left _).congr (fun z => (he z).symm), ?_⟩
  simp_rw [he]
  rw [tsum_mul_left, E.tsum_eq F]
  exact mul_le_mul_of_nonneg_left hF.2 (norm_nonneg _)

end TiltedIsing.Impl.RG.Packet3
