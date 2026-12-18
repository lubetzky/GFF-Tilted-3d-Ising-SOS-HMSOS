-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSinePreparedSum
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSinePrefixReserve

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineAbsoluteRow
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksPlainChildMass
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing

/-! # Absolute convergence of the raw production row at a retained field -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Packet3

/-- A summable coefficient on the absolute tuples gives a summable
field-relative majorant by summing its possible pivots. This is a
qualitative convergence argument for a fixed ordered source word. -/
theorem item5_fieldRelativeMajorant_of_summable {n : ℕ} (k : Fin n)
    (f : (Fin n → JetLeg × Pt) → ℝ) (hf : Summable f) (h₀ : ∀ z, 0 ≤ f z) :
    ∃ A : {z : Fin n → JetLeg × Pt // (z k).2 = 0} → ℝ,
      Summable A ∧ (∀ z, 0 ≤ A z) ∧
        ∀ t z, f (fun i => ((z.val i).1, (z.val i).2 + t)) ≤ A z := by
  let Y := {z : Fin n → JetLeg × Pt // (z k).2 = 0}
  let E : Y × Pt ≃ (Fin n → JetLeg × Pt) :=
    (Equiv.prodComm Y Pt).trans (absolutePlacementEquiv k)
  have hE : Summable (fun p : Y × Pt => f (E p)) := E.summable_iff.mpr hf
  refine ⟨fun z => ∑' t, f (E (z, t)), hE.prod, fun _ => tsum_nonneg (fun _ => h₀ _), ?_⟩
  intro t z
  exact (hE.prod_factor z).le_tsum t (fun _ _ => h₀ _)

private theorem item5_rootedRawWickMass_summable
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ R) (hκ : 0 ≤ κ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a) (α : Fin (q + q + n) → JetLeg)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (A : (i : Fin (r + 1)) →
      {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} → ℝ)
    (hA : ∀ i z, 0 ≤ A i z) (hAs : ∀ i, Summable (A i)) :
    let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let Q := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
    let T := {x : Fin (r + 1) → Pt // x root = 0}
    let E := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot
    let b (i : Fin q) := α (B i)
    let w (i : Fin q) := α (W i)
    let C (z : Fin (q + q + n) → JetLeg × Pt) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      g.value (b i, (z (B i)).2) (w j, (z (W j)).2)
    let M (v : Q × T) :=
      (∏ i, A i (v.1 i)) * ‖renormalizedVertexBBFChannel a (C (E.symm v).val) h.1.val h.2.val‖
    Summable M := by
  intro B W Q T E b w C M
  let L (i j : Fin q) := (c₁ / s) * s ^ (b i).2.order * s ^ (w j).2.order
  have hline (i j : Fin q) :
      let f (z : Pt) := ‖sineWickCovariance g.value none none (b i, z) (w j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s z
      Summable f ∧ (∑' z, f z) ≤ L i j := by
    simpa only [Option.elim_none, one_mul] using S.lines (b i) (w j) none none
  have hmass := (wickHistory_sineSpatialMass_le_of_rows S.shell S.displacement hκ S.radius_nonneg
    a h root pivot (fun _ => none) (fun _ => none) b w L
    (fun i j => mul_nonneg (mul_nonneg (div_nonneg S.shell.line_pos.le S.shell.scale_pos.le)
      (pow_nonneg S.shell.scale_pos.le _)) (pow_nonneg S.shell.scale_pos.le _))
    hline A (fun i => ∑' y, A i y) hA hAs (fun _ => le_rfl)).1
  refine hmass.of_nonneg_of_le (fun v => mul_nonneg
    (Finset.prod_nonneg fun i _ => hA i (v.1 i)) (norm_nonneg _)) ?_
  intro v
  simp only [sineWickCovariance_none]
  refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg _) ?_) ?_
  · exact Finset.one_le_prod₀ fun _ _ =>
      Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  · exact Finset.prod_nonneg fun i _ => hA i (v.1 i)

private theorem item5_rawWickLabel_norm_le_rooted
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw) (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt)
    (pin : Fin n) (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (A : (i : Fin (r + 1)) →
      {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} → ℝ)
    (hA : ∀ i z, 0 ≤ A i z)
    (hK : ∀ (i : Fin (r + 1)) (t : Pt)
        (z : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}),
      ‖K i (a.words i).length (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖ ≤ A i z) :
    let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
    let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
    let Q := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
    let T := {x : Fin (r + 1) → Pt // x root = 0}
    let E := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot
    let b (i : Fin q) := α (B i)
    let w (i : Fin q) := α (W i)
    let C (z : Fin (q + q + n) → JetLeg × Pt) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      g.value (b i, (z (B i)).2) (w j, (z (W j)).2)
    let M (v : Q × T) :=
      (∏ i, A i (v.1 i)) * ‖renormalizedVertexBBFChannel a (C (E.symm v).val) h.1.val h.2.val‖
    let P : Set (Fin (q + q + n) → JetLeg × Pt) :=
      {z | (z (Fin.natAdd (q + q) pin)).2 = u pin}
    let e : P → Q × T := fun z => E ⟨fun k => ((z.val k).1, (z.val k).2 - u pin), by
      rw [hpin]
      exact sub_eq_zero.mpr z.property⟩
    let f := item5RawWickLabelRow h mask K g.value α u
    ∀ z : P, ‖f z.val‖ ≤ M (e z) := by
  intro B W Q T E b w C M P e f z
  by_cases htest : (fun i => (z.val i).1) = α ∧
      ∀ j : Fin n, (z.val (Fin.natAdd (q + q) j)).2 = u j
  · let v := e z
    let y := (E.symm v).val
    have hy : ∀ i, y i = ((z.val i).1, (z.val i).2 - u pin) :=
      congrFun (congrArg Subtype.val (E.symm_apply_apply _))
    have hz (i : Fin (r + 1)) (k : Fin (a.words i).length) :
        z.val ((a.words i).get k) =
          (((v.1 i).val k).1, ((v.1 i).val k).2 + (v.2.val i + u pin)) := by
      have hh := (jetKernelOneStepSpatialEquiv_symm_word a root pivot v.1 v.2 i k).symm.trans
        (hy ((a.words i).get k))
      have hl := congrArg (fun p : JetLeg × Pt => p.1) hh
      have hp := congrArg (fun p : JetLeg × Pt => p.2) hh
      change ((v.1 i).val k).1 = (z.val ((a.words i).get k)).1 at hl
      change ((v.1 i).val k).2 + v.2.val i = (z.val ((a.words i).get k)).2 - u pin at hp
      refine Prod.ext hl.symm ?_
      change (z.val ((a.words i).get k)).2 = ((v.1 i).val k).2 + (v.2.val i + u pin)
      rw [← add_assoc, hp, sub_add_cancel]
    have hC :
        (fun i j => g.value (z.val (B i)) (z.val (W j))) = C y := by
      funext i j
      have hl := congrFun htest.1 (B i)
      have hm := congrFun htest.1 (W j)
      dsimp only [C, b, w]
      simp only [hy, ← hl, ← hm]
      have ht := g.translate (-(u pin)) (z.val (B i)) (z.val (W j))
      simpa only [sub_eq_add_neg, Prod.mk.eta] using ht.symm
    have hchild (i : Fin (r + 1)) :
        ‖sourceRGRawMaskedInput a mask K i
          (fun k => (z.val ((a.words i).get k)).1)
          (fun k => (z.val ((a.words i).get k)).2)‖ ≤ A i (v.1 i) := by
      simp only [hz, sourceRGRawMaskedInput]
      split
      · exact hK i _ (v.1 i)
      · simpa only [norm_zero] using hA i (v.1 i)
    dsimp only [f, item5RawWickLabelRow]
    rw [ite_eq_left htest, norm_mul, hC, jetKernelOneStepInputProduct, norm_prod]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hchild i)) (norm_nonneg _)
  · simp only [f, item5RawWickLabelRow, ite_eq_right htest, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun i _ => hA i _) (norm_nonneg _)

private theorem summable_of_pinned_norm_le {I J : Type} (f : I → ℂ) (P : Set I)
    (M : J → ℝ) (e : P → J) (he : Function.Injective e) (hM : Summable M)
    (hpoint : ∀ z : P, ‖f z.val‖ ≤ M (e z))
    (hzero : ∀ z ∉ P, f z = 0) : Summable f := by
  let F (z : I) : ℝ := ‖f z‖
  have hs : Summable (fun z : P => F z.val) :=
    (hM.comp_injective he).of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
  have hi : Summable (P.indicator F) := (summable_subtype_iff_indicator (s := P) (f := F)).mp hs
  have heq (z : I) : P.indicator F z = F z := by
    by_cases hz : z ∈ P
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      change 0 = ‖f z‖
      rw [hzero z hz, norm_zero]
  exact (hi.congr heq).of_norm

/-- The literal raw production row at a fixed complete leg label is
summable from field-relative majorants for its allocated coefficients.
The estimate uses ordinary covariance entries. It serves to justify
signed regrouping into complete sine fibres. -/
theorem item5_rawWickLabel_summable_of_uniformChildren
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : SineBranchShellControl g κ s c₁ cΓ R) (hκ : 0 ≤ κ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → Raw) (α : Fin (q + q + n) → JetLeg) (u : Fin n → Pt)
    (pin : Fin n) (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (A : (i : Fin (r + 1)) →
      {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} → ℝ)
    (hA : ∀ i z, 0 ≤ A i z) (hAs : ∀ i, Summable (A i))
    (hK : ∀ (i : Fin (r + 1)) (t : Pt)
        (z : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}),
      ‖K i (a.words i).length (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖ ≤ A i z) :
    Summable (item5RawWickLabelRow h mask K g.value α u) := by
  let B (i : Fin q) := Fin.castAdd n (Fin.castAdd q i)
  let W (i : Fin q) := Fin.castAdd n (Fin.natAdd q i)
  let Q := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
  let T := {x : Fin (r + 1) → Pt // x root = 0}
  let E := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot
  let b (i : Fin q) := α (B i)
  let w (i : Fin q) := α (W i)
  let C (z : Fin (q + q + n) → JetLeg × Pt) : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    g.value (b i, (z (B i)).2) (w j, (z (W j)).2)
  let M (v : Q × T) :=
    (∏ i, A i (v.1 i)) * ‖renormalizedVertexBBFChannel a (C (E.symm v).val) h.1.val h.2.val‖
  have hM : Summable M := item5_rootedRawWickMass_summable S hκ a h α root pivot A hA hAs
  let P : Set (Fin (q + q + n) → JetLeg × Pt) :=
    {z | (z (Fin.natAdd (q + q) pin)).2 = u pin}
  let e : P → Q × T := fun z => E ⟨fun k => ((z.val k).1, (z.val k).2 - u pin), by
    rw [hpin]
    exact sub_eq_zero.mpr z.property⟩
  have he : Function.Injective e := by
    intro z z' hz
    have hp := congrArg Subtype.val (E.injective hz)
    apply Subtype.ext
    funext i
    have hi : ((z.val i).1, (z.val i).2 - u pin) = ((z'.val i).1, (z'.val i).2 - u pin) :=
      congrFun hp i
    have hl := congrArg (fun p : JetLeg × Pt => p.1) hi
    change (z.val i).1 = (z'.val i).1 at hl
    refine Prod.ext hl ?_
    simpa only [sub_add_cancel] using congrArg (fun p : JetLeg × Pt => p.2 + u pin) hi
  let f := item5RawWickLabelRow h mask K g.value α u
  refine summable_of_pinned_norm_le f P M e he hM ?_ ?_
  · exact item5_rawWickLabel_norm_le_rooted (g := g) a h mask K α u pin root pivot hpin A hA hK
  · intro z hz
    have htest : ¬ ((fun i => (z i).1) = α ∧
        ∀ j : Fin n, (z (Fin.natAdd (q + q) j)).2 = u j) := fun h => hz (h.2 pin)
    exact ite_eq_right htest

end TiltedIsing.Impl.RG.Packet3
