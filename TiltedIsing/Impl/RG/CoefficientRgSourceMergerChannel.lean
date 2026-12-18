-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerAllocationCoordinates
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetTransport
import Mathlib.Tactic

/-! # A selected BBF channel with fixed physical sources -/

public section

namespace TiltedIsing.Impl.RG

open scoped InnerProductSpace

/-- Pairing estimates used by a fixed-source channel. Gram row norms
and the two spatial line bounds are measured in the same jet units
as the child coefficients (the proof of Lemma 5.33 [`lem:source-shell-summability`]). -/
structure SourceMergerRowBounds {p : Fin 2 → ℝ × ℝ}
    (g : JetKernelOneStepPairingData p) (κ s Cint Cgram Cpoint : ℝ) where
  gramSpace : Type
  [normedGroup : NormedAddCommGroup gramSpace]
  [innerSpace : InnerProductSpace ℂ gramSpace]
  left : JetLeg × (ℤ × ℤ) → gramSpace
  right : JetLeg × (ℤ × ℤ) → gramSpace
  scale_pos : 0 < s
  kappa_nonneg : 0 ≤ κ
  int_pos : 0 < Cint
  gram_pos : 0 < Cgram
  gram : ∀ l m, g.value l m = ⟪left l, right m⟫_ℂ
  left_le : ∀ l, ‖left l‖ ≤ Real.sqrt (Cgram * s)
  right_le : ∀ m, ‖right m‖ ≤ Real.sqrt (Cgram * s)
  line : ∀ l m : JetLeg,
    let row (x : ℤ × ℤ) := ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x
    Summable row ∧ (∑' x, row x) ≤ Cint / s
  point : ∀ l m,
    ‖g.value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ Cpoint * s

/-- The unrescaled ordinary estimates imply the bounds needed for the
original all-marked channel, at a shell scale at most one. -/
noncomputable def SourceMergerRowBounds.ofPhysical
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : JetKernelTreeShellControl g κ s Cint Cgram) (hs₁ : s ≤ 1)
    (hpoint : ∀ l m, ‖g.value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤ Cpoint * s) :
    SourceMergerRowBounds g κ s Cint Cgram Cpoint := by
  let := G.normedGroup
  let := G.innerSpace
  refine ⟨G.gramSpace, G.left, G.right, G.scale_pos, G.kappa_nonneg,
    G.line_pos, G.gram_pos, G.gram, ?_, ?_, ?_, hpoint⟩
  · exact fun l => (G.left_bound l).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (pow_le_one₀ G.scale_pos.le hs₁))
  · exact fun m => (G.right_bound m).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
      (pow_le_one₀ G.scale_pos.le hs₁))
  · intro l m
    exact ⟨G.line_summable l m, (G.line_bound l m).trans (div_le_div_of_nonneg_right
      (mul_le_of_le_one_right G.line_pos.le (pow_le_one₀ G.scale_pos.le hs₁)) G.scale_pos.le)⟩

/-- Differentiated pointwise bounds give merger rows after each jet
scale power is moved from the pairing to its child coefficient. -/
noncomputable def SourceMergerRowBounds.ofRescaled
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : JetKernelTreeShellControl g κ s Cint Cgram)
    (hpoint : ∀ l m, ‖g.value l m‖ * jetKernelOneStepLineWeight κ s (l.2 - m.2) ≤
      Cpoint * s ^ (1 + (l.1.2.order + m.1.2.order))) :
    SourceMergerRowBounds (sourceRGRescaledPairing g s) κ s Cint Cgram Cpoint := by
  let := G.normedGroup
  let := G.innerSpace
  obtain ⟨hGram, hL, hR⟩ := jetKernelOneStep_concrete_gram s Cgram G.scale_pos g.value
    G.left G.right G.gram G.left_bound G.right_bound
  refine ⟨G.gramSpace, _, _, G.scale_pos, G.kappa_nonneg, G.line_pos, G.gram_pos, hGram,
    hL, hR, G.rescaledLine_summable, ?_⟩
  intro l m
  let d := l.1.2.order + m.1.2.order
  have hnorm : ‖(sourceRGRescaledPairing g s).value l m‖ =
      (s ^ d)⁻¹ * ‖g.value l m‖ := by
    simp only [sourceRGRescaledPairing, jetKernelOneStepJetPairing, norm_mul, norm_inv,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos, d, pow_add, mul_inv_rev]
    ring
  rw [hnorm, mul_assoc]
  calc
    _ ≤ (s ^ d)⁻¹ * (Cpoint * s ^ (1 + d)) :=
      mul_le_mul_of_nonneg_left (hpoint l m) (inv_nonneg.mpr (pow_nonneg G.scale_pos.le _))
    _ = Cpoint * s := by
      rw [show 1 + d = d + 1 by omega, pow_succ]
      calc
        _ = ((s ^ d)⁻¹ * s ^ d) * (Cpoint * s) := by ring
        _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ G.scale_pos.ne'), one_mul]

private theorem sourceMerger_bbfChannel_norm_le
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds g κ s Cint Cgram Cpoint)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) :
    let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))
    ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ ≤
      ‖contractionCovarianceProduct C h.2.val‖ * (Cgram * s) ^ (q - h.1.val.toList.length) := by
  intro C
  let := G.normedGroup
  let := G.innerSpace
  let b (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
  let w (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
  have hC : C = fun i j => ⟪(G.left ∘ b) i, (G.right ∘ w) j⟫_ℂ := by
    funext i j
    exact G.gram (b i) (w j)
  have hR : 0 ≤ Real.sqrt (Cgram * s) := Real.sqrt_nonneg _
  have hweight : firstTreeResidualGramWeight (G.left ∘ b) (G.right ∘ w) h.2.val ≤
      (Cgram * s) ^ (q - h.1.val.toList.length) := by
    unfold firstTreeResidualGramWeight
    calc
      _ ≤ (∏ _ : Fin (q - h.1.val.toList.length), Real.sqrt (Cgram * s)) *
          ∏ _ : Fin (q - h.1.val.toList.length), Real.sqrt (Cgram * s) :=
        mul_le_mul
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => G.left_le _))
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => G.right_le _))
          (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (Finset.prod_nonneg fun _ _ => hR)
      _ = _ := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← mul_pow, Real.mul_self_sqrt (mul_nonneg G.gram_pos.le G.scale_pos.le)]
  have hres := (firstTreeResidualIntegral_le h.1.val a.blackVertex a.whiteVertex
    (G.left ∘ b) (G.right ∘ w) h.2.val).trans hweight
  rw [← hC] at hres
  obtain ⟨ε, hε⟩ := a.wickSign_is_unit_sign
  simp only [renormalizedVertexBBFChannel, norm_mul, hε, firstTree_unitSign_norm, one_mul]
  have hc : ‖(Grassmann.monomialBasis n).coord (renormalizedExternalMonomial n)
      (ExteriorAlgebra.ιMulti ℂ n (renormalizedExternalVectors n))‖ = 1 :=
    renormalizedExternalExtractionCost_eq_one n
  rw [hc, mul_one]
  exact mul_le_mul_of_nonneg_left hres (norm_nonneg _)

/-- The fixed-source channel with a connecting weight on its outgoing
coordinates. The weight can also include the retained fermion word. -/
theorem jetKernelOneStep_fixedSourceChannel_sum_le_of_shellBounds_and_outputWeight
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds g κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge) (offset : Fin m → ℤ × ℤ)
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : ℤ × ℤ),
      ‖K i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ =
        ‖K i α x v‖)
    (ω : (Fin (q + q + n) → JetLeg × (ℤ × ℤ)) → ℝ)
    (hω₀ : ∀ z, 0 ≤ ω z)
    (hω : ∀ (z : Fin (q + q + n) → JetLeg × (ℤ × ℤ)) (X : Fin (r + 1) → Set (ℝ × ℝ)),
      (∀ i, (X i).Finite) →
      (∀ j, rgIntegerDisplacement (z j).2 ∈ X (a.owner j)) →
      (∀ j, rgIntegerDisplacement (selectedPatchFourierCoord (e j).1) ∈ ⋃ i, X i) →
      ω z ≤ (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (X i)))) *
        ∏ k : Fin h.1.val.toList.length,
          jetKernelOneStepLineWeight κ s
            ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
              (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2))
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot) :
    let Y (i : Fin (r + 1)) :=
      Set.range (fun j => rgIntegerDisplacement ((y i).val j).2) ∪
        Set.range (fun j : {j : Fin m // owner j = i} => rgIntegerDisplacement (offset j.val))
    let B := ∏ i, ‖K i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2)
      (fun j => (selectedPatchFourierCoord (offset j.val), (e j.val).2))‖ * Real.exp (κ * Real.sqrt (s * Metric.diam (Y i)))
    let f (x : {x : Fin (r + 1) → ℤ × ℤ // ∀ j, offset j + x (owner j) = selectedPatchFourierCoord (e j).1}) :=
      let z := (jetKernelOneStep_sourceAllocationEquiv a pivot owner (fun j => selectedPatchFourierCoord (e j).1)).symm
        (y, ⟨offset, x⟩)
      let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))
      (s ^ 2) ^ r * ω z *
        ‖jetKernelOneStepInputProduct a (fun i α u => K i α u (fun j => e j.val)) z *
          renormalizedVertexBBFChannel a C h.1.val h.2.val‖
    Summable f ∧ (∑' x, f x) ≤
      B * (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) := by
  classical
  intro Y B f
  let X := {x : Fin (r + 1) → ℤ × ℤ // ∀ j, offset j + x (owner j) = selectedPatchFourierCoord (e j).1}
  let z (x : X) := (jetKernelOneStep_sourceAllocationEquiv a pivot owner (fun j => selectedPatchFourierCoord (e j).1)).symm
    (y, ⟨offset, x⟩)
  let C (x : X) := jetKernelOneStepCovariance g.value (fun i => z x (Fin.castAdd n i))
  let D (x : X) := ‖contractionCovarianceProduct (C x) h.2.val‖ *
    jetKernelOneStepHistoryLineWeight a κ s h (z x)
  let A := (Cgram * s) ^ (q - h.1.val.toList.length)
  have hs := G.scale_pos
  have hz (x : X) (j : Fin (q + q + n)) :
      z x j = ((jetKernelOneStepRelativeOccurrence a pivot y j).1,
        (jetKernelOneStepRelativeOccurrence a pivot y j).2 + x.val (a.owner j)) := by
    have he := jetKernelOneStep_sourceAllocationEquiv_symm_word a pivot owner
      (fun j => selectedPatchFourierCoord (e j).1) y offset x (a.owner j) (a.wordSlot j)
    rw [a.get_wordSlot] at he
    exact he
  have hD := jetKernelOneStep_fixedSourceRows_sum_le_of_shellBounds
    g a κ s Cint Cpoint hs G.line G.point root pivot h y owner e offset rootMark hr pins mark hm
  simp_rw [← hz] at hD
  change Summable D ∧ (∑' x, D x) ≤ _ at hD
  have hB : 0 ≤ B := Finset.prod_nonneg fun i _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hA : 0 ≤ A := pow_nonneg (mul_nonneg G.gram_pos.le hs.le) _
  have hf (x : X) : f x ≤ (B * A) * D x := by
    let t (i : Fin (r + 1)) := rgIntegerDisplacement (x.val i)
    let Y' (i : Fin (r + 1)) := (fun v => v + t i) '' Y i
    have hY (i : Fin (r + 1)) : (Y' i).Finite :=
      ((Set.finite_range _).union (Set.finite_range _)).image _
    have hadd (u v : ℤ × ℤ) :
        rgIntegerDisplacement (u + v) = rgIntegerDisplacement u + rgIntegerDisplacement v := by
      ext <;> simp [rgIntegerDisplacement, Int.cast_add]
    have hfld (j : Fin (q + q + n)) : rgIntegerDisplacement (z x j).2 ∈ Y' (a.owner j) := by
      refine ⟨_, Or.inl ⟨a.wordSlot j, rfl⟩, ?_⟩
      rw [hz, hadd]
      rfl
    have he (j : Fin m) :
        rgIntegerDisplacement (selectedPatchFourierCoord (e j).1) ∈ ⋃ i, Y' i := by
      refine Set.mem_iUnion.mpr ⟨owner j, _, Or.inr ⟨⟨j, rfl⟩, rfl⟩, ?_⟩
      change rgIntegerDisplacement (offset j) + rgIntegerDisplacement (x.val (owner j)) =
        rgIntegerDisplacement (selectedPatchFourierCoord (e j).1)
      rw [← hadd, x.property]
    have hdiam (i : Fin (r + 1)) : Metric.diam (Y' i) = Metric.diam (Y i) :=
      (isometry_add_right (t i)).diam_image _
    have hw := hω (z x) Y' hY hfld he
    simp_rw [hdiam] at hw
    let M := ∏ i, ‖K i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2)
      (fun j => (selectedPatchFourierCoord (offset j.val), (e j.val).2))‖
    let W := ∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (Y i)))
    let E := ω (z x)
    let P := ‖contractionCovarianceProduct (C x) h.2.val‖
    let L := ∏ k : Fin h.1.val.toList.length, jetKernelOneStepLineWeight κ s
      ((z x (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
        (z x (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2)
    let d := (s ^ 2) ^ r
    have hprod :
        ‖jetKernelOneStepInputProduct a (fun i α u => K i α u (fun j => e j.val)) (z x)‖ = M :=
      jetKernelOneStep_sourceAllocation_inputProduct_norm a pivot owner e K hK y offset x
    have hg : ‖renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖ ≤ P * A :=
      sourceMerger_bbfChannel_norm_le G a h (z x)
    have hM : 0 ≤ M := Finset.prod_nonneg fun _ _ => norm_nonneg _
    have hE : 0 ≤ E := hω₀ _
    have hd : 0 ≤ d := pow_nonneg (sq_nonneg _) _
    have hP : 0 ≤ P := norm_nonneg _
    have hW : E ≤ W * L := hw
    calc
      f x = d * E * (M * ‖renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖) := by
        change d * E * ‖jetKernelOneStepInputProduct a
          (fun i α u => K i α u (fun j => e j.val)) (z x) *
            renormalizedVertexBBFChannel a (C x) h.1.val h.2.val‖ = _
        rw [norm_mul, hprod]
      _ ≤ d * E * (M * (P * A)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hg hM) (mul_nonneg hd hE)
      _ = E * (d * M * P * A) := by ring
      _ ≤ (W * L) * (d * M * P * A) := mul_le_mul_of_nonneg_right hW (by positivity)
      _ = (B * A) * D x := by
        have hb : B = M * W := Finset.prod_mul_distrib
        have hd' : D x = P * (d * L) := rfl
        rw [hb, hd']
        ring
  have hsD := hD.1.mul_left (B * A)
  have hsF := hsD.of_nonneg_of_le (fun x => by
    dsimp only [f]
    exact mul_nonneg (mul_nonneg (by positivity) (hω₀ _)) (norm_nonneg _)) hf
  refine ⟨hsF, (hsF.tsum_le_tsum hf hsD).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hD.2 (mul_nonneg hB hA)

/-- The selected signed shell channel at a fixed Taylor allocation has
a summable absolute pivot fibre. Its bound keeps the complete relative
child masses and the residual Gram cost, pays the physical tuple diameter
at the merger scale, and saves a factor `s ^ 2` for each extra fixed
child. The coefficients of all children are evaluated on the physical
tuple allocated to them (the proof of Lemma 5.33 [`lem:source-shell-summability`],
GMT20 (6.132)). -/
theorem jetKernelOneStep_fixedSourceChannel_sum_le_of_shellBounds
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s Cint Cgram Cpoint : ℝ}
    (G : SourceMergerRowBounds g κ s Cint Cgram Cpoint)
    {r q n m : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (owner : Fin m → Fin (r + 1)) (e : Fin m → CoefficientRgEdge) (offset : Fin m → ℤ × ℤ)
    (rootMark : Fin m) (hr : owner rootMark = root)
    (pins : Finset {v : Fin (r + 1) // v ≠ root})
    (mark : pins → Fin m) (hm : ∀ i, owner (mark i) = i.val.val)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : ℤ × ℤ),
      ‖K i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ =
        ‖K i α x v‖)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot) :
    let Y (i : Fin (r + 1)) :=
      Set.range (fun j => rgIntegerDisplacement ((y i).val j).2) ∪
        Set.range (fun j : {j : Fin m // owner j = i} => rgIntegerDisplacement (offset j.val))
    let B := ∏ i, ‖K i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2)
      (fun j => (selectedPatchFourierCoord (offset j.val), (e j.val).2))‖ * Real.exp (κ * Real.sqrt (s * Metric.diam (Y i)))
    let f (x : {x : Fin (r + 1) → ℤ × ℤ // ∀ j, offset j + x (owner j) = selectedPatchFourierCoord (e j).1}) :=
      let z := (jetKernelOneStep_sourceAllocationEquiv a pivot owner (fun j => selectedPatchFourierCoord (e j).1)).symm
        (y, ⟨offset, x⟩)
      let C := jetKernelOneStepCovariance g.value (fun i => z (Fin.castAdd n i))
      (s ^ 2) ^ r * Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)) *
        ‖jetKernelOneStepInputProduct a (fun i α u => K i α u (fun j => e j.val)) z *
          renormalizedVertexBBFChannel a C h.1.val h.2.val‖
    Summable f ∧ (∑' x, f x) ≤
      B * (Cgram * s) ^ (q - h.1.val.toList.length) *
        ((∏ _ ∈ pins, Cpoint * s ^ 3) *
          ∏ _ : {i : {v : Fin (r + 1) // v ≠ root} // i ∉ pins}, Cint * s) := by
  exact jetKernelOneStep_fixedSourceChannel_sum_le_of_shellBounds_and_outputWeight
    G a h root pivot owner e offset rootMark hr pins mark hm K hK
    (fun _ => Real.exp (κ / Real.sqrt 2 * Real.sqrt (s * coefficientRgEdgeTupleDiameter e)))
    (fun _ => Real.exp_nonneg _) (fun z X hX hf hm' =>
      jetKernelOneStep_sourceDiameterWeight_le_of_childMarks a h root
        (fun j => (z j).2) X hX hf e (Nat.ne_of_gt (Nat.zero_lt_of_lt rootMark.isLt))
        hm' κ s G.kappa_nonneg G.scale_pos.le) y

end TiltedIsing.Impl.RG
