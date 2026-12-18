-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusResidualColumns
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFWeights
import Mathlib.Tactic

/-! # Spatial reserve of the grouped marked residual on compatible lifts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory
open scoped BigOperators InnerProductSpace

/-- On a short lifted displacement the normalized quotient line differs
from its chosen bulk image by an exponentially small tail. The bound
uses the weighted lattice row directly and therefore sums the image
tail with no lattice multiplicity or torus volume factor. -/
theorem sourceRGShellBounds_unitPairing_short_sub_le
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hc : 0 < cGram) (R : ℝ) (hperiod : ∀ γ : Γ, γ ≠ 0 →
      2 * R ≤ ‖rgIntegerDisplacement γ.val‖)
    (l m : JetLeg × Pt) (hshort : ‖rgIntegerDisplacement (l.2 - m.2)‖ ≤ R) :
    let s := infraredScale D.shell k
    ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram*s) (l.1,(l.2 : Pt ⧸ Γ)) (m.1,(m.2 : Pt ⧸ Γ)) -
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram l m‖ ≤
      (c₁ / (cGram * s^2)) * Real.exp (-κ * Real.sqrt (s * R)) := by
  intro s
  obtain ⟨P⟩ := hg.1.2
  have hs : 0 < s := P.scale_pos
  let x := l.2 - m.2
  let f (z : Pt) := τ (infraredLabelFlavor l.1.1) z *
    jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value (l.1,z) (m.1,0)
  let w := jetKernelOneStepLineWeight κ s
  let A := (cGram * s)⁻¹ * (s ^ l.1.2.order)⁻¹ * (s ^ m.1.2.order)⁻¹
  have hf (z : Pt) : ‖f z‖ * w z = A *
      (‖(sourceRGShellPairing D g).value (l.1,z) (m.1,0)‖ * w z) := by
    simp only [f, jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, norm_mul,
      hτ, one_mul, norm_inv, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hc.le hs.le), Real.norm_of_nonneg hs.le, A]
    ring
  have hsum : Summable (fun z => ‖f z‖ * w z) := by
    simp_rw [hf]
    exact (P.line_summable l.1 m.1).mul_left A
  have hbound : (∑' z, ‖f z‖ * w z) ≤ c₁ / (cGram * s^2) := by
    simp_rw [hf]
    rw [tsum_mul_left]
    have hline : (∑' z, ‖(sourceRGShellPairing D g).value (l.1,z) (m.1,0)‖ * w z) ≤
        c₁ * s ^ (l.1.2.order + m.1.2.order) / s := P.line_bound l.1 m.1
    have hA : 0 ≤ A := by dsimp only [A]; positivity
    refine (mul_le_mul_of_nonneg_left hline hA).trans_eq ?_
    dsimp only [A]
    rw [pow_add]
    have hs₀ := hs.ne'
    field_simp
  let J := {γ : Γ // γ ≠ 0}
  let e (γ : J) := x + γ.val.val
  have he : Function.Injective e := by
    intro u v huv
    exact Subtype.ext (Subtype.ext (add_left_cancel huv))
  have hfar (γ : J) : R ≤ ‖rgIntegerDisplacement (e γ)‖ := by
    have hg' : rgIntegerDisplacement γ.val.val =
        rgIntegerDisplacement (e γ) - rgIntegerDisplacement x := by
      ext <;> simp [e, rgIntegerDisplacement]
    have h := hperiod γ.val γ.property
    rw [hg'] at h
    linarith [norm_sub_le (rgIntegerDisplacement (e γ)) (rgIntegerDisplacement x)]
  obtain ⟨hfimg,hgrid,_⟩ :=
    sourceRGShellBounds_unitPairing_hasSum_at_lift Γ τ hτ D k κ c₁ cΓ cGram g hm hg l.1 m.1 x
  change Summable (fun γ : Γ => ‖f (x + γ.val)‖) at hfimg
  let G := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram*s)
  have hG : G (l.1,(l.2 : Pt ⧸ Γ)) (m.1,(m.2 : Pt ⧸ Γ)) = ∑' γ : Γ, f (x + γ.val) := by
    change HasSum (fun γ : Γ => f (x + γ.val)) (G (l.1,(x : Pt ⧸ Γ)) (m.1,0)) at hgrid
    rw [hgrid.tsum_eq]
    simp only [G, finiteVolumeJetBBFUnitPairing, x, QuotientAddGroup.mk_sub, sub_zero]
  rw [show finiteVolumeBBFLiftedUnitPairing D τ g s cGram l m = f x from rfl]
  change ‖G _ _ - f x‖ ≤ _
  rw [hG, ← hfimg.of_norm.tsum_subtype_add_tsum_subtype_compl ({0} : Set Γ)]
  have hzero : (∑' γ : ({0} : Set Γ), f (x + γ.val.val)) = f x := by simp
  rw [hzero, add_sub_cancel_left]
  have hsJ : Summable (fun γ : J => ‖f (e γ)‖) := hfimg.subtype _
  let decay := Real.exp (-κ * Real.sqrt (s * R))
  have hpoint (γ : J) : ‖f (e γ)‖ ≤ decay * (‖f (e γ)‖ * w (e γ)) := by
    change ‖f (e γ)‖ ≤ (Real.exp (-κ * √(s * R))) *
      (‖f (e γ)‖ * Real.exp (κ * √(s * ‖rgIntegerDisplacement (e γ)‖)))
    rw [mul_left_comm]
    rw [← Real.exp_add]
    apply le_mul_of_one_le_right (norm_nonneg _)
    apply Real.one_le_exp
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (hfar γ) hs.le)) P.kappa_nonneg]
  have hsumJ : Summable (fun γ : J => ‖f (e γ)‖ * w (e γ)) := hsum.comp_injective he
  have hnn (z : Pt) : 0 ≤ ‖f z‖ * w z := mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hsub : (∑' γ : J, ‖f (e γ)‖ * w (e γ)) ≤ ∑' z : Pt, ‖f z‖ * w z :=
    hsumJ.tsum_le_tsum_of_inj e he (fun z _ => hnn z) (fun _ => le_rfl) hsum
  calc
    _ ≤ ∑' γ : J, ‖f (e γ)‖ := norm_tsum_le_tsum_norm hsJ
    _ ≤ ∑' γ : J, decay * (‖f (e γ)‖ * w (e γ)) :=
      hsJ.tsum_le_tsum hpoint (hsumJ.mul_left decay)
    _ ≤ _ := by
      rw [tsum_mul_left, mul_comm (c₁ / _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      exact hsub.trans hbound

/-- On the actual residual history the degree reserve pays for the
choice of changed Gram entry. The resulting scalar charge is paid
either by a short nonprincipal image or by the joint length of the
lifted endpoints and selected lines. This estimate includes the
unary history and the vacuum history. See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. -/
theorem shellResidualWindingIntegral_le_of_periodReserve
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hc : 0 < cGram)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A B : JetLeg × (Pt ⧸ Γ) → E)
    (hAB : ∀ l m, finiteVolumeJetBBFUnitPairing Γ τ g (infraredScale D.shell k)
      (cGram * infraredScale D.shell k) l m = ⟪A l,B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (R : ℝ) (hperiod : ∀ γ : Γ, γ ≠ 0 → 2 * R ≤ ‖rgIntegerDisplacement γ.val‖)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r+1)) (u : Fin (q + q + n) → JetLeg × Pt)
    (c : ℝ) (hc₀ : 0 ≤ c) (hcκ : c ≤ κ) :
    let s := infraredScale D.shell k
    let l (i : Fin q) := u (Fin.castAdd n (Fin.castAdd q i))
    let m (i : Fin q) := u (Fin.castAdd n (Fin.natAdd q i))
    let z := rgIntegerDisplacement ∘ Prod.snd ∘ u
    let len :=
      (∑ v, √(s * Metric.diam (Set.range (fun j => z ((a.words v).get j))))) +
        ∑ j : Fin h.1.val.toList.length, √(s * dist
          (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))))
          (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j)))))
    (4/5 : ℝ)^(q+q+n) *
      ‖shellResidualWindingIntegral Γ τ D g s cGram h.1.val a.blackVertex a.whiteVertex
        h.2.val l m‖ ≤
      (max (250 * (c₁ / (cGram*s^2))) 2 * Real.exp (-c * √(s*R))) * Real.exp (c*len) := by
  intro s l m z len
  obtain ⟨P⟩ := hg.1.2
  have hs : 0 < s := P.scale_pos
  obtain ⟨H,hN,hI,U,V,hUV,hU,hV⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  let localNormedGroup := hN
  let localInnerSpace := hI
  let Q (i : JetLeg × Pt) : JetLeg × (Pt ⧸ Γ) := (i.1,(i.2 : Pt ⧸ Γ))
  let J (C : Matrix (Fin q) (Fin q) ℂ) :=
    ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
      (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex C t h.2.val).det
  have hplane (L M : JetLeg × Pt) :
      finiteVolumeBBFLiftedUnitPairing D τ g s cGram L M = ⟪U L, V M⟫_ℂ := by
    rw [← hUV]
    unfold finiteVolumeBBFLiftedUnitPairing jetKernelOneStepUnitPairing jetKernelOneStepJetPairing
    have ht := (sourceRGShellPairing D g).translate M.2 (L.1,L.2-M.2) (M.1,0)
    simp only [sub_add_cancel, zero_add] at ht
    rw [ht]
  let T : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    finiteVolumeJetBBFUnitPairing Γ τ g s (cGram*s) (Q (l i)) (Q (m j))
  let C : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    finiteVolumeBBFLiftedUnitPairing D τ g s cGram (l i) (m j)
  have ht : T = (fun i j => ⟪A (Q (l i)), B (Q (m j))⟫_ℂ) :=
    Matrix.ext (fun _ _ => hAB _ _)
  have hp : C = (fun i j => ⟪U (l i), V (m j)⟫_ℂ) :=
    Matrix.ext (fun _ _ => hplane _ _)
  have he : shellResidualWindingIntegral Γ τ D g s cGram h.1.val a.blackVertex a.whiteVertex
      h.2.val l m = J (fun i j => ⟪A (Q (l i)), B (Q (m j))⟫_ℂ) -
        J (fun i j => ⟪U (l i), V (m j)⟫_ℂ) := by
    rw [← ht, ← hp]
    exact (sourceRGShellBounds_residualIntegral_sub_eq_firstWinding Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg h.1.val h.1.property a.blackVertex a.whiteVertex h.2.val l m).symm
  rw [he]
  apply wickResidualIntegral_lift_defect_le h.1.val a.blackVertex a.whiteVertex h.1.property
    h.2.val (by omega) (U ∘ l) (V ∘ m) (A ∘ Q ∘ l) (B ∘ Q ∘ m)
    (fun i => hU _) (fun i => hV _) (fun i => hA _) (fun i => hB _)
    _ _ _ _ (div_nonneg P.line_pos.le (by positivity)) hc₀ (by dsimp [len]; positivity)
  intro hshort i j
  let bi := Fin.castAdd n (Fin.castAdd q (contractionResidualBlack h.2.val i))
  let wj := Fin.castAdd n (Fin.natAdd q (contractionResidualWhite h.2.val j))
  have hdist : ‖rgIntegerDisplacement ((u bi).2 - (u wj).2)‖ ≤ R := by
    by_contra! hfar
    have hnorm : dist (z bi) (z wj) = ‖rgIntegerDisplacement ((u bi).2 - (u wj).2)‖ := by
      rw [dist_eq_norm]
      congr 1
      ext <;> simp [z, rgIntegerDisplacement, Int.cast_sub]
    have H := jetBBF_metric_winding_charge a h root z s R hs.le bi wj (hnorm ▸ hfar.le)
    exact (not_le_of_gt hshort) H
  have hrow := sourceRGShellBounds_unitPairing_short_sub_le Γ τ hτ D k κ c₁ cΓ cGram g hm hg hc
    R hperiod (u bi) (u wj) hdist
  change ‖finiteVolumeJetBBFUnitPairing Γ τ g s (cGram*s) (Q (u bi)) (Q (u wj)) -
    finiteVolumeBBFLiftedUnitPairing D τ g s cGram (u bi) (u wj)‖ ≤ _ at hrow
  rw [hAB, hplane] at hrow
  exact hrow.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hcκ) (Real.sqrt_nonneg _)))
    (div_nonneg P.line_pos.le (by positivity)))

end TiltedIsing.Impl.RG.Packet3

