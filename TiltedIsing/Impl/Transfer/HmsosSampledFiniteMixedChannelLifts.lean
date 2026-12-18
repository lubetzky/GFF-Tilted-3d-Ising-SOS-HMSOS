-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedUnitChannels
public import TiltedIsing.Impl.Transfer.HmsosSampledFiniteMixedLiftLineSummability
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOneShell
import Mathlib.Tactic

/-! # Signed comparison of one measured channel on common lifts -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann MeasureTheory
open scoped BigOperators InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem sampledMixed_hasSum_zeroImage
    {X Y : Type*} (zeroImage : Y) (f : X → ℂ) {v : ℂ}
    (hf : Summable fun x => ‖f x‖) (hv : HasSum f v) :
    let row (p : X × Y) := @ite ℂ (p.2 = zeroImage) (Classical.propDecidable _) (f p.1) 0
    Summable (fun p => ‖row p‖) ∧ HasSum row v := by
  classical
  intro row
  have hrow (x : X) : Summable (fun y => ‖row (x, y)‖) ∧
      (∑' y, ‖row (x, y)‖) = ‖f x‖ := by
    have he (y : Y) : ‖row (x, y)‖ = if y = zeroImage then ‖f x‖ else 0 := by
      by_cases hy : y = zeroImage <;> simp only [row, hy, ite_true, ite_false, norm_zero]
    simp_rw [he]
    have h := hasSum_ite_eq zeroImage ‖f x‖
    exact ⟨h.summable, h.tsum_eq⟩
  have hS : Summable (fun p => ‖row p‖) :=
    (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun x => (hrow x).1, hf.congr fun x => (hrow x).2.symm⟩
  refine ⟨hS, ?_⟩
  convert hS.of_norm.hasSum using 1
  rw [hS.of_norm.tsum_prod, ← hv.tsum_eq]
  apply tsum_congr
  intro x
  exact (hasSum_ite_eq zeroImage (f x)).tsum_eq.symm

set_option backward.isDefEq.respectTransparency false in
/-- The defect of one original measured BBF channel against the
corresponding fully lifted planar channel. The zero additional source
image gives the intact residual determinant difference. All other
source images retain the quotient determinant. The physical engineering
prefactor is common to both signed terms. The endpoint fibres may be
arbitrary marked absolute-position kernels. Their absolute convergence
and the Gram bound give normal convergence of both channel sums
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_gridChannel_defect_hasSum_on_commonLifts
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    (hcost : cΓ ≤ cGram) (hc : 0 < cGram)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ])
    (hblack : ∀ i : Fin q, (α (Fin.castAdd n (Fin.castAdd q i))).1.val % 2 = 0)
    (hwhite : ∀ i : Fin q, (α (Fin.castAdd n (Fin.natAdd q i))).1.val % 2 = 1)
    (b : Fin (r + 1) → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((a.words i).get (pivot i)))
    (U S : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hU : ∀ i y t, U i (fun j => y j + t) = U i y)
    (coeff : ℂ) (value : Fin (r + 1) → ℂ) :
    let W := {z : Fin (q + q + n) → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      ∀ i ∉ pins, z ((a.words i).get (pivot i)) = b i}
    let baseline (z : W) := ∏ i, (if i ∈ pins then S i else U i) (fun j => z.val ((a.words i).get j))
    Summable (fun z => ‖baseline z‖) →
    HasSum baseline (∏ i, value i) →
    let s := infraredScale D.shell k
    let L (i : Fin q) := (α (Fin.castAdd n (Fin.castAdd q i)), x (Fin.castAdd n (Fin.castAdd q i)))
    let R (j : Fin q) := (α (Fin.castAdd n (Fin.natAdd q j)), x (Fin.castAdd n (Fin.natAdd q j)))
    let Cgrid : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      finiteVolumeBBFGridPairing Γ τ g (finiteVolumeBBFSiteLeg Γ (L i)) (finiteVolumeBBFSiteLeg Γ (R j))
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    let J := jetKernelOneStepCovariance (finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s))
      (fun j => (α (Fin.castAdd n j), x (Fin.castAdd n j)))
    let I (M : Matrix (Fin q) (Fin q) ℂ) :=
      ∫ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
        (wickResidualMatrix h.1.val a.blackVertex a.whiteVertex M t h.2.val).det
    let C (z : Fin (q + q + n) → ℤ × ℤ) :=
      jetKernelOneStepCovariance G (fun j => (α (Fin.castAdd n j), z (Fin.castAdd n j)))
    let X := {z : Fin (q + q + n) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}
    let Y := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let zeroImage : Y := ⟨0, rfl, fun _ _ => rfl⟩
    let djet := (∑ i, (L i).1.2.order) + ∑ j, (R j).1.2.order
    let factor := coeff * ((cGram * s : ℝ) : ℂ) ^ q * (s : ℂ) ^ djet
    let ends (v : X × Y) := ∏ i, if i ∈ pins then
        S i (fun j => v.1.val ((a.words i).get j) - (v.2.val i).val)
      else U i (fun j => v.1.val ((a.words i).get j))
    let lines (z : X) := contractionCovarianceProduct (C z.val) h.2.val
    let planar (z : X) := (factor * sourceRGWickHistorySign a h * ends (z, zeroImage)) *
      (lines z * I (C z.val))
    let defect (v : X × Y) := (factor * sourceRGWickHistorySign a h * ends v) *
      (lines v.1 * (if v.2 = zeroImage then I J - I (C v.1.val) else I J))
    Summable (fun z => ‖planar z‖) ∧ Summable (fun v => ‖defect v‖) ∧
      HasSum defect ((coeff * ∏ i, value i) * renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val -
        ∑' z, planar z) := by
  classical
  intro W baseline hbaseline hsum s L R Cgrid G J I C X Y zeroImage djet factor ends lines
    planar defect
  have hline := hmsosSampledShell_sourceImageLineProduct_summable Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg a h pins root hroot pivot α x b hb U S hU hbaseline
  change Summable (fun v : X × Y => ‖ends v * lines v.1‖) at hline
  have hzero : Summable (fun z : X => ‖ends (z, zeroImage) * lines z‖) :=
    hline.comp_injective (fun _ _ he => congrArg Prod.fst he)
  obtain ⟨H, hNorm, hInner, A, B, hG, hA, hB⟩ :=
    sourceRGShellBounds_gaugedBulk_unit_gram D k κ c₁ cΓ cGram g hg hcost τ hτ
  let _ := hNorm
  let _ := hInner
  have hI (z : X) : ‖I (C z.val)‖ ≤ 1 := by
    let left (i : Fin q) := (α (Fin.castAdd n (Fin.castAdd q i)),
      z.val (Fin.castAdd n (Fin.castAdd q i)))
    let right (i : Fin q) := (α (Fin.castAdd n (Fin.natAdd q i)),
      z.val (Fin.castAdd n (Fin.natAdd q i)))
    have hC : C z.val = (fun i j => ⟪A (left i), B (right j)⟫_ℂ) :=
      Matrix.ext (fun _ _ => hG _ _)
    rw [hC]
    exact wickResidualIntegral_unit_le h.1.val a.blackVertex a.whiteVertex h.2.val
      (A ∘ left) (B ∘ right) (fun i => hA _) (fun i => hB _)
  have hplanar : Summable (fun z => ‖planar z‖) := by
    apply (hzero.mul_left ‖factor * sourceRGWickHistorySign a h‖).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    dsimp only [planar]
    rw [show (factor * sourceRGWickHistorySign a h * ends (z, zeroImage)) *
        (lines z * I (C z.val)) = (factor * sourceRGWickHistorySign a h) *
          ((ends (z, zeroImage) * lines z) * I (C z.val)) by ring, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (by rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hI z)) (norm_nonneg _)
  refine ⟨hplanar, ?_⟩
  let signedFactor := factor * sourceRGWickHistorySign a h
  let torus (v : X × Y) := (signedFactor * ends v) * (lines v.1 * I J)
  have hb' : Summable (fun z : W => ‖signedFactor * baseline z‖) := by
    simpa only [norm_mul] using hbaseline.mul_left ‖signedFactor‖
  have hh := hmsosSampledShell_torusHistory_hasSum_on_commonLifts Γ τ hτ D k κ c₁ cΓ cGram
    g hm hg a h pins root hroot pivot α x b hb U S hU signedFactor value hb' (hsum.mul_left _)
  have htorus : Summable (fun v => ‖torus v‖) ∧
      HasSum torus ((coeff * ∏ i, value i) * renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val) := by
    refine ⟨hh.1, ?_⟩
    obtain ⟨shell⟩ := hg.1.2
    have hs : 0 < s := shell.scale_pos
    have hscale := hmsosSampledShell_gridChannel_eq_scaledUnit Γ τ g hs (mul_pos hc hs)
      a h L R hblack hwhite
    change renormalizedVertexBBFChannel a Cgrid h.1.val h.2.val =
      ((cGram * s : ℝ) : ℂ) ^ q * (s : ℂ) ^ djet *
        renormalizedVertexBBFChannel a J h.1.val h.2.val at hscale
    rw [hscale]
    convert hh.2 using 1
    change _ = (signedFactor * ∏ i, value i) * (contractionCovarianceProduct J h.2.val * I J)
    dsimp only [signedFactor, factor, I, sourceRGWickHistorySign, renormalizedVertexBBFChannel]
    ring
  let onZero (v : X × Y) :=
    @ite ℂ (v.2 = zeroImage) (Classical.propDecidable _) (planar v.1) 0
  have hz : Summable (fun v => ‖onZero v‖) ∧ HasSum onZero (∑' z, planar z) :=
    sampledMixed_hasSum_zeroImage zeroImage planar hplanar hplanar.of_norm.hasSum
  have hdef (v : X × Y) : defect v = torus v - onZero v := by
    rcases v with ⟨z, y⟩
    by_cases hy : y = zeroImage
    · subst y
      dsimp only [defect, torus, onZero, planar, signedFactor]
      rw [ite_eq_left rfl, ite_eq_left rfl]
      ring
    · dsimp only [defect, torus, onZero, signedFactor]
      rw [ite_eq_right hy, ite_eq_right hy, sub_zero]
  refine ⟨(htorus.1.add hz.1).of_nonneg_of_le (fun _ => norm_nonneg _) (fun v => ?_), ?_⟩
  · rw [hdef]
    exact norm_sub_le (torus v) (onZero v)
  · exact (htorus.2.sub hz.2).congr_fun hdef

end TiltedIsing.Impl.Transfer

end
