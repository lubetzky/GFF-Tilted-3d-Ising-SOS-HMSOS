-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellSourceImages
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellAbsoluteHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedTree
import Mathlib.Tactic

/-! # Signed selected histories on the common marked shell chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The anchor and period bijection preserves the full labelled
occurrence fibre. Moving an anchor translates all fields of that
child by the same period, with the relative positions unchanged. -/
@[expose] noncomputable def hmsosSampledShell_sourceImageOccurrencesEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) {r N : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (pins : Finset (Fin r)) (root : Fin r) (hroot : root ∈ pins)
    (pivot : (i : Fin r) → Fin (a.words i).length) (x : Fin N → Q[Γ])
    (b : Fin r → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((a.words i).get (pivot i))) :
    ({z : Fin N → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      ∀ i ∉ pins, z ((a.words i).get (pivot i)) = b i} ×
      {η : Fin r → Γ // η root = 0}) ≃
    ({z : Fin N → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} ×
      {δ : Fin r → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}) := by
  let p (i : Fin r) := (a.words i).get (pivot i)
  let e := hmsosSampledShell_sourceImageAnchorsEquiv Γ pins root hroot b (x ∘ p) hb
  let e₀ (z : {z : Fin N → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
        ∀ i ∉ pins, z (p i) = b i}) :
      {t : Fin r → ℤ × ℤ // (∀ i, (t i : Q[Γ]) = (x ∘ p) i) ∧
        ∀ i ∉ pins, t i = b i} :=
    ⟨z.val ∘ p, fun i => z.property.1 (p i), z.property.2⟩
  let e₁ (z : {z : Fin N → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}) :
      {t : Fin r → ℤ × ℤ // ∀ i, (t i : Q[Γ]) = (x ∘ p) i} :=
    ⟨z.val ∘ p, fun i => z.property (p i)⟩
  let F (z : {z : Fin N → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
        ∀ i ∉ pins, z (p i) = b i} × {η : Fin r → Γ // η root = 0}) :
      {z : Fin N → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} ×
      {δ : Fin r → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0} :=
    (⟨fun j => z.1.val j + (z.2.val (a.owner j)).val, fun j => by
      rw [QuotientAddGroup.mk_add, z.1.property.1 j,
        (QuotientAddGroup.eq_zero_iff _).mpr (z.2.val (a.owner j)).property, add_zero]⟩,
      (e (e₀ z.1, z.2)).2)
  have hp (i : Fin r) : a.owner (p i) = i := a.support i _ (List.get_mem _ _)
  let I (z : {z : Fin N → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j} ×
        {δ : Fin r → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}) :
      {t : Fin N → ℤ × ℤ // (∀ j, (t j : Q[Γ]) = x j) ∧
        ∀ i ∉ pins, t (p i) = b i} × {η : Fin r → Γ // η root = 0} :=
    let h := e.symm (e₁ z.1, z.2)
    (⟨fun j => z.1.val j - (h.2.val (a.owner j)).val,
      fun j => by
        rw [QuotientAddGroup.mk_sub, z.1.property j,
          (QuotientAddGroup.eq_zero_iff _).mpr (h.2.val (a.owner j)).property, sub_zero],
      fun i hi => by
        change z.1.val (p i) - (h.2.val (a.owner (p i))).val = b i
        rw [hp i]
        exact h.1.property.2 i hi⟩, h.2)
  refine ⟨F, I, ?_, ?_⟩
  · intro z
    have hF : (e₁ (F z).1, (F z).2) = e (e₀ z.1, z.2) := by
      refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
      change z.1.val (p i) + (z.2.val (a.owner (p i))).val =
        z.1.val (p i) + (z.2.val i).val
      rw [hp]
    have hI : e.symm (e₁ (F z).1, (F z).2) = (e₀ z.1, z.2) := by rw [hF, e.symm_apply_apply]
    apply Prod.ext
    · apply Subtype.ext
      funext j
      change z.1.val j + (z.2.val (a.owner j)).val -
        ((e.symm (e₁ (F z).1, (F z).2)).2.val (a.owner j)).val = z.1.val j
      rw [hI, add_sub_cancel_right]
    · change (e.symm (e₁ (F z).1, (F z).2)).2 = z.2
      rw [hI]
  · intro z
    have hI : (e₀ (I z).1, (I z).2) = e.symm (e₁ z.1, z.2) := by
      refine Prod.ext (Subtype.ext (funext fun i => ?_)) rfl
      let t := e.symm (e₁ z.1, z.2)
      change z.1.val (p i) - (t.2.val (a.owner (p i))).val =
        z.1.val (p i) - (t.2.val i).val
      rw [hp]
    refine Prod.ext (Subtype.ext (funext fun j => sub_add_cancel _ _)) ?_
    change (e (e₀ (I z).1, (I z).2)).2 = z.2
    rw [hI, e.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Expand a signed torus history on the same absolute lifted fields
as the planar history. The residual torus block stays on the quotient.
The only extra period indices are those of the nonroot marked
children, and their endpoint is evaluated at the inverse period
translate. A zero additional period uses the common planar positions
for every child (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_torusHistory_hasSum_on_commonLifts
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ])
    (b : Fin (r + 1) → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((a.words i).get (pivot i)))
    (U S : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hU : ∀ i y t, U i (fun j => y j + t) = U i y)
    (coeff : ℂ) (value : Fin (r + 1) → ℂ) :
    let W := {z : Fin (q + q + n) → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      ∀ i ∉ pins, z ((a.words i).get (pivot i)) = b i}
    let baseline (z : W) := coeff * ∏ i,
      (if i ∈ pins then S i else U i) (fun j => z.val ((a.words i).get j))
    Summable (fun z => ‖baseline z‖) →
    HasSum baseline (coeff * ∏ i, value i) →
    let s := infraredScale D.shell k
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
    let row (v : X × Y) := (coeff * ∏ i, if i ∈ pins then
        S i (fun j => v.1.val ((a.words i).get j) - (v.2.val i).val) else
        U i (fun j => v.1.val ((a.words i).get j))) *
      (contractionCovarianceProduct (C v.1.val) h.2.val * I J)
    Summable (fun v => ‖row v‖) ∧
      HasSum row ((coeff * ∏ i, value i) * (contractionCovarianceProduct J h.2.val * I J)) := by
  classical
  intro W baseline hbaseline hsum s G J I C X Y row
  let B := {η : Fin (r + 1) → Γ // η root = 0}
  let lift (z : W) (η : B) (j : Fin (q + q + n)) := z.val j + (η.val (a.owner j)).val
  let lines (z : W) (η : B) := contractionCovarianceProduct (C (lift z η)) h.2.val
  let L := contractionCovarianceProduct J h.2.val
  let M := ∏ i : Fin h.1.val.toList.length,
    let l := α (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))
    let v := α (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)))
    ∑' t, ‖G (l, t) (v, 0)‖
  have hM : 0 ≤ M := Finset.prod_nonneg fun _ _ => tsum_nonneg fun _ => norm_nonneg _
  have hline (z : W) : Summable (fun η => ‖lines z η‖) ∧
      HasSum (lines z) L ∧ (∑' η, ‖lines z η‖) ≤ M := by
    have hz := sourceRGShellBounds_selectedTree_hasSum Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg a h root (fun j => (α j, z.val j))
    simpa only [G, J, C, lines, lift, L, M, z.property.1, s, sub_zero,
      jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, sourceRGShellPairing,
      jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing] using hz
  let f (z : W) (η : B) := baseline z * (lines z η * I J)
  -- The fibre bound uses the positive line mass even when the signed line sum vanishes.
  have hfNorm (z : W) : Summable (fun η => ‖f z η‖) ∧
      (∑' η, ‖f z η‖) ≤ ‖baseline z‖ * (M * ‖I J‖) := by
    simp only [f, norm_mul]
    refine ⟨(((hline z).1.mul_right _).mul_left _), ?_⟩
    rw [tsum_mul_left, tsum_mul_right]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (hline z).2.2 (norm_nonneg _)) (norm_nonneg _)
  have hsums : Summable (fun v : W × B => ‖f v.1 v.2‖) := by
    apply (summable_prod_of_nonneg (fun v : W × B => norm_nonneg (f v.1 v.2))).mpr
    exact ⟨fun z => (hfNorm z).1, (hbaseline.mul_right _).of_nonneg_of_le
      (fun z => tsum_nonneg fun _ => norm_nonneg (f z _)) fun z => (hfNorm z).2⟩
  have hsumF : HasSum (fun v : W × B => f v.1 v.2)
      ((coeff * ∏ i, value i) * (L * I J)) := by
    have hprod := hsums.of_norm
    convert hprod.hasSum using 1
    rw [hprod.tsum_prod]
    have he (z : W) : (∑' η, f z η) = baseline z * (L * I J) :=
      ((((hline z).2.1).mul_right _).mul_left _).tsum_eq
    simp_rw [he, tsum_mul_right, hsum.tsum_eq]
  let e := hmsosSampledShell_sourceImageOccurrencesEquiv Γ a pins root hroot pivot x b hb
  have he (v : W × B) : row (e v) = f v.1 v.2 := by
    change (coeff * ∏ i, if i ∈ pins then
        S i (fun j => lift v.1 v.2 ((a.words i).get j) -
          ((if i ∈ pins then v.2.val i else 0 : Γ) : ℤ × ℤ)) else
        U i (fun j => lift v.1 v.2 ((a.words i).get j))) *
      (lines v.1 v.2 * I J) = f v.1 v.2
    dsimp only [f, baseline, lift]
    congr 2
    apply Finset.prod_congr rfl
    intro i _
    have hi (j : Fin (a.words i).length) : a.owner ((a.words i).get j) = i :=
      a.support i _ (List.get_mem _ _)
    simp_rw [hi]
    by_cases ht : i ∈ pins
    · simp only [ite_eq_left ht, add_sub_cancel_right]
    · simp only [ite_eq_right ht]
      exact hU i _ _
  refine ⟨e.summable_iff.mp (hsums.congr fun v => congrArg norm (he v).symm), ?_⟩
  exact e.hasSum_iff.mp (hsumF.congr_fun he)

end TiltedIsing.Impl.Transfer

end
