-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledShellCommonHistory
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceWickSign
import Mathlib.Tactic

/-! # Absolute summability on the common marked lift before the residual block -/

public section

namespace TiltedIsing.Impl.Transfer

open RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- A normally convergent product of physical child fibres gives a
normally convergent product with the signed lifted tree on the common
source-image chart. The residual determinant can be zero. Its value
is unnecessary for summability of the product (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledShell_sourceImageLineProduct_summable
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (D : AdaptedInfraredCutoffData) (k : ℕ) (κ c₁ cΓ cGram : ℝ)
    (g : Fin 2 → (ℝ × ℝ) → ℂ)
    (hm : jetWickAdaptedRadius D k < Real.pi) (hg : SourceRGShellBounds D k κ c₁ cΓ g)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (pins : Finset (Fin (r + 1))) (root : Fin (r + 1)) (hroot : root ∈ pins)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (α : Fin (q + q + n) → JetLeg) (x : Fin (q + q + n) → Q[Γ])
    (b : Fin (r + 1) → ℤ × ℤ) (hb : ∀ i, (b i : Q[Γ]) = x ((a.words i).get (pivot i)))
    (U S : (i : Fin (r + 1)) → (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (hU : ∀ i y t, U i (fun j => y j + t) = U i y) :
    let W := {z : Fin (q + q + n) → ℤ × ℤ // (∀ j, (z j : Q[Γ]) = x j) ∧
      ∀ i ∉ pins, z ((a.words i).get (pivot i)) = b i}
    let baseline (z : W) := ∏ i,
      (if i ∈ pins then S i else U i) (fun j => z.val ((a.words i).get j))
    Summable (fun z => ‖baseline z‖) →
    let s := infraredScale D.shell k
    let G := fun l v : JetLeg × (ℤ × ℤ) =>
      τ (infraredLabelFlavor l.1.1) (l.2 - v.2) *
        jetKernelOneStepUnitPairing s cGram (sourceRGShellPairing D g).value l v
    let C (z : Fin (q + q + n) → ℤ × ℤ) :=
      jetKernelOneStepCovariance G (fun j => (α (Fin.castAdd n j), z (Fin.castAdd n j)))
    let X := {z : Fin (q + q + n) → ℤ × ℤ // ∀ j, (z j : Q[Γ]) = x j}
    let Y := {δ : Fin (r + 1) → Γ // δ root = 0 ∧ ∀ i ∉ pins, δ i = 0}
    let row (v : X × Y) := (∏ i, if i ∈ pins then
        S i (fun j => v.1.val ((a.words i).get j) - (v.2.val i).val) else
        U i (fun j => v.1.val ((a.words i).get j))) *
      contractionCovarianceProduct (C v.1.val) h.2.val
    Summable (fun v => ‖row v‖) := by
  classical
  intro W baseline hbaseline s G C X Y row
  let B := {η : Fin (r + 1) → Γ // η root = 0}
  let lift (z : W) (η : B) (j : Fin (q + q + n)) := z.val j + (η.val (a.owner j)).val
  let lines (z : W) (η : B) := contractionCovarianceProduct (C (lift z η)) h.2.val
  let M := ∏ i : Fin h.1.val.toList.length,
    let l := α (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val i)))
    let v := α (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)))
    ∑' t, ‖G (l, t) (v, 0)‖
  have hline (z : W) : Summable (fun η => ‖lines z η‖) ∧ (∑' η, ‖lines z η‖) ≤ M := by
    have hz := sourceRGShellBounds_selectedTree_hasSum Γ τ hτ D k κ c₁ cΓ cGram
      g hm hg a h root (fun j => (α j, z.val j))
    simpa only [G, C, lines, lift, M, s, sub_zero, jetKernelOneStepUnitPairing,
      jetKernelOneStepJetPairing, sourceRGShellPairing, jetKernelOneStepShellPairingData,
      jetKernelOneStepShellPairing] using And.intro hz.1 hz.2.2
  let f (z : W) (η : B) := baseline z * lines z η
  have hfNorm (z : W) : Summable (fun η => ‖f z η‖) ∧
      (∑' η, ‖f z η‖) ≤ ‖baseline z‖ * M := by
    simp only [f, norm_mul]
    refine ⟨(hline z).1.mul_left _, ?_⟩
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (hline z).2 (norm_nonneg _)
  have hsum : Summable (fun p : W × B => ‖f p.1 p.2‖) := by
    apply (summable_prod_of_nonneg (fun p : W × B => norm_nonneg (f p.1 p.2))).mpr
    exact ⟨fun z => (hfNorm z).1, (hbaseline.mul_right _).of_nonneg_of_le
      (fun z => tsum_nonneg fun _ => norm_nonneg (f z _)) fun z => (hfNorm z).2⟩
  let e := hmsosSampledShell_sourceImageOccurrencesEquiv Γ a pins root hroot pivot x b hb
  have he (p : W × B) : row (e p) = f p.1 p.2 := by
    change (∏ i, if i ∈ pins then
        S i (fun j => lift p.1 p.2 ((a.words i).get j) -
          ((if i ∈ pins then p.2.val i else 0 : Γ) : ℤ × ℤ)) else
        U i (fun j => lift p.1 p.2 ((a.words i).get j))) * lines p.1 p.2 = _
    dsimp only [f, baseline, lift]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    have hi (j : Fin (a.words i).length) : a.owner ((a.words i).get j) = i :=
      a.support i _ (List.get_mem _ _)
    simp_rw [hi]
    by_cases ht : i ∈ pins
    · simp only [ite_eq_left ht, add_sub_cancel_right]
    · simp only [ite_eq_right ht]
      exact hU i _ _
  exact e.summable_iff.mp (hsum.congr fun p => congrArg norm (he p).symm)

end TiltedIsing.Impl.Transfer

end
