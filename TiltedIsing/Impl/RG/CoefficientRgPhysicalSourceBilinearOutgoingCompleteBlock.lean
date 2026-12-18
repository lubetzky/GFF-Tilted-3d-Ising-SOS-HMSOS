-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearOutgoingRetained
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBranchingSeries
import Mathlib.Tactic

/-! # Counted complete-degree block of the physical bilinear series -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- Retained occurrence and color data with a positive even output at
the complete input degrees `f`. -/
abbrev SourceRGBilinearOutgoingSector {r : ℕ} (f : Fin (r + 1) → ℕ) :=
  let d i := f i - 2
  Σ e : {e // e ∈ sourceRGBilinearOutgoingRetained d},
    Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
      JetKernelOneStepColorFiber d e.val S

/-- Recover the actual ordered color datum from a term of the outgoing
series. -/
@[expose] noncomputable def SourceRGBilinearOutgoingSector.datum {r : ℕ}
    {f : Fin (r + 1) → ℕ} (z : SourceRGBilinearOutgoingSector f) :
    JetKernelOneStepColorDatum (r + 1) :=
  jetKernelOneStepDatumOfFiber (Nat.succ_pos r) (fun i => f i - 2) z.1.val z.2.1 z.2.2

/-- The number of outgoing pairs in excess of the leading pair. -/
@[expose] def SourceRGBilinearOutgoingSector.orderExcess {r : ℕ}
    {f : Fin (r + 1) → ℕ} (z : SourceRGBilinearOutgoingSector f) : ℕ :=
  (∑ i, z.1.val i) / 2 - 1

/-- For a fixed complete degree vector, the selected representatives
agree on adapted tests and obey a common outgoing mass bound. -/
structure SourceRGBilinearOutgoingBlock
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (g : JetKernelOneStepPairingData D.shell.p) (ζ : ℂ) (κ ρ : ℝ)
    {r : ℕ} (f : Fin (r + 1) → ℕ) (root : Fin (r + 1)) (hroot : f root = 2)
    (U : Fin (r + 1) → SourceRGRawKernel) (bound : ℝ) where
  raw : (q : SourceRGBilinearOutgoingSector f) →
    (Fin q.datum.external → JetLeg) → (Fin q.datum.external → ℤ × ℤ) → ℂ
  pairing : ∀ q : SourceRGBilinearOutgoingSector f,
    SourceRGBilinearOutgoingRepresents D j g q.datum root
      (finCongr (by
        rw [q.datum.length]
        change 2 = f root - 2 + 2
        rw [hroot])) U (raw q)
  summable : ∀ q : SourceRGBilinearOutgoingSector f,
    Summable (sourceRGBilinearOutgoingTerm (raw q) ζ κ ρ
      (infraredScale D.shell j) q.orderExcess)
  mass_le : (∑' q : SourceRGBilinearOutgoingSector f, ∑' u,
      sourceRGBilinearOutgoingTerm (raw q) ζ κ ρ
        (infraredScale D.shell j) q.orderExcess u) ≤ bound

/-- The marked child is unpinned, so its mass does not depend on the
choice of pivot. -/
theorem sourceRGChildMassTerm_marked_pivot_eq {n : ℕ} (p q : Fin n)
    (κ s b : ℝ) (U : SourceRGRawKernel) :
    sourceRGChildMassTerm True p κ s b U = sourceRGChildMassTerm True q κ s b U := by
  funext u
  simp only [sourceRGChildMassTerm, ite_true]

set_option backward.isDefEq.respectTransparency false in
/-- For even complete degrees, the signed outgoing block has the counted
majorant of the actual ordinary jet kernel and the marked bilinear mass.
The same degree weight is used at the input and output (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem matchedBulkFlow_physicalBilinear_outgoingCompleteBlock_of_causal
    (D : AdaptedInfraredCutoffData) (hcut : (D.shell.dStar : ℝ) ≤ 1) :
    ∃ ε κ cΓ lam Cmoment : ℝ,
      0 < ε ∧ 0 < κ ∧ 0 < cΓ ∧ 0 < lam ∧ 0 < Cmoment ∧
    ∀ b > 0, b ≤ 1 → ∃ C > 0,
    ∀ ρ > 0, ∀ {κFlow ρFlow K : ℝ} (O : CoefficientRgMatchedBulkFlowOutput D κFlow ρFlow),
      O.FlowIsCausal → O.HasCausalNormalization K → K * O.dBeta ^ 2 ≤ ε →
    ∀ j,
    let s := infraredScale D.shell j
    let ζ := O.prescribedHistory.normalization j
    let g := sourceRGPairing D O.normalizedShells j
    ∀ (V : JetKernel D.shell.p) (U : SourceRGRawKernel), V.FiniteAt κ ρ s →
    let M := sourceRGChildMassTerm True (0 : Fin 2) κ s b U
    Summable M →
    ∀ {r : ℕ}, 0 < r → ∀ (f : Fin (r + 1) → ℕ) (root : Fin (r + 1))
      (hroot : f root = 2), (∀ i, 2 ≤ f i ∧ Even (f i)) →
    let a := (ρ / ρ) * Real.sqrt (‖ζ⁻¹‖ / 2)
    let N := V.oneStepInputDegreeMass κ ρ s
    let H (n : ℕ) := if n = 2 then (ρ * Real.sqrt s) ^ 2 / 2 * ∑' z, M z else 0
    Nonempty (SourceRGBilinearOutgoingBlock D j g ζ κ ρ f root hroot
      (Function.update (fun _ => V.value) root U)
      ((Cmoment * (s / 2)) * C *
        (jetKernelOneStepCountedBranching f a (Real.sqrt cΓ / ρ) lam *
          ∏ i, Function.update (fun _ : Fin (r + 1) => N) root H i (f i)))) := by
  obtain ⟨ε, κ, cΓ, lam, L, Cmoment, hε, hκ, hΓ, hlam, hL, hmoment, hblock⟩ :=
    matchedBulkFlow_physicalBilinear_outgoingBlock_of_causal D hcut
  refine ⟨ε, κ, cΓ, lam, Cmoment, hε, hκ, hΓ, hlam, hmoment, ?_⟩
  intro b hb hb₁
  let C := (4 * L + 2) * (2 / b ^ 2)
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro ρ hρ κFlow ρFlow K O hflow hnorm hsmall j s ζ g V U hV M hM r hr f root hf heven a N H
  let d i := f i - 2
  have hd (i) : d i + 2 = f i := Nat.sub_add_cancel (heven i).1
  have hdroot : d root = 0 := by dsimp only [d]; rw [hf]
  let W := Function.update (fun _ : Fin (r + 1) => V.value) root U
  let pivot (i : Fin (r + 1)) : Fin (d i + 2) := 0
  let mass i := sourceRGChildMassTerm (i = root) (pivot i) κ s b (W i)
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have htranslation (i : Fin (r + 1)) (hi : i ≠ root) :
      ∀ α x t, ‖W i (d i + 2) α (fun f => x f + t)‖ = ‖W i (d i + 2) α x‖ := by
    intro α x t
    rw [show W i = V.value from Function.update_of_ne hi ..]
    exact V.norm_translate _ α x t
  have hmarked (n : ℕ) (h : n = 0) (pin : Fin (n + 2)) :
      Summable (sourceRGChildMassTerm True pin κ s b U) ∧
        ((ρ * Real.sqrt s) ^ (n + 2) / ((n + 2).factorial : ℝ)) *
          ∑' u, sourceRGChildMassTerm True pin κ s b U u = H (f root) := by
    subst n
    rw [sourceRGChildMassTerm_marked_pivot_eq pin (0 : Fin 2) κ s b U]
    exact ⟨hM, by simp only [H, hf, ite_true, M]; norm_num⟩
  have hm₁ i : Summable (mass i) := by
    by_cases hi : i = root
    · subst i
      simpa only [mass, W, Function.update_self, eq_self] using
        (hmarked (d root) hdroot (pivot root)).1
    · simpa only [mass, W, hi, Function.update_of_ne hi] using
        (sourceRGChildMassTerm_ordinary_of_finiteAt hV hρ hs b (d i) (pivot i)).1
  have hm₂ i : ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
      ∑' u, mass i u = Function.update (fun _ : Fin (r + 1) => N) root H i (f i) := by
    by_cases hi : i = root
    · subst i
      simpa only [mass, W, Function.update_self, eq_self] using
        (hmarked (d root) hdroot (pivot root)).2
    · have h := sourceRGChildMassTerm_ordinary_weighted_of_finiteAt hV hρ hs b (d i)
          ((hd i).symm ▸ (heven i).2) (pivot i)
      conv at h => rhs; rw [hd i]
      simpa only [mul_pow, mass, W, hi, Function.update_of_ne hi, N] using h
  let E := sourceRGBilinearOutgoingRetained d
  let k (e : Fin (r + 1) → ℕ) := (∑ i, e i) / 2 - 1
  let q (e : Fin (r + 1) → ℕ) := ((∑ i, (d i + 2)) - ∑ i, e i) / 2
  have hE (e) (he : e ∈ E) := sourceRGBilinearOutgoingRetained_spec
    (fun i => (hd i).symm ▸ (heven i).2) he
  obtain ⟨raw, htest, hsum, hle⟩ := hblock O hflow hnorm hsmall j hb hb₁ hρ hρ.le
    hr d root hdroot E k q hE pivot W htranslation hm₁
  let R (z : SourceRGBilinearOutgoingSector f) := raw z.1 z.2.1 z.2.2
  refine ⟨⟨R, fun z => htest z.1 z.2.1 z.2.2, fun z => hsum z.1 z.2.1 z.2.2, ?_⟩⟩
  change (∑' z : SourceRGBilinearOutgoingSector f, ∑' u,
    sourceRGBilinearOutgoingTerm (R z) ζ κ ρ s z.orderExcess u) ≤ _
  dsimp only [SourceRGBilinearOutgoingSector]
  rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
  have hsum_finite (e : E) :
      (∑' z : Σ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
        JetKernelOneStepColorFiber d e.val S, ∑' u,
          sourceRGBilinearOutgoingTerm (R ⟨e, z⟩) ζ κ ρ s (k e) u) =
        ∑ S : JetKernelOneStepSelections (fun i => d i + 2) e.val,
          ∑ c : JetKernelOneStepColorFiber d e.val S, ∑' u,
            sourceRGBilinearOutgoingTerm (raw e S c) ζ κ ρ s (k e) u := by
    rw [Summable.tsum_sigma (Summable.of_finite), tsum_fintype]
    exact Finset.sum_congr rfl fun S _ => tsum_fintype _
  refine (le_of_eq (Finset.sum_congr rfl fun e _ => hsum_finite e)).trans (hle.trans_eq ?_)
  change (Cmoment * (s / 2)) * C *
      (jetKernelOneStepCountedBranching (fun i => d i + 2) a (Real.sqrt cΓ / ρ) lam *
        ∏ i, ((ρ * Real.sqrt s) ^ (d i + 2) / ((d i + 2).factorial : ℝ)) *
          ∑' u, mass i u) = _
  simp_rw [hm₂]
  rw [show (fun i => d i + 2) = f from funext hd]

end TiltedIsing.Impl.RG
