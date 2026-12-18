-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceJetTransport
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceRescaledGram
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceAnchoredDatum
import Mathlib.Tactic

/-! # The full jet weights in the anchored marked datum estimate -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- A marked datum with one source-anchored input has a summable,
jet-weighted absolute mass. The estimate keeps the engineering row
factor, the full retained jet weight and every occurrence factorial.
Only the marked input uses an unpinned spatial mass. This estimates
the uncentered contraction of a raw marked input (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGAlternatingDatum_sourceAnchored_jetTotal_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r q n : ℕ} (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (ha : ∀ i, Even (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ) (hN0 : ∀ i, 0 ≤ N i)
    (hOrd : ∀ i, i ≠ root →
      let mass (y : {y : Fin (a.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0}) :=
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          (s ^ jetWordOrder (fun j => (y.val j).1) *
            ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
      Summable mass ∧ ∑' y, mass y ≤ N i)
    (hMark :
      let mass (y : Fin (a.words root).length → JetLeg × (ℤ × ℤ)) :=
        sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
          (s ^ jetWordOrder (fun j => (y j).1) *
            ‖K root (fun j => (y j).1) (fun j => (y j).2)‖)
      Summable mass ∧ ∑' y, mass y ≤ N root) :
    let mass (u : (Fin n → JetLeg) × (Fin n → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        (s ^ jetWordOrder u.1 * ‖jetKernelOneStepAlternatingContraction a g.value K u.1 u.2‖) /
          (n.factorial : ℝ)
    Summable mass ∧ (∑' u, mass u) ≤
      (1 / ∏ i, ((a.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((Real.sqrt (cΓ * s)) ^ (2 * (q - r)) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  let := G.normedGroup
  let := G.innerSpace
  let g' := sourceRGRescaledPairing g s
  let K' (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) := (s : ℂ) ^ jetWordOrder α * K i α x
  let R := Real.sqrt (cΓ * s)
  let W (_ : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) := sourceAnchoredAreaWeight κ s 0 x
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hnorm (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → ℤ × ℤ) :
      ‖K' i α x‖ = (s ^ jetWordOrder α) * ‖K i α x‖ := by
    simp only [K', norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos G.scale_pos]
  have hGr := jetKernelOneStep_concrete_gram s cΓ G.scale_pos g.value G.left G.right
    G.gram G.left_bound G.right_bound
  have hr := fun h y i => jetKernelOneStepParentRow_summable a g'.value
    (fun t l m => g'.translate t l m) κ s (c₁ / s)
    (fun l m => (G.rescaledLine_summable l m).1)
    (fun l m => (G.rescaledLine_summable l m).2) root pivot h y i
  have hr' : s ^ 2 * (c₁ / s) = c₁ * s := by
    have hs : s ≠ 0 := G.scale_pos.ne'
    field_simp
  have hsp := jetKernelOneStep_sourceAnchored_spatial_bound a g' K' root pivot
    (fun i hi α x t => by rw [hnorm, hnorm, hK i hi α x t])
    κ s R (c₁ * s) G.kappa_nonneg G.scale_pos hR
    (mul_nonneg G.line_pos.le G.scale_pos.le) N hN0
    (fun i hi => by simpa only [hnorm] using hOrd i hi)
    (by simpa only [hnorm] using hMark)
    (fun h y i => by rw [← hr']; exact hr h y i)
  have hOut := sourceRGAlternatingDatum_total_le_of_complete a ha g'.value K'
    (jetKernelOneStepRescaledVector s (fun l => l.1.2.order) G.left)
    (jetKernelOneStepRescaledVector s (fun l => l.1.2.order) G.right)
    hR hGr.1 hGr.2.1 hGr.2.2 W
    (fun _ x => by unfold W sourceAnchoredAreaWeight jetPositionWeight; positivity)
    (fun _ x π => sourceAnchoredAreaWeight_permute κ s 0 x π) hsp.1
  have hjet (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) :
      ‖jetKernelOneStepAlternatingContraction a g'.value K' α x‖ =
        s ^ jetWordOrder α * ‖jetKernelOneStepAlternatingContraction a g.value K α x‖ := by
    change ‖jetKernelOneStepAlternatingContraction a (jetKernelOneStepJetPairing s g.value)
      K' α x‖ = _
    rw [sourceRGAlternatingContraction_rescaleJets a ha g.value K G.scale_pos α x]
    simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos G.scale_pos]
  simp only [hjet, W] at hOut
  exact ⟨hOut.1, hOut.2.trans (mul_le_mul_of_nonneg_left hsp.2 (by positivity))⟩

/-- The jet-weighted datum estimate on the actual signed raw term with
one marked slot. The other slots are masked copies of the original
zero-source interaction. The signed expression retains the original
degree and all occurrence factorials (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawMarkedColor_sourceAnchored_jetTotal_le_of_shellControl
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ}
    (G : JetKernelTreeShellControl g κ s c₁ cΓ)
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (V : JetKernel p)
    (K : SourceRGRawKernel) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (N : Fin (r + 1) → ℝ) (hN0 : ∀ i, 0 ≤ N i) :
    let marked α x := if d.mask root α then K (d.family.words root).length α x else 0
    let ord := jetKernelOneStepMaskedInput d.family d.mask (fun _ => V)
    (∀ i, i ≠ root →
      let mass (y : {y : Fin (d.family.words i).length → JetLeg × (ℤ × ℤ) //
        (y (pivot i)).2 = 0}) :=
        (s ^ 2)⁻¹ * jetPositionWeight κ s (fun j => (y.val j).2) *
          (s ^ jetWordOrder (fun j => (y.val j).1) *
            ‖ord i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
      Summable mass ∧ ∑' y, mass y ≤ N i) →
    (let mass (y : Fin (d.family.words root).length → JetLeg × (ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 (fun j => (y j).2) *
        (s ^ jetWordOrder (fun j => (y j).1) * ‖marked (fun j => (y j).1) (fun j => (y j).2)‖)
     Summable mass ∧ ∑' y, mass y ≤ N root) →
    let inputs := Function.update (fun _ => V.value) root K
    let mass (u : (Fin d.external → JetLeg) × (Fin d.external → ℤ × ℤ)) :=
      sourceAnchoredAreaWeight κ s 0 u.2 *
        (s ^ jetWordOrder u.1 *
          ‖sourceRGRawColorContraction g (r + 1) d inputs d.external u.1 u.2‖) /
        (d.external.factorial : ℝ)
    Summable mass ∧ (∑' u, mass u) ≤
      (1 / ∏ i, ((d.family.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin d.pairs ⊕ Fin d.pairs //
            Sum.elim d.family.blackVertex d.family.whiteVertex j = v})) : ℝ) *
          ((Real.sqrt (cΓ * s)) ^ (2 * (d.pairs - r)) * (∏ i, N i) * (c₁ * s) ^ r)) := by
  classical
  intro marked ord hOrd hMark inputs mass
  let U := sourceRGRawMaskedInput d.family d.mask inputs
  have hU : U = Function.update ord root marked := by
    dsimp only [U, inputs]
    rw [sourceRGRawMaskedInput_update_jetKernel]
    unfold jetKernelOneStepRawSlotInput
    funext i α x
    by_cases hi : i = root
    · subst i
      simp only [Function.update_self]
      by_cases hm : d.mask root α <;> simp [marked, hm]
    · simp only [Function.update, dite_eq_right hi, ord]
  have huv (i : Fin (r + 1)) (hi : i ≠ root) : U i = ord i := by
    rw [hU, Function.update_of_ne hi]
  have hur : U root = marked := by rw [hU, Function.update_self]
  have hK (i : Fin (r + 1)) (hi : i ≠ root) (α : Fin (d.family.words i).length → JetLeg)
      (x : Fin (d.family.words i).length → ℤ × ℤ) (t : ℤ × ℤ) :
      ‖U i α (fun j => x j + t)‖ = ‖U i α x‖ := by
    rw [huv i hi]
    exact jetKernelOneStepMaskedInput_norm_translate d.family d.mask (fun _ => V) i α x t
  have h := sourceRGAlternatingDatum_sourceAnchored_jetTotal_le_of_shellControl G d.family
    (fun j => (d.length j).symm ▸ d.even j) U root pivot hK N hN0
    (fun i hi => by rw [huv i hi]; exact hOrd i hi)
    (by rw [hur]; exact hMark)
  have hraw (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
      sourceRGRawColorContraction g (r + 1) d inputs d.external α x =
        jetKernelOneStepAlternatingContraction d.family g.value U α x := by
    change sourceRGRawSector (n := d.external)
      (jetKernelOneStepAlternatingContraction d.family g.value U) d.external α x = _
    rw [sourceRGRawSector, dite_eq_left rfl]
    rfl
  dsimp only [mass]
  simp only [hraw]
  exact h

end TiltedIsing.Impl.RG
