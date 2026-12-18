-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksIncomingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksExteriorReassembly
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineBranchTags
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineBranchHistory

import Mathlib.Tactic

/-! # Incoming joined mass of the fresh marked branching kernels -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

private theorem markedCoefficient_eq_zero_of_input_zero
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (g dg : JetKernelOneStepPairingData p) (s : ℝ)
    (o : WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length))
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (α : Fin (q + q + (n + 1)) → JetLeg)
    (hzero : ∀ x : Fin (q + q + (n + 1)) → Pt,
      jetKernelOneStepInputProduct d
        (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i)) = 0) :
    wickSineMarkedCompleteCoefficient d h g dg s o mask K α = 0 := by
  funext x
  unfold wickSineMarkedCompleteCoefficient
  calc
    _ = ∑' _ : Fin (q + q) → JetLeg × Pt, (0 : ℂ) := by
      apply tsum_congr
      intro u
      let z := jetKernelOneStepOccurrences u (α ∘ Fin.natAdd (q + q)) x.val
      change (if (fun i => (z i).1) = α then wickSineMarkedCompleteRow d h g dg s o mask K z else 0) = 0
      split_ifs with hz
      · have he : z = fun i => (α i, (z i).2) :=
          funext fun i => Prod.ext (congrFun hz i) rfl
        have hprod := hzero (fun i => (z i).2)
        rw [← he] at hprod
        rw [wickSineMarkedCompleteRow, hprod, zero_mul]
      · rfl
    _ = _ := by simp

/-- At an actual component tuple the child factors are disjoint masked
slices. A vanishing complete label discharges every marked coefficient;
otherwise the actual slope leaves justify the signed displacement sum. -/
theorem KernelChart.sineComponent_markedIncomingMass_le_of_joined [JetSamplingKernel] :
    ∀ {κ : ℝ}, 0 ≤ κ → ∀ (D : KernelChart) {j : ℕ}
        (H : Hist (j + 1)) (R : KernelRoots D.p),
        ∀ {dg : JetKernelOneStepPairingData D.p} {s c₁ cΓ radius b η : ℝ}
            (S : JetKernelTreeShellControl (D.oldUnitPair H) (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
            (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
            (_hS : S.HasDisplacementBound radius) (_hT : T.HasDisplacementBound radius)
            (_hr : 0 < radius) (_hη : 0 < η)
            (_hs : s = infraredScale D.shell (j + 1)) (_hb : 0 < b)
            (_hR : ∀ i, wickJoinedNormAt (R.term i) κ b s < ⊤),
        let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
            (l m : JetLeg) (a b : Option (Fin 2)) (x : Pt) :=
          ‖sineWickCovariance G a b (l, x) (m, 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
        let f (l : JetLeg) (a : Option (Fin 2)) := a.elim 1 (fun _ => radius) * s ^ l.2.order
        (∀ l m a b, Summable (F (D.oldUnitPair H).value l m a b) ∧
          (∑' x, F (D.oldUnitPair H).value l m a b x) ≤ (c₁ / s) * f l a * f m b) →
        (∀ l m a b, Summable (F dg.value l m a b) ∧
          (∑' x, F dg.value l m a b x) ≤ ((η * c₁) / s) * f l a * f m b) →
        ∀ {r q n : ℕ} [Nontrivial (Fin (r + 1))]
            (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
            (_hdeg : ∀ i, 2 ≤ (d.words i).length)
            (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
            (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
            (hpin : (d.words root).get (pivot root) = Fin.natAdd (q + q) (0 : Fin (n + 1)))
            (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
            (a : Fin (r + 1) → Unit ⊕ Unit ⊕ Unit ⊕ R.Ix)
            (u : (i : Fin (r + 1)) → sineAddressComponents (a i))
            (α : Fin (q + q + (n + 1)) → JetLeg),
        let K i := D.sineInputComponent H R (a i) (u i)
        let active i := (D.sineInputSlopeComponent H R (a i) (u i)).isSome
        let word i := fun k => α ((d.words i).get k)
        let N i := if mask i (word i) then D.sineComponentLabelBudget H R (a i) (u i) κ s (word i) else 0
        let B := 250 * η * ((cΓ * s) ^ (q - r) * (2 * c₁ / s) ^ r) *
          (∏ i, if active i then radius else 1) * ∏ i, N i
        let coef o := wickSineMarkedCompleteCoefficient d h (D.oldUnitPair H) dg s o mask K α
        (∑ o, ENNReal.ofReal ((4 / 5 : ℝ) ^ q) *
          wickSineCompleteRetainedMass κ s (coef o)) ≤ ENNReal.ofReal B := by
  intro κ hκ D j H R dg s c₁ cΓ radius b η S T hS hT hr hη hs hb hR F f hline hdline
    r q n _ d hdeg h root pivot hpin mask a u α K active word N B coef
  let A (x : Fin (q + q + (n + 1)) → Pt) :=
    jetKernelOneStepInputProduct d
      (jetKernelOneStepMaskedInput d mask (fun i => (K i).rescaleJets s)) (fun i => (α i, x i))
  by_cases hzero : ∀ x, A x = 0
  · have hc o : coef o = 0 :=
      markedCoefficient_eq_zero_of_input_zero d h _ _ s o mask K α hzero
    simp [hc, wickSineCompleteRetainedMass]
  · have hmask (i : Fin (r + 1)) : mask i (word i) := by
      by_contra hi
      apply hzero
      intro x
      unfold A jetKernelOneStepInputProduct
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact ite_eq_right hi
    obtain ⟨L, hL⟩ := (D.sineLeaves_or_zero_of_componentLabels H R d h mask a u s α).resolve_left hzero
    have hactive i : (L i).elim 1 (fun _ => radius) = if active i then radius else 1 := by
      have he := congrArg Option.isSome (hL i).1
      rw [← show (L i).isSome = active i by simpa only [Option.isSome_map, active] using he]
      cases L i <;> rfl
    have hfin i : (K i).FiniteAt κ b s :=
      D.sineInputComponent_finiteAt_of_joined H R κ b s hκ S.scale_pos hR (a i) (u i)
    have hchild i := D.sineComponentLabelBudget_centered_of_joined H R κ b s hb S.scale_pos hR
      d mask i a u (pivot i) (hdeg i) (L i) α (hL i).1
      (fun leaf he => ((hL i).2 leaf he).2.1)
    have hmass := wickSineMarkedCompleteCoefficient_incomingMass_le_of_rows D.shell (j + 1) hκ S T
      hS hT hr hη d h root pivot hpin mask K L α q le_rfl N hb hfin hdeg (fun i leaf he => ((hL i).2 leaf he).1)
      (fun i leaf he => ((hL i).2 leaf he).2.1)
      (fun _ _ => hline _ _ _ _) (fun _ _ => hdline _ _ _ _)
      (fun i => (hchild i).1) (fun i => by
        unfold N
        rw [ite_eq_left (hmask i)]
        exact (hchild i).2) hs
    simpa only [hactive] using hmass

/-- A compatible history, a complete jet label, and one of its actual
line or residual matrix occurrences. Labels refine an occurrence
without identifying two equal physical entries. -/
abbrev WickMarkedRootIndex {r q m : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m)) :=
  (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex) ×
    (Fin (q + q + m) → JetLeg) ×
      WickPrimitiveMark h.1.val.toList.length (q - h.1.val.toList.length)

/-- Signed marked root with the original datum normalization, sibling
factorial, and outgoing field rescaling. The fixed complete coefficient
was taken in jet units at `s`, so the retained jet factor is undone once. -/
@[expose] noncomputable def wickMarkedRoot {p : Fin 2 → ℝ × ℝ} {r q m : ℕ}
    (g dg : JetKernelOneStepPairingData p) (s : ℝ) (ζ : ℂ) :
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + m)) →
    ((i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop) →
    (Fin (r + 1) → JetKernel p) → WickMarkedRootIndex d → JetKernel p :=
  match m with
  | 0 => fun _ _ _ _ => JetKernel.zero p
  | n + 1 => fun d mask K i =>
    let J := i.2.1 ∘ Fin.natAdd (q + q)
    let c := ζ⁻¹ ^ ((n + 1) / 2) * ((r + 1).factorial : ℂ)⁻¹ *
      jetKernelOneStepDatumNormalization d * ((s : ℂ) ^ jetWordOrder J)⁻¹
    wickMarkedCoefficientKernel p J c
      (wickSineMarkedCompleteCoefficient d i.1 g dg s i.2.2 mask K i.2.1)

/-- The original field and sibling factors with next-shell retained jets. -/
theorem wickMarkedRoot_joinedPretrim_le
    {p : Fin 2 → ℝ × ℝ} {r q n : ℕ} (hn : 1 ≤ n)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (g dg : JetKernelOneStepPairingData p) (κ b s : ℝ) (hb : 0 ≤ b) (hs : 0 < s) (ζ : ℂ)
    (mask : (i : Fin (r + 1)) → (Fin (d.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p) (i : WickMarkedRootIndex d) :
    let J := i.2.1 ∘ Fin.natAdd (q + q)
    let W := b ^ (n + 1) * (s / 2) ^ ((n + 1 : ℝ) / 2 - 2) *
      ‖ζ⁻¹ ^ ((n + 1) / 2)‖ * ‖((r + 1).factorial : ℂ)⁻¹‖ *
      (‖jetKernelOneStepDatumNormalization d‖ / ((n + 1).factorial : ℝ))
    (wickJoinedReweight (wickMarkedRoot g dg s ζ d mask K i) κ s).pretrimNorm κ b s ≤
      ENNReal.ofReal (W * ((1 / 2 : ℝ) ^ jetWordOrder J)) *
        wickSineCompleteRetainedMass κ s
          (wickSineMarkedCompleteCoefficient d i.1 g dg s i.2.2 mask K i.2.1) := by
  intro J W
  unfold wickMarkedRoot
  refine (wickMarkedCoefficientKernel_joinedPretrim_le p hn J _ _ κ b s hb hs).trans_eq ?_
  congr 2
  simp only [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.le]
  dsimp only [W]
  rw [show s / 2 = s * (1 / 2 : ℝ) by ring, mul_pow]
  field_simp [pow_ne_zero _ hs.ne']
  simp only [J, one_div, norm_pow, div_eq_mul_inv, one_mul, norm_inv]
  ring

end TiltedIsing.Impl.RG.Packet3
