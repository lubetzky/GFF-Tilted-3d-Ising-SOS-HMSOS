-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickCenterCharge
import Mathlib.Tactic

/-! # Complete factors on each routed Wick image -/

public section

open Classical
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG

/-- Joining the independent loops with the periodized tree spectra
gives the complete product of lines on each reciprocal branch. Each
line's lattice phase uses that branch's momentum. -/
theorem DiracConnectedIncidence.periodizedRoutedProduct_eq_sum
    {V : Type*} [Fintype V] {q : ℕ} (G : DiracConnectedIncidence V q)
    (a : V → ReferenceSamplingPlane) (b : Fin q → Fin 2 → ℤ)
    (f : Fin q → ReferenceSamplingPlane → ℂ)
    (k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) :
    (∏ e : {e : Fin q // e ∉ Set.range G.parentLine},
      Complex.exp (referenceLatticeFourierPairing (k e) (b e.val)) * f e.val (k e)) *
      (∏ v : {v : V // v ≠ G.root},
        let e := G.parentLine v
        let p := G.routeMomenta a k e
        Complex.exp (referenceLatticeFourierPairing p (b e)) *
          referencePeriodizedTorus (fun x => f e (WithLp.toLp 2 x))
            (fun i => (p i : UnitAddCircle))) =
      ∑ s : {v : V // v ≠ G.root} → ReferenceShift × ReferenceShift,
        ∏ e, Complex.exp (referenceLatticeFourierPairing (G.imageRoute a k s e) (b e)) *
          f e (G.imageRoute a k s e) := by
  rw [G.periodizedTreeProduct_eq_imageSum a b f k, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [← G.treeLoopEquiv.prod_comp, Fintype.prod_sum_type]
  simp only [G.treeLoopEquiv_inl, G.treeLoopEquiv_inr, G.imageRoute_loop]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro v _
  have h : G.treeLoopEquiv.symm (G.parentLine v) = Sum.inl v :=
    G.treeLoopEquiv.symm_apply_eq.mpr (G.treeLoopEquiv_inl v)
  simp only [DiracConnectedIncidence.imageRoute, Function.comp_apply, h, Sum.elim_inl]

/-- On a fixed reciprocal branch the retained phase and jets, and all
contracted phases and jets, are exactly the complete incoming-word
factor times the product of undifferentiated normalized shells. The
black slots are selected by the original Wick permutation. -/
theorem coefficientRgReferenceWickBranchFactors
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {q n : ℕ} (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) (p : Fin q → ReferenceSamplingPlane)
    (m : Fin (q + q + n) → JetMultiIndex) (x : Fin (q + q + n) → ℤ × ℤ) :
    let black (e : Fin q) := Fin.castAdd n (Fin.castAdd q (σ e))
    let white (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let retain (i : Fin n) := Fin.natAdd (q + q) i
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let t := referenceWickAngularMomentum ∘ p
    let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
    let D' := referenceLatticeOriented D
    let hdet := coefficientRgReferenceOrientedDet_pos D
    let f e := (coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
      (referenceLatticeOrientedFlavor D (w e)) (m (black e)) (m (white e)) hz).propagator.spectrum
      (D'.cutoffConvention hdet)
    (jetSymbolPhase α u (x ∘ retain) * jetWordMultiplier α (m ∘ retain) u) *
        (∏ e, Complex.exp (referenceLatticeFourierPairing (p e)
          ![(x (black e) - x (white e)).1, (x (black e) - x (white e)).2]) * f e (p e)) =
      (jetSymbolPhase b ℓ x * jetWordMultiplier b m ℓ) *
        ∏ e, criticalComplexShells D z true j (w e) (t e) := by
  intro black white retain b t ℓ D' hdet f
  let π : (Fin n ⊕ (Fin q ⊕ Fin q)) ≃ Fin (q + q + n) :=
    (Equiv.sumComm _ _).trans ((Equiv.sumCongr
      ((Equiv.sumCongr σ (Equiv.refl _)).trans finSumFinEquiv) (Equiv.refl _)).trans finSumFinEquiv)
  have hbSlot (e : Fin q) : π (Sum.inr (Sum.inl e)) = black e := rfl
  have hwSlot (e : Fin q) : π (Sum.inr (Sum.inr e)) = white e := rfl
  have hrSlot (i : Fin n) : π (Sum.inl i) = retain i := rfl
  have hb (e : Fin q) : b (π (Sum.inr (Sum.inl e))) = jetBlackLabel (w e) := by
    simp only [hbSlot, black, b, Fin.append_left, Equiv.symm_apply_apply]
  have hw (e : Fin q) : b (π (Sum.inr (Sum.inr e))) = jetWhiteLabel (w e) := by
    simp only [hwSlot, white, b, Fin.append_left, Fin.append_right]
  have hk : Sum.elim u (Sum.elim t t) ∘ π.symm = ℓ := by
    symm
    apply (π.eq_comp_symm _ _).mpr
    funext i
    rcases i with i | (e | e)
    · simp only [Function.comp_apply, hrSlot, retain, ℓ, Fin.append_right, Sum.elim_inl]
    · simp only [Function.comp_apply, hbSlot, black, ℓ, Fin.append_left, Sum.elim_inr,
        Sum.elim_inl, Equiv.symm_apply_apply]
    · simp only [Function.comp_apply, hwSlot, white, ℓ, Fin.append_left, Fin.append_right, Sum.elim_inr]
  have h := referenceWickRoutedWord_factors π b w u p m x hb hw
  change jetSymbolPhase b (Sum.elim u (Sum.elim t t) ∘ π.symm) x = _ ∧
    jetWordMultiplier b m (Sum.elim u (Sum.elim t t) ∘ π.symm) = _ at h
  rw [hk] at h
  have hret : jetSymbolPhase α u (x ∘ retain) =
      ∏ i, renormalizedLatticeCharacter (jetLabelSign (α i) • u i) (x (retain i)) := by
    simp only [jetSymbolPhase, Finset.mul_sum, Complex.exp_sum, Function.comp_apply]
    apply Finset.prod_congr rfl
    intro i _
    unfold renormalizedLatticeCharacter momentumPairing sourceMomentumDot
    rw [← Complex.ofReal_mul]
    apply congrArg (fun y : ℝ => Complex.exp (Complex.I * (y : ℂ)))
    let d := jetLabelSign (α i)
    let y := rgIntegerDisplacement (x (retain i))
    change d * ((u i).1 * y.1 + (u i).2 * y.2) =
      (d * (u i).1) * y.1 + (d * (u i).2) * y.2
    ring
  have hs (e : Fin q) : f e (p e) =
      (jetLegMultiplier (jetBlackLabel (w e)) (m (black e)) (t e) *
        jetLegMultiplier (jetWhiteLabel (w e)) (m (white e)) (t e)) *
        criticalComplexShells D z true j (w e) (t e) :=
    coefficientRgComplexReferenceWickGraphLine_oriented_spectrum D z _ _ j _ _ _ hz _
  rw [h.1, h.2, hret]
  have hrLabel (i : Fin n) : b (retain i) = α i := Fin.append_right _ _ i
  simp only [hbSlot, hwSlot, hrSlot, hrLabel]
  simp_rw [hs, ← mul_assoc, Finset.prod_mul_distrib]
  unfold jetWordMultiplier
  simp only [Function.comp_apply]
  ac_rfl

end TiltedIsing.Impl.RG
