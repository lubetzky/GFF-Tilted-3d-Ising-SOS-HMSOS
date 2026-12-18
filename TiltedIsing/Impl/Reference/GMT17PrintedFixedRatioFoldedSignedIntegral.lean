-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedBranchSymbols
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedSpectrum
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickSignedSymbols
import Mathlib.Tactic

/-! # Signed connected matching integral of the folded Taylor schedule -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The signed normalized cell matching equals the reciprocal-branch
integral of the complete folded child symbols. Both the Wick sign
and the datum normalization multiply the assembled integral
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorSignedWick_eq_symbolIntegral
    (D : AdaptedInfraredCutoffData) (E : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (pin : (v : Fin r) → Fin (d v + 2))
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E j) α u) :
    let a := A.wickCenterCharges σ chartCellFermi w α u
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let π := A.routedSlotsEquiv d hd
    let b := Fin.append (Fin.append (fun e => jetBlackLabel (w (σ.symm e)))
      (fun e => jetWhiteLabel (w e))) α
    let slot (v : Fin r) (i : Fin (d v + 2)) := π ⟨v, i⟩
    let black (e : Fin q) := Fin.castAdd n (Fin.castAdd q e)
    let white (e : Fin q) := Fin.castAdd n (Fin.natAdd q e)
    let retain (i : Fin n) := Fin.natAdd (q + q) i
    let X (v : Fin r) := (Fin (d v + 2) → JetMultiIndex) × JetAnchoredPositionTupleAt (d v + 1) (pin v)
    let x (i : (v : Fin r) → X v) (l : Fin (q + q + n)) := (i (π.symm l).1).2.val (π.symm l).2
    let m (i : (v : Fin r) → X v) (l : Fin (q + q + n)) := (i (π.symm l).1).1 (π.symm l).2
    let W (i : (v : Fin r) → X v) :=
      ∏ v, if mask v (b ∘ slot v) then
        (K v).value (d v + 2) (fun l => (b (slot v l), (i v).1 l)) (i v).2.val else 0
    let V (i : (v : Fin r) → X v) :=
      W i * (jetSymbolPhase α u (x i ∘ retain) * jetWordMultiplier α (m i ∘ retain) u)
    let ξ (i : (v : Fin r) → X v) (y : Fin r → Fin 2 → ℤ) : Fin (q + q) → JetLeg × (ℤ × ℤ) :=
      Fin.append
        (fun e => ((jetBlackLabel (w (σ.symm e)), m i (black e)),
          (y (A.blackVertex e) 0 + (x i (black e)).1, y (A.blackVertex e) 1 + (x i (black e)).2)))
        (fun e => ((jetWhiteLabel (w e), m i (white e)),
          (y (A.whiteVertex e) 0 + (x i (white e)).1, y (A.whiteVertex e) 1 + (x i (white e)).2)))
    jetKernelOneStepDatumNormalization A *
      (∑' i : (v : Fin r) → X v, ∑' y : {y : Fin r → (Fin 2 → ℤ) // y root = 0},
        Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (y.val v)) *
          (V i * gaussianMomentCoefficient (jetKernelOneStepCovariance
            (printedFixedRatioFoldedLine E w₀ z j 1).value (ξ i y.val)) σ)) =
      jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          ∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
            let t := referenceWickAngularMomentum ∘ G.imageRoute a k h
            let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
            (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
              ∏ v, if mask v (b ∘ slot v) then
                (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0) := by
  intro a G π b slot black white retain X x m W V ξ
  let I := (v : Fin r) → X v
  have hW : Summable (fun i : I => ‖W i‖) :=
    referenceWickPinnedWeight_summable d K hκ hρ hs hK pin (fun v => b ∘ slot v)
      (fun v => mask v (b ∘ slot v))
  have hV : Summable (fun i : I => ‖V i‖) := by
    let B := ∑ m : Fin n → JetMultiIndex, ‖jetWordMultiplier α m u‖
    apply (hW.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro i
    have hp : ‖jetSymbolPhase α u (x i ∘ retain)‖ = 1 := by
      simp [jetSymbolPhase, Complex.norm_exp]
    simp only [V, norm_mul, hp, one_mul]
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m => ‖jetWordMultiplier α m u‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ (m i ∘ retain)))
      (norm_nonneg _)
  let g := printedFixedRatioFoldedLine E w₀ z j 1
  let sign : ℂ := (Equiv.Perm.sign σ : ℤ)
  let bPos (i : I) (e : Fin q) := ![(x i (black (σ e))).1, (x i (black (σ e))).2]
  let cPos (i : I) (e : Fin q) := ![(x i (white e)).1, (x i (white e)).2]
  let bJet (i : I) (e : Fin q) := m i (black (σ e))
  let cJet (i : I) (e : Fin q) := m i (white e)
  let f (i : I) (y : {x : Fin r → (Fin 2 → ℤ) // x G.root = 0}) :=
    Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (y.val v)) *
      ∏ e, g.value
        ((jetBlackLabel (w e), bJet i e), (y.val (G.source e) 0 + bPos i e 0, y.val (G.source e) 1 + bPos i e 1))
        ((jetWhiteLabel (w e), cJet i e), (y.val (G.target e) 0 + cPos i e 0, y.val (G.target e) 1 + cPos i e 1))
  have hmat (i : I) (y : Fin r → Fin 2 → ℤ) (e : Fin q) :
      jetKernelOneStepCovariance g.value (ξ i y) (σ e) e =
        g.value
          ((jetBlackLabel (w e), bJet i e), (y (G.source e) 0 + bPos i e 0, y (G.source e) 1 + bPos i e 1))
          ((jetWhiteLabel (w e), cJet i e), (y (G.target e) 0 + cPos i e 0, y (G.target e) 1 + cPos i e 1)) := by
    simp only [ξ, jetKernelOneStepCovariance, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply,
      G, diracWickConnectedIncidence, Function.comp_apply, bPos, cPos, bJet, cJet,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have hweighted :
      (∑' i : I, ∑' y : {y : Fin r → (Fin 2 → ℤ) // y root = 0},
        Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (y.val v)) *
          (V i * gaussianMomentCoefficient (jetKernelOneStepCovariance g.value (ξ i y.val)) σ)) =
      sign * ∑' i : I, V i * ∑' y, f i y := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    calc
      _ = ∑' y, (sign * V i) * f i y := by
        apply tsum_congr
        intro y
        simp only [gaussianMomentCoefficient, hmat, f, sign]
        ring
      _ = _ := by rw [tsum_mul_left, mul_assoc]
  apply congrArg (jetKernelOneStepDatumNormalization A * ·)
  rw [hweighted]
  apply congrArg (sign * ·)
  have hroute := foldedTaylor_tsum_centerProducts_eq_integral_imageSum D E w₀ z hz hj hguard
    G a w bJet cJet bPos cPos V hV
  refine hroute.trans ?_
  let L := {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
  let lhs (k : L) :=
    ∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
      ∑' i : I, V i * ∏ e,
        let p := G.imageRoute a k h e
        Complex.exp (referenceLatticeFourierPairing p (bPos i e - cPos i e)) *
          foldedTaylorSchwartzLine D E z hz hj hguard (w e) (bJet i e) (cJet i e) p
  let rhs (k : L) :=
    ∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
      let t := referenceWickAngularMomentum ∘ G.imageRoute a k h
      let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
      (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
        ∏ v, if mask v (b ∘ slot v) then
          (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0
  have hoffset (i : I) (e : Fin q) :
      bPos i e - cPos i e =
        ![(x i (black (σ e)) - x i (white e)).1, (x i (black (σ e)) - x i (white e)).2] := by
    funext t
    fin_cases t <;> rfl
  have hpoint : lhs = rhs := by
    funext k
    apply Finset.sum_congr rfl
    intro h _
    simp only [hoffset, V]
    have hbranch := foldedTaylorWickBranch_eq_symbols D E z hz hj (foldedTaylor_guard hguard)
      A root σ hc w α u d hd K hκ hρ hs hK pin mask hu k h
    simp only [mul_assoc] at hbranch ⊢
    exact hbranch
  convert congrArg (fun f : L → ℂ => ∫ k, f k) hpoint using 1 <;> congr!

end TiltedIsing.Impl.Reference.GMT17Printed
