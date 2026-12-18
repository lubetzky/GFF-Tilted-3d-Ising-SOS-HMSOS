-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickBranchSymbols
public import TiltedIsing.Impl.RG.CoefficientRgReferenceWickFiniteSpectra
import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import Mathlib.Tactic

/-! # Signed normalized Wick terms as products of incoming symbols -/

public section

open Classical MeasureTheory
open scoped BigOperators SchwartzMap

namespace TiltedIsing.Impl.RG

private theorem referenceWickPinnedWeight_summable
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (d : Fin r → ℕ) (K : Fin r → JetKernel p)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ v, (K v).FiniteAt κ ρ s) (pin : (v : Fin r) → Fin (d v + 2))
    (α : (v : Fin r) → Fin (d v + 2) → Fin 4) (mask : Fin r → Prop) :
    let X (v : Fin r) :=
      (Fin (d v + 2) → JetMultiIndex) × JetAnchoredPositionTupleAt (d v + 1) (pin v)
    Summable (fun i : (v : Fin r) → X v =>
      ‖∏ v, if mask v then
        (K v).value (d v + 2) (fun l => (α v l, (i v).1 l)) (i v).2.val else 0‖) := by
  intro X
  let F (v : Fin r) (i : X v) :=
    if mask v then (K v).value (d v + 2) (fun l => (α v l, i.1 l)) i.2.val else 0
  have hF (v : Fin r) : Summable (fun i => ‖F v i‖) := by
    by_cases hm : mask v
    · apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      refine ⟨fun m => ?_, Summable.of_finite⟩
      let E := jetAnchorShiftEquiv (d v + 1) (pin v)
      apply E.summable_iff.mp
      refine ((hK v).pinned_summable hκ hρ hs (d v) (fun l => (α v l, m l))).congr fun x => ?_
      simp only [F, ite_eq_left hm]
      change _ = ‖(K v).value (d v + 2) (fun l => (α v l, m l))
        (fun l => x.val l - x.val (pin v))‖
      simp only [sub_eq_add_neg, (K v).norm_translate]
    · simp [F, hm]
  simp only [norm_prod]
  exact (jetKernelOneStep_fintype_product_rows (fun v i => ‖F v i‖) (fun v => ∑' i, ‖F v i‖)
    (fun _ _ => norm_nonneg _) hF (fun _ => le_rfl)).1

/-- After writing each child word in its pinned coordinates, the
actual signed normalized Wick matching is the integral of the
product of the complete incoming symbols and the actual shell
spectra on each reciprocal branch. The same retained plane wave
and derivative labels occur in the lattice test and the outgoing
momentum, and the original determinant sign and symmetry factor
multiply the result (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.19 [`lem:all-order-reference-sampling`]). -/
theorem coefficientRgReferenceSignedWick_eq_symbolIntegral
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ) (hz : ‖z j‖ < 1)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel D.shell.p) {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (pin : (v : Fin r) → Fin (d v + 2))
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    (hu : JetPhysicalCarrier D.shell.p (jetEnlargedSamplingRadius D j) α u) :
    let a := A.wickCenterCharges σ D.shell.p w α u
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
            (sourceRGShellPairing D (criticalComplexShells D z true j)).value (ξ i y.val)) σ)) =
      jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          ∑ h : {v : Fin r // v ≠ G.root} → ReferenceShift × ReferenceShift,
            let t := referenceWickAngularMomentum ∘ G.imageRoute a k h
            let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
            (∏ e, criticalComplexShells D z true j (w e) (t e)) *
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
  let bPos (i : I) (e : Fin q) : Fin 2 → ℤ := ![(x i (black e)).1, (x i (black e)).2]
  let cPos (i : I) (e : Fin q) : Fin 2 → ℤ := ![(x i (white e)).1, (x i (white e)).2]
  let D' := referenceLatticeOriented D
  let hdet := coefficientRgReferenceOrientedDet_pos D
  let J := (Fin q → JetMultiIndex) × (Fin q → JetMultiIndex)
  let g (i : I) : J := (m i ∘ black, m i ∘ white)
  let f (l : J) (e : Fin q) (p : ReferenceSamplingPlane) :=
    ((coefficientRgComplexReferenceWickGraphLine D' hdet z (some (0 : Fin 1)) none j
      (referenceLatticeOrientedFlavor D (w e)) (l.1 (σ e)) (l.2 e) hz).propagator.spectrum
      (D'.cutoffConvention hdet)) p
  have hmain := coefficientRgComplexReferenceMatching_tsum_jets_eq_integral D z j hz A root σ w
    (fun i : I => m i ∘ black) (fun i : I => m i ∘ white) bPos cPos a V hV hc
  have hδ (i : I) (e : Fin q) :
      bPos i (σ e) - cPos i e =
        ![(x i (black (σ e)) - x i (white e)).1, (x i (black (σ e)) - x i (white e)).2] := by
    funext k
    fin_cases k <;> rfl
  apply congrArg (jetKernelOneStepDatumNormalization A * ·)
  let sign : ℂ := (Equiv.Perm.sign σ : ℤ)
  refine hmain.trans (congrArg (sign * ·) ?_)
  apply integral_congr_ae
  filter_upwards with k
  refine (G.tsum_routedLoopProduct_eq_imageSum a (fun i e => bPos i (σ e) - cPos i e)
    f g V hV k).trans ?_
  refine Finset.sum_congr ?_ ?_
  · ext h
    simp only [Finset.mem_univ]
  intro h _
  simp only [hδ, V]
  have hbranch := coefficientRgReferenceWickBranch_eq_symbols D z j hz A root σ hc w α u d hd K
    hκ hρ hs hK pin mask hu k h
  simp only [mul_assoc] at hbranch ⊢
  convert hbranch using 1 <;> congr!

end TiltedIsing.Impl.RG
