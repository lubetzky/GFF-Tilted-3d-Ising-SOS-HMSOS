-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedSignedIntegral
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedSpectrum
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickMatchedIntegral
import Mathlib.Tactic

/-! # Pinning a signed matching for the folded Taylor recursion -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Re-anchor a connected folded matching at its first retained slot.
The original Wick sign, datum normalization and all incoming jets
are retained in the ordinary-route integral on the closed plateau
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorWickMatching_pinnedSymbol_eq_integral
    (D : AdaptedInfraredCutoffData) (E₀ : InfraredShellData) (w₀ z : ℕ → ℝ)
    (hz : z 0 = 0) {j : ℕ} (hj : 1 ≤ j) (hguard : ∀ k ≤ j, |z k| ≤ 1 / 96)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + (n + 1)))
    (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4) (u : Fin (n + 1) → ℝ × ℝ)
    (d : Fin r → ℕ) (hd : ∀ v, (A.words v).length = d v + 2)
    (K : Fin r → JetKernel chartCellFermi)
    (mask : (v : Fin r) → (Fin (d v + 2) → Fin 4) → Prop)
    {κ ρ s c₁ cΓ : ℝ}
    (S : JetKernelTreeShellControl (printedFixedRatioFoldedLine E₀ w₀ z j 1)
      κ s c₁ cΓ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hK : ∀ v, (K v).FiniteAt κ ρ s)
    (hExact : ∀ v, (K v).ExactMomentumSupport (chartCellSamplingRadius E₀ j))
    (hu : JetPhysicalCarrier chartCellFermi (chartCellSamplingRadius E₀ j) α u) :
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let ret := Fin.natAdd (q + q)
    let pin := ret (0 : Fin (n + 1))
    let root := A.owner pin
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let a := A.wickCenterCharges σ chartCellFermi w α u
    let g := printedFixedRatioFoldedLine E₀ w₀ z j 1
    let M (v : Fin r) (c : Fin (A.words v).length → JetLeg) :=
      mask v (fun i => (c (Fin.cast (hd v).symm i)).1)
    jetKernelOneStepDatumNormalization A *
      (∑ m : Fin (q + q + (n + 1)) → JetMultiIndex,
        ∑' x : {x : Fin (q + q + (n + 1)) → ℤ × ℤ // x pin = 0},
          jetWickMatchingTerm A g.value (jetKernelOneStepMaskedInput A M K) σ
            (fun i => ((b i, m i), x.val i)) *
            (jetSymbolPhase α u (x.val ∘ ret) * jetWordMultiplier α (m ∘ ret) u)) =
      jetKernelOneStepDatumNormalization A * ((Equiv.Perm.sign σ : ℤ) *
        ∫ k : {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane,
          if (∑ i, infraredPhysicalMomenta chartCellFermi α u i) = 0 then
            let π := A.routedSlotsEquiv d hd
            let slot (v : Fin r) (i : Fin (d v + 2)) := π ⟨v, i⟩
            let t := referenceWickAngularMomentum ∘ G.routeMomenta a k
            let ℓ := Fin.append (Fin.append (t ∘ σ.symm) t) u
            (∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D z j (w e) (t e)) *
              ∏ v, if mask v (b ∘ slot v) then
                (K v).symbol (d v + 1) (b ∘ slot v) (ℓ ∘ slot v) else 0
          else 0) := by
  intro b ret pin root G a g M
  let pivot (v : Fin r) : Fin (A.words v).length := ⟨0, by rw [hd]; omega⟩
  let piv := A.vertexPivotsAt pivot pin
  have hpin : (A.words root).get (piv root) = pin := by
    change (A.words (A.owner pin)).get (Function.update pivot (A.owner pin) (A.wordSlot pin)
      (A.owner pin)) = pin
    rw [Function.update_self, A.get_wordSlot]
  let A₀ := Fin (q + q + (n + 1)) → JetMultiIndex
  let Y := {x : Fin r → ℤ × ℤ // x root = 0}
  let Z (v : Fin r) := {x : Fin (A.words v).length → ℤ × ℤ // x (piv v) = 0}
  let I := (v : Fin r) → Z v
  let E := (Equiv.subtypeEquivRight
    (fun x : Fin (q + q + (n + 1)) → ℤ × ℤ =>
      show x pin = 0 ↔ x ((A.words root).get (piv root)) = 0 by rw [hpin])).trans
    (A.vertexPositionEquiv piv root (ℤ × ℤ))
  let T (m : A₀) (x : {x : Fin (q + q + (n + 1)) → ℤ × ℤ // x pin = 0}) :=
    jetWickMatchingTerm A g.value (jetKernelOneStepMaskedInput A M K) σ
      (fun i => ((b i, m i), x.val i)) *
      (jetSymbolPhase α u (x.val ∘ ret) * jetWordMultiplier α (m ∘ ret) u)
  let J := A.routedPinnedJetsEquiv d hd piv
  let Y' := {x : Fin r → Fin 2 → ℤ // x root = 0}
  let Q : Y' ≃ Y := (Equiv.piCongrRight fun _ : Fin r => referenceIntPlaneEquiv).subtypeEquiv
    (fun y => by
      change y root = 0 ↔ referenceIntPlaneEquiv (y root) = 0
      rw [← show referenceIntPlaneEquiv (0 : Fin 2 → ℤ) = 0 from rfl,
        referenceIntPlaneEquiv.apply_eq_iff_eq])
  have hT (m : A₀) : Summable (fun y : Y × I => T m (E.symm y)) := by
    apply Summable.of_norm
    have h := coefficientRgReferenceWickMatching_pinnedSummable_of_shellControl
      A piv root (fun v => by rw [hd]; omega) M K S hκ hρ hK (fun i => (b i, m i)) σ
    have hphase (x : Fin (n + 1) → ℤ × ℤ) : ‖jetSymbolPhase α u x‖ = 1 := by
      simp [jetSymbolPhase, Complex.norm_exp]
    refine (h.mul_right ‖jetWordMultiplier α (m ∘ ret) u‖).congr fun y => ?_
    dsimp only [T]
    rw [norm_mul, norm_mul, hphase, one_mul]
    rfl
  let U (mi : A₀ × I) (y : Y) := T mi.1 (E.symm (y, mi.2))
  have hU (m : A₀) : Summable (fun iy : I × Y => U (m, iy.1) iy.2) :=
    (hT m).comp_injective (Equiv.prodComm I Y).injective
  have hsum :
      (∑ m, ∑' x, T m x) = ∑' i, ∑' y : Y', U (J.symm i) (Q y) := by
    calc
      _ = ∑ m, ∑' iy : I × Y, U (m, iy.1) iy.2 := by
        apply Finset.sum_congr rfl
        intro m _
        exact (E.symm.tsum_eq (T m)).symm.trans
          ((Equiv.prodComm I Y).tsum_eq (fun y => T m (E.symm y))).symm
      _ = ∑' mi : A₀ × I, ∑' y : Y, U mi y := by
        have hJ : Summable (fun mi : A₀ × I => ∑' y : Y, U mi y) :=
          (summable_prod_of_nonneg (fun mi : A₀ × I =>
            norm_nonneg (∑' y : Y, U mi y))).mpr
              ⟨fun m => ((hU m).prod).norm, Summable.of_finite⟩ |>.of_norm
        calc
          _ = ∑ m : A₀, ∑' i : I, ∑' y : Y, U (m, i) y := by
            exact Finset.sum_congr rfl fun m _ => (hU m).tsum_prod
          _ = _ := by rw [hJ.tsum_prod, tsum_fintype]
      _ = _ := by
        rw [← J.symm.tsum_eq (fun mi => ∑' y : Y, U mi y)]
        apply tsum_congr
        intro i
        exact (Q.tsum_eq (U (J.symm i))).symm
  change jetKernelOneStepDatumNormalization A * (∑ m, ∑' x, T m x) = _
  rw [hsum]
  have hmatch := foldedTaylorSignedWick_eq_symbolIntegral D E₀ w₀ z hz hj hguard
    A root σ hc w α u d hd K hκ.le hρ S.scale_pos hK (fun v => Fin.cast (hd v) (piv v)) mask hu
  have hroute := foldedTaylorWickSymbolImageSum_eq_of_exactSupport D E₀ z hz hj
    (foldedTaylor_guard hguard) A root σ hc w α u d hd K hExact mask hu
  refine (congrArg (jetKernelOneStepDatumNormalization A * ·) ?_).trans (hmatch.trans ?_)
  swap
  · apply congrArg (fun c : ℂ => jetKernelOneStepDatumNormalization A *
      ((Equiv.Perm.sign σ : ℤ) * c))
    exact integral_congr_ae (ae_of_all _ hroute)
  apply tsum_congr
  intro i
  apply tsum_congr
  intro y
  -- Reassembly of the retained and contracted position arguments.
  let m := (J.symm i).1
  let inner := (J.symm i).2
  let y' : Y × I := (Q y, inner)
  let x' := ((A.vertexPositionEquiv piv root (ℤ × ℤ)).symm y').val
  let x₀ (l : Fin (q + q + (n + 1))) := (inner (A.owner l)).val (A.wordSlot l)
  have hphase := coefficientRgReferenceWickPinnedProduct_eq_centerPhase A piv root M K σ w α u m y'
  have hslot (v : Fin r) (i : Fin (A.words v).length) :
      A.routedSlotsEquiv d hd ⟨v, Fin.cast (hd v) i⟩ = (A.words v).get i := by
    simp [GaussianOccurrenceFamily.routedSlotsEquiv, GaussianOccurrenceFamily.wordSlotsEquiv]
  have hslotInv (l : Fin (q + q + (n + 1))) :
      (A.routedSlotsEquiv d hd).symm l = ⟨A.owner l, Fin.cast (hd (A.owner l)) (A.wordSlot l)⟩ := by
    apply (A.routedSlotsEquiv d hd).injective
    rw [Equiv.apply_symm_apply, hslot, A.get_wordSlot]
  have hX (l : Fin (q + q + (n + 1))) :
      x₀ l = (i ((A.routedSlotsEquiv d hd).symm l).1).2.val ((A.routedSlotsEquiv d hd).symm l).2 := by
    rw [hslotInv]
    rfl
  have hY (l : Fin (q + q + (n + 1))) :
      x' l = ((x₀ l).1 + y.val (A.owner l) 0, (x₀ l).2 + y.val (A.owner l) 1) := rfl
  have hW :
      jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A M K)
        (fun l => ((b l, m l), x₀ l)) =
      ∏ v, if mask v (fun l => b (A.routedSlotsEquiv d hd ⟨v, l⟩)) then
        (K v).value (d v + 2) (fun l => (b (A.routedSlotsEquiv d hd ⟨v, l⟩), (i v).1 l))
          (i v).2.val else 0 := by
    unfold jetKernelOneStepInputProduct
    apply Finset.prod_congr rfl
    intro v _
    unfold jetKernelOneStepMaskedInput M
    have hcast (ℓ : Fin (d v + 2)) :
        Fin.cast (hd v) (Fin.cast (hd v).symm ℓ) = ℓ := by simp
    have hι (l : Fin (A.words v).length) :
        (A.routedSlotsEquiv d hd).symm ((A.words v).get l) = ⟨v, Fin.cast (hd v) l⟩ := by
      rw [← hslot v l, Equiv.symm_apply_apply]
    have hm (l : Fin (A.words v).length) :
        m ((A.words v).get l) = (i v).1 (Fin.cast (hd v) l) := by
      change (i ((A.routedSlotsEquiv d hd).symm ((A.words v).get l)).1).1
        ((A.routedSlotsEquiv d hd).symm ((A.words v).get l)).2 = _
      rw [hι]
    have hx (l : Fin (A.words v).length) :
        x₀ ((A.words v).get l) = (i v).2.val (Fin.cast (hd v) l) := by rw [hX, hι]
    have he : (fun ℓ => b ((A.words v).get (Fin.cast (hd v).symm ℓ))) =
        fun ℓ => b (A.routedSlotsEquiv d hd ⟨v, ℓ⟩) := by
      funext ℓ
      rw [← hslot, hcast]
    rw [he]
    split_ifs
    · rw [referenceWickValue_cast (K v) (hd v).symm]
      congr 1
      · funext l
        change (b ((A.words v).get (Fin.cast (hd v).symm l)),
          m ((A.words v).get (Fin.cast (hd v).symm l))) = _
        rw [hm, hcast]
        exact Prod.ext (congrFun he l) rfl
      · funext l
        change x₀ ((A.words v).get (Fin.cast (hd v).symm l)) = _
        rw [hx, hcast]
    · rfl
  -- Restore the literal covariance and the retained multipliers at the same sites.
  change U (J.symm i) (Q y) = _
  dsimp only [U, T, jetWickMatchingTerm]
  simp only [ite_eq_left hc]
  have hph : jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A M K)
      (fun l => ((b l, m l), x' l)) * jetSymbolPhase α u (x' ∘ ret) =
      Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (y.val v)) *
        (jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A M K)
          (fun l => ((b l, m l), x₀ l)) * jetSymbolPhase α u (x₀ ∘ ret)) := hphase
  let xk (l : Fin (q + q)) :=
    ((b (Fin.castAdd (n + 1) l), m (Fin.castAdd (n + 1) l)), x' (Fin.castAdd (n + 1) l))
  let kB (e : Fin q) := Fin.castAdd (n + 1) (Fin.castAdd q e)
  let kW (e : Fin q) := Fin.castAdd (n + 1) (Fin.natAdd q e)
  let atY (l : Fin (q + q + (n + 1))) : ℤ × ℤ :=
    (y.val (A.owner l) 0 + (x₀ l).1, y.val (A.owner l) 1 + (x₀ l).2)
  let ξ : Fin (q + q) → JetLeg × (ℤ × ℤ) := Fin.append
    (fun e => ((jetBlackLabel (w (σ.symm e)), m (kB e)), atY (kB e)))
    (fun e => ((jetWhiteLabel (w e), m (kW e)), atY (kW e)))
  have hξ : xk = ξ := by
    funext l
    refine Fin.addCases (fun e => ?_) (fun e => ?_) l
    · simp only [xk, ξ, kB, b, Fin.append_left, Function.comp_apply, hY, atY]
      exact Prod.ext rfl (Prod.ext (add_comm _ _) (add_comm _ _))
    · simp only [xk, ξ, kW, b, Fin.append_left, Fin.append_right, Function.comp_apply, hY, atY]
      exact Prod.ext rfl (Prod.ext (add_comm _ _) (add_comm _ _))
  let C := gaussianMomentCoefficient (jetKernelOneStepCovariance g.value xk) σ
  let P (x : Fin (q + q + (n + 1)) → ℤ × ℤ) := jetSymbolPhase α u (x ∘ ret)
  let M₀ := jetWordMultiplier α (m ∘ ret) u
  let W (x : Fin (q + q + (n + 1)) → ℤ × ℤ) :=
    jetKernelOneStepInputProduct A (jetKernelOneStepMaskedInput A M K) (fun l => ((b l, m l), x l))
  let χ := Complex.exp (∑ v, referenceLatticeFourierPairing (a v) (y.val v))
  have he₀ := funext hX
  have hC : gaussianMomentCoefficient (jetKernelOneStepCovariance g.value ξ) σ = C :=
    congrArg (fun x => gaussianMomentCoefficient (jetKernelOneStepCovariance g.value x) σ) hξ.symm
  have hstep :
      W x' * C * (P x' * M₀) = χ * (W x₀ * (P x₀ * M₀) * C) := by
    calc
      _ = (W x' * P x') * (C * M₀) := by ring
      _ = _ := by
        rw [show W x' * P x' = χ * (W x₀ * P x₀) from hph]
        ring
  refine hstep.trans ?_
  rw [show W x₀ = _ from hW, ← hC]
  dsimp only [P, M₀, ret, m, ξ, atY, kB, kW]
  simp only [he₀]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
