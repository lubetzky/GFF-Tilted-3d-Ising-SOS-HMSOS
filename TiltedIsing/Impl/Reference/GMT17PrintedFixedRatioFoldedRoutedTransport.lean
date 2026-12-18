-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedJacobian
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedWickUnits
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickJacobian
import all TiltedIsing.Impl.RG.CoefficientRgReferenceWickAliasConservation
import Mathlib.Tactic

/-! # Transport of a complete routed contraction on an eligible resize -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The line factor for the folded Taylor representation of the physical
covariance, with its white-site phase, chirality and cell factor. -/
@[expose] noncomputable def foldedTaylorPhysicalLineFactor
    (D : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) : ℂ :=
  Complex.exp (((-GMT17Native.chartCellMomentum q).1 : ℝ) * Complex.I) / 2 *
    ((if w = 0 then Complex.I else -Complex.I) * ((3 * D.shell.dStar.val / Real.pi : ℝ) : ℂ))

private theorem foldedTaylorPhysicalLineFactor_ne_zero
    (D : AdaptedInfraredCutoffData) (w : Fin 2) (q : ℝ × ℝ) :
    foldedTaylorPhysicalLineFactor D w q ≠ 0 := by
  unfold foldedTaylorPhysicalLineFactor
  exact mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) (by norm_num))
    (mul_ne_zero (by split_ifs <;> simp [Complex.I_ne_zero])
      (Complex.ofReal_ne_zero.mpr (div_pos (mul_pos (by norm_num) D.shell.dStar.property) Real.pi_pos).ne'))

/-- The center charges move with the original retained occurrence
momenta when the vertex words have zero Fermi charge in both charts. -/
theorem foldedTaylorWickCenterCharges_eq_of_fermiNeutral
    (D : AdaptedInfraredCutoffData) {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2)
    (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ) :
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let c (v : Fin r) (i : Fin (A.words v).length) := (b ((A.words v).get i), JetMultiIndex.zero)
    (∀ v, jetWordMomentum GMT17Native.chartCellFermi (c v) = 0) →
    (∀ v, jetWordMomentum D.shell.p (c v) = 0) →
    A.wickCenterCharges σ D.shell.p w α (foldedCellToPhysicalMomentum D ∘ u) =
      foldedCellToPhysicalFrequency D ∘ A.wickCenterCharges σ GMT17Native.chartCellFermi w α u := by
  intro b c hCell hPhysical
  funext v
  apply referenceWickAngularMomentum_injective
  rw [Function.comp_apply, foldedCellToPhysicalFrequency_angular]
  simp only [GaussianOccurrenceFamily.wickCenterCharges, referenceWickAngularMomentum_center]
  change (jetWordMomentum D.shell.p (c v) +
      ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then
        jetLabelSign (α i) • foldedCellToPhysicalMomentum D (u i) else 0) = _
  change _ = foldedCellToPhysicalMomentum D
    (jetWordMomentum GMT17Native.chartCellFermi (c v) +
      ∑ i, if A.owner (Fin.natAdd (q + q) i) = v then jetLabelSign (α i) • u i else 0)
  simp only [hCell v, hPhysical v, zero_add, map_sum, apply_ite, map_zero, map_smul]

/-- Transport one ordinary routed Wick matching on the eligible physical
resize. Matching the child factors at the actual incoming occurrences
gives the transformed integral with the retained field factors and one
Jacobian. The child transport is used only where the line product is
nonzero. The same matching and retained word are used throughout
(Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem foldedTaylorRoutedIntegral_eq_of_childTransport
    (D : AdaptedInfraredCutoffData) (s : {x : ℝ // 0 < x})
    (hs : s.val ≤ (physicalNativeShellChart D).shell.dStar.val) (z : ℕ → ℝ) (j : ℕ)
    {r q n : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (root : Fin r) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (w : Fin q → Fin 2) (α : Fin n → Fin 4) (u : Fin n → ℝ × ℝ)
    (a : Fin r → ReferenceSamplingPlane)
    (C P : Fin r → (Fin q → ReferenceSamplingPlane) → ℂ) :
    let D' := criticalResizeCutoff (physicalNativeShellChart D) s hs
    let R := foldedCellToPhysicalFrequency D'
    let J := |R.toLinearEquiv.toLinearMap.det|⁻¹
    let line := foldedTaylorPhysicalLineFactor D'
    let d := criticalHalfCutoff D'
    let g := criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff D' 0) true)
      z (criticalCumulativeNormalization z) true j
    let G := diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc
    let L := {e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane
    let b := Fin.append (Fin.append (jetBlackLabel ∘ w ∘ σ.symm) (jetWhiteLabel ∘ w)) α
    let t (p : Fin q → ReferenceSamplingPlane) := referenceWickAngularMomentum ∘ p
    let ℓ (p : Fin q → ReferenceSamplingPlane) :=
      Fin.append (Fin.append (t p ∘ σ.symm) (t p)) u
    let Fast (p : Fin q → ReferenceSamplingPlane) :=
      ∏ e, g (w e) (referenceWickAngularMomentum (p e))
    let Folded (p : Fin q → ReferenceSamplingPlane) :=
      ∏ e, printedFixedRatioFoldedCausalTaylorMultiplier D' z j (w e) (t p e)
    (∀ (k : L) (v : Fin r),
      let p := G.routeMomenta a k
      Fast (R ∘ p) ≠ 0 →
      C v p =
        ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J line (b ((A.words v).get i)) (ℓ p ((A.words v).get i))) *
          P v (R ∘ p)) →
    (∫ k : L, let p := G.routeMomenta a k; Folded p * ∏ v, C v p) =
      ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J line (α i) (u i)) *
        ∫ k : L, let p := G.routeMomenta (R ∘ a) k; Fast p * ∏ v, P v p := by
  intro D' R J line d g G L b t ℓ Fast Folded hChild
  let Ret : ℂ := (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J line (α i) (u i)
  let F (k : L) := let p := G.routeMomenta a k; Folded p * ∏ v, C v p
  let B (k : L) := let p := G.routeMomenta (R ∘ a) k; Fast p * ∏ v, P v p
  have hJ : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (inv_ne_zero (abs_ne_zero.mpr R.toLinearEquiv.isUnit_det'.ne_zero))
  have hFold (p : Fin q → ReferenceSamplingPlane) :
      Folded p = (∏ e, line (w e) (t p e)) * Fast (R ∘ p) := by
    unfold Folded Fast
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro e _
    rw [show referenceWickAngularMomentum ((R ∘ p) e) =
      foldedCellToPhysicalMomentum D' (t p e) from foldedCellToPhysicalFrequency_angular D' (p e)]
    simpa only [line, foldedTaylorPhysicalLineFactor, mul_assoc] using
      foldedTaylorMultiplier_eq_physicalResize D s hs z j (w e) (t p e)
  have hpoint (k : L) : (J : ℂ) ^ Fintype.card {e : Fin q // e ∉ Set.range G.parentLine} * F k =
      Ret * B (R ∘ k) := by
    let p := G.routeMomenta a k
    have hr := G.routeMomenta_map R.toLinearEquiv.toAddEquiv.toAddMonoidHom a k
    change G.routeMomenta (R ∘ a) (R ∘ k) = R ∘ p at hr
    dsimp only [F, B]
    rw [hr, hFold]
    by_cases hFast : Fast (R ∘ p) = 0
    · have hzero : Fast (R ∘ G.routeMomenta a k) = 0 := hFast
      simp only [hzero, hFast, mul_zero, zero_mul]
    · have hC (v : Fin r) :
          C v p = ((J : ℂ) * ∏ i, foldedTaylorWickLegFactor J line (b ((A.words v).get i))
            (ℓ p ((A.words v).get i))) * P v (R ∘ p) :=
        hChild k v hFast
      have hprod : (∏ v, C v p) =
          (∏ v, (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J line (b ((A.words v).get i))
            (ℓ p ((A.words v).get i))) * ∏ v, P v (R ∘ p) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl (fun v _ => hC v)
      rw [hprod]
      have h := foldedTaylorWickLegFactor_prod A root σ hc w α u (t p) (J : ℂ) hJ line
        (fun e => foldedTaylorPhysicalLineFactor_ne_zero D' (w e) (t p e))
      dsimp only at h
      have h' : (J : ℂ) ^ Fintype.card {e : Fin q // e ∉ Set.range G.parentLine} *
          (∏ e, line (w e) (t p e)) *
            (∏ v, (J : ℂ) * ∏ i, foldedTaylorWickLegFactor J line (b ((A.words v).get i))
              (ℓ p ((A.words v).get i))) = Ret := by
        convert h using 1 <;> congr!
      rw [← h']
      ring
  have hi : (∫ k : L, (J : ℂ) ^ Fintype.card {e : Fin q // e ∉ Set.range G.parentLine} * F k) =
      ∫ k : L, Ret * B (R ∘ k) :=
    integral_congr_ae (ae_of_all _ hpoint)
  rw [integral_const_mul, integral_const_mul, referenceLoop_integral_comp R B, Complex.real_smul,
    Complex.ofReal_pow] at hi
  exact (mul_left_cancel₀ (pow_ne_zero _ hJ)) (hi.trans (by ring))

end TiltedIsing.Impl.Reference.GMT17Printed
