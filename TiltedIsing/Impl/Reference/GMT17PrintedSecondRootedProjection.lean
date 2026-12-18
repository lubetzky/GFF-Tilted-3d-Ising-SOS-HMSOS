-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJetIdentities
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondRemainderContraction
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareReadout
import TiltedIsing.Impl.Reference.GMT17NativeHorizontalReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedTopBareCarry
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import TiltedIsing.Impl.Reference.GMT17PrintedTopNativeReadouts
import Mathlib.Tactic

/-! # Summing the two local projections in the rooted child coordinates

The original Fermi phases remain in the coefficient even when localization
moves fields. These identities implement the diagonal part of (6.10) and
the quartic projection (6.11), p. 48, followed by the field rescaling.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Both spatial projections can be summed on the actual incoming
bare-plus-fast point interaction at one common radius. -/
theorem secondIncomingPoint_readoutsSummable :
    ∃ r > 0, ∀ a : ℝ, |bareCoordinate a| ≤ r →
      PlaneReadoutsSummable (secondIncomingPoint a) := by
  obtain ⟨r, hr, H⟩ := planeFastContribution_top_readoutsSummable
  refine ⟨r, hr, fun a ha => ⟨?_, ?_⟩⟩
  · refine ((planeReadoutsSummable_bare a).1.add (H a ha).1).congr fun x => ?_
    unfold planeQuarticTerm
    change _ + _ = _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [secondIncomingPoint, Pi.add_apply]
    ring
  · intro γ
    have hq : planeRootedQuadratic (secondIncomingPoint a) γ =
        planeRootedQuadratic (planeFastContribution 0 (planeBare a)) γ := by
      funext r
      simp only [planeRootedQuadratic, secondIncomingPoint, Pi.add_apply, planeBare, zero_add]
    have hs (b : Position → ℤ) : planeSineTerm (secondIncomingPoint a) γ b =
        planeSineTerm (planeFastContribution 0 (planeBare a)) γ b := by
      funext r
      unfold planeSineTerm
      rw [congrFun hq r]
    simpa only [hq, hs] using (H a ha).2 γ

private noncomputable def rootedDiagonalWeight (K : PlaneKernel) (γ : Fin 4)
    (y : Position) : ℂ :=
  fermiPhase γ y * K 0 ![(0, γ), (y, γ)]

private theorem rootedDiagonalWord_swap (γ : Fin 4) (y : Position) :
    ![((0 : Position), γ), (y, γ)] ∘ Equiv.swap (0 : Fin 2) 1 = ![(y, γ), (0, γ)] := by
  funext i
  fin_cases i <;> simp

private theorem rootedDiagonalWeight_neg {K : PlaneKernel}
    (hT : PlaneTranslationInvariant K) (hA : PlaneAlternating K) (γ : Fin 4) (y : Position) :
    rootedDiagonalWeight K γ (-y) = -rootedDiagonalWeight K γ y := by
  have ht : (fun i : Fin 2 =>
      ((![(y, γ), ((0 : Position), γ)] i).1 + -y,
        (![(y, γ), ((0 : Position), γ)] i).2)) = ![((0 : Position), γ), (-y, γ)] := by
    funext i
    fin_cases i <;> simp
  have hk := hT 0 ![(y, γ), (0, γ)] (-y)
  rw [ht, ← rootedDiagonalWord_swap] at hk
  rw [hA, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)] at hk
  have hφ := fermiPhase_neg_position γ y
  simp only [rootedDiagonalWeight, hφ, hk]
  push_cast
  ring

private theorem rootedDiagonalWeight_summable {K : PlaneKernel}
    (hK : PlaneReadoutsSummable K) (γ : Fin 4) :
    Summable (rootedDiagonalWeight K γ) := by
  apply Summable.of_norm
  have h : Summable (fun y : Position => ‖planeRootedQuadratic K γ (-y)‖) :=
    ((Equiv.neg Position).summable_iff.mpr (hK.2 γ).1.norm)
  refine h.congr (fun y => ?_)
  simp [rootedDiagonalWeight, planeRootedQuadratic, norm_fermiPhase_eq_one]

private theorem rootedDiagonalWeight_tsum_zero {K : PlaneKernel}
    (hT : PlaneTranslationInvariant K) (hA : PlaneAlternating K) (γ : Fin 4) :
    (∑' y, rootedDiagonalWeight K γ y) = 0 := by
  let f := rootedDiagonalWeight K γ
  have he : (∑' y, f y) = -(∑' y, f y) := by
    calc
      _ = ∑' y, f (-y) := ((Equiv.neg Position).tsum_eq f).symm
      _ = ∑' y, -f y := tsum_congr (rootedDiagonalWeight_neg hT hA γ)
      _ = _ := tsum_neg
  exact add_self_eq_zero.mp (by linear_combination he)

private theorem rootedDiagonalMoment_hasSum {K : PlaneKernel}
    (γ : Fin 4) (b : Position →+ ℤ)
    (h : Summable (planeSineTerm K γ b)) :
    HasSum (fun y : Position => rootedDiagonalWeight K γ y * (b y : ℂ))
      (Complex.I * ∑' y, planeSineTerm K γ b y) := by
  have hs := ((Equiv.neg Position).hasSum_iff.mpr (h.hasSum.mul_left Complex.I))
  refine hs.congr_fun fun y => ?_
  symm
  change Complex.I * planeSineTerm K γ b (-y) =
    rootedDiagonalWeight K γ y * (b y : ℂ)
  simp only [planeSineTerm, planeRootedQuadratic, rootedDiagonalWeight, map_neg,
    Int.cast_neg, neg_neg, fermiPhase_neg_position]
  calc
    _ = (-Complex.I ^ 2) * (fermiPhase γ y * K 0 ![(0, γ), (y, γ)] * (b y : ℂ)) := by ring
    _ = _ := by simp [Complex.I_sq]

private theorem rootedDiagonalJet_apply (γ : Fin 4) (x y : Position) :
    planeFieldJet 0 y γ (x, γ) =
      (if x = 0 then (1 : ℂ) else 0) +
        (y.1 : ℂ) * (planeDifferenceWeight e₁ x / 2) +
        (y.2 : ℂ) * (planeDifferenceWeight e₂ x / 2) := by
  simp only [planeFieldJet, planeFieldGradient, planeFieldDifference, planeFieldAt,
    sub_zero, zero_add, zero_sub, Finsupp.add_apply, Finsupp.sub_apply,
    Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Prod.mk.injEq, and_true,
    planeDifferenceWeight]
  simp only [@eq_comm _ (0 : Position) x, @eq_comm _ e₁ x, @eq_comm _ (-e₁) x,
    @eq_comm _ e₂ x, @eq_comm _ (-e₂) x]
  ring

/-- Summing the phase-restored anchored quadratic Taylor polynomial in
(6.10), p. 48, gives the native kinetic stencil on every diagonal point
coefficient. The constant term cancels by antisymmetry. The sign of each
symmetric difference uses the displacement in (6.17), p. 49. -/
theorem rootedDiagonalJet_hasSum_kineticKernel {K : PlaneKernel}
    (hT : PlaneTranslationInvariant K) (hA : PlaneAlternating K)
    (hK : PlaneReadoutsSummable K) (γ : Fin 4) (x : Position) :
    HasSum (fun y : Position =>
      (fermiPhase γ y * K 0 ![(0, γ), (y, γ)]) * planeFieldJet 0 y γ (x, γ))
      (fermiPhase γ x * planeKineticKernel K ![(0, γ), (x, γ)]) := by
  let f := rootedDiagonalWeight K γ
  have hs : Summable f := rootedDiagonalWeight_summable hK γ
  have h₀ := hs.hasSum.mul_right (if x = 0 then (1 : ℂ) else 0)
  rw [rootedDiagonalWeight_tsum_zero hT hA γ, zero_mul] at h₀
  have h₁ := HasSum.mul_right
    (planeDifferenceWeight e₁ x / 2)
    (rootedDiagonalMoment_hasSum γ (AddMonoidHom.fst ℤ ℤ) (hK.2 γ).2.1)
  have h₂ := HasSum.mul_right
    (planeDifferenceWeight e₂ x / 2)
    (rootedDiagonalMoment_hasSum γ (AddMonoidHom.snd ℤ ℤ) (hK.2 γ).2.2)
  have h := (h₀.add h₁).add h₂
  convert h using 1
  · funext y
    rw [rootedDiagonalJet_apply]
    change f y * _ = f y * _ + f y * _ * _ + f y * _ * _
    rw [show (AddMonoidHom.fst ℤ ℤ) y = y.1 from rfl,
      show (AddMonoidHom.snd ℤ ℤ) y = y.2 from rfl]
    ring
  · change fermiPhase γ x * planeKineticKernel K ![(0, γ), (x, γ)] = _
    have hφ₀ : fermiPhase γ (0 : Position) = 1 := by simp [fermiPhase, positionCharacter]
    simp only [planeKineticKernel, Matrix.cons_val_zero, Matrix.cons_val_one, ite_true, sub_zero,
      hφ₀, one_mul, zero_add]
    have hφ : fermiPhase γ x ≠ 0 := Complex.exp_ne_zero _
    change fermiPhase γ x * ((Complex.I / 2) *
      (planeKineticA K γ * planeDifferenceWeight e₁ x +
        planeKineticB K γ * planeDifferenceWeight e₂ x) / fermiPhase γ x) =
      Complex.I * planeKineticA K γ * (planeDifferenceWeight e₁ x / 2) +
        Complex.I * planeKineticB K γ * (planeDifferenceWeight e₂ x / 2)
    field_simp [hφ]

/-- The complete normalized diagonal child remainder of (6.10) and
(6.46), pp. 48 and 53, gives the prepared native point coefficient.
The phase at the retained location is restored on the point side. -/
theorem rootedDiagonalRemainder_hasSum_prepared {K : PlaneKernel}
    (hT : PlaneTranslationInvariant K) (hA : PlaneAlternating K)
    (hK : PlaneReadoutsSummable K) {z : ℝ} (hz : (z : ℂ) = planeRatio K)
    (γ : Fin 4) (x : Position) :
    HasSum (fun y : Position =>
      rescaleEven z 0 * ((fermiPhase γ y * K 0 ![(0, γ), (y, γ)]) *
        planeFieldQuadraticRemainder 0 y γ (x, γ)))
      (fermiPhase γ x * planePrepared K 0 ![(0, γ), (x, γ)]) := by
  let f := rootedDiagonalWeight K γ
  have hOrigin : HasSum (fun y : Position => f y * planeFieldAt (y, γ) (x, γ)) (f x) := by
    have h : HasSum (fun y : Position => f y * planeFieldAt (y, γ) (x, γ))
        (f x * planeFieldAt (x, γ) (x, γ)) :=
      hasSum_single x (fun y hy => by simp [planeFieldAt, hy])
    simpa only [planeFieldAt, Finsupp.single_eq_same, mul_one] using h
  have h := HasSum.mul_left (rescaleEven z 0)
    (hOrigin.sub (rootedDiagonalJet_hasSum_kineticKernel hT hA hK γ x))
  convert h using 1
  · funext y
    simp only [planeFieldQuadraticRemainder, Finsupp.sub_apply, mul_sub, Pi.sub_apply, f,
      rootedDiagonalWeight]
  · rw [rescaleEven, zero_add, pow_one, Complex.ofReal_add, Complex.ofReal_one, hz]
    simp only [f, rootedDiagonalWeight, planePrepared]
    ring

private theorem alternatingColorWord_eq_zero_of_not_injective
    (F : (Fin 4 → Fin 4) → ℂ)
    (hF : ∀ c (σ : Equiv.Perm (Fin 4)), F (c ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F c)
    {c : Fin 4 → Fin 4} (hc : ¬ Function.Injective c) : F c = 0 := by
  obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hc
  have hh : c ∘ Equiv.swap i j = c := by
    funext k
    by_cases hki : k = i
    · subst k
      simp [he]
    by_cases hkj : k = j
    · subst k
      simp [he]
    exact congrArg c (Equiv.swap_apply_of_ne_of_ne hki hkj)
  have hf := hF c (Equiv.swap i j)
  rw [hh, Equiv.Perm.sign_swap hij] at hf
  push_cast at hf
  simpa only [neg_one_mul] using (add_self_eq_zero.mp (by linear_combination hf) : F c = 0)

/-- The collapsed quartic acts as the normalized onsite endpoint inside
any alternating parent functional. Summing the ordered colors includes
the repeated-color words, which vanish by a signed transposition. -/
theorem rootedCollapsedQuartic_hasSum_of_alternating {K : PlaneKernel}
    (hK : PlaneReadoutsSummable K) {w z : ℝ} (hz : (z : ℂ) = planeRatio K)
    (hw : (w : ℂ) = planeNormalizedQuartic K) (F : (Fin 4 → Fin 4) → ℂ)
    (hF : ∀ c (σ : Equiv.Perm (Fin 4)), F (c ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℂ) * F c) :
    HasSum (fun x : Position × Position × Position =>
      (rescaleEven z 1 * ∑ c : Fin 4 → Fin 4,
        let u (i : Fin 4) := (![0, x.1, x.2.1, x.2.2] i, c i)
        K 1 u * (∏ i, fermiPhase (u i).2 (u i).1) * F c))
      ((w : ℂ) * F id) := by
  classical
  let E : Equiv.Perm (Fin 4) ≃ {c : Fin 4 → Fin 4 // Function.Injective c} :=
    ⟨fun σ => ⟨σ, σ.injective⟩, fun c => Equiv.ofBijective c.val c.property.bijective_of_finite,
      fun σ => Equiv.ext fun _ => rfl, fun c => Subtype.ext rfl⟩
  have hsum (x : Position × Position × Position) :
      (∑ c : Fin 4 → Fin 4,
        let u (i : Fin 4) := (![0, x.1, x.2.1, x.2.2] i, c i)
        K 1 u * (∏ i, fermiPhase (u i).2 (u i).1) * F c) = planeQuarticTerm K x * F id := by
    let g (c : Fin 4 → Fin 4) :=
      let u (i : Fin 4) := (![0, x.1, x.2.1, x.2.2] i, c i)
      K 1 u * (∏ i, fermiPhase (u i).2 (u i).1) * F c
    have hg : (∑ c, g c) =
        ∑ c : {c : Fin 4 → Fin 4 // Function.Injective c}, g c.val := by
      let S := (Finset.univ : Finset (Fin 4 → Fin 4)).filter Function.Injective
      calc
        _ = ∑ c ∈ S, g c := (Finset.sum_subset (Finset.subset_univ S) fun c _ hc => by
          have hn : ¬ Function.Injective c := by simpa [S] using hc
          simp only [g, alternatingColorWord_eq_zero_of_not_injective F hF hn, mul_zero]).symm
        _ = _ := Finset.sum_subtype S (fun c => by simp [S]) g
    rw [show (∑ c, g c) = _ from hg, ← Fintype.sum_equiv E (fun σ => g σ) (fun c => g c.val)
      (fun _ => rfl), planeQuarticTerm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have h := hF id σ
    simp only [Function.id_comp] at h
    unfold g
    rw [h, show (fun i : Fin 4 => (![0, x.1, x.2.1, x.2.2] i, σ i)) =
      localizedQuarticWord x.1 x.2.1 x.2.2 σ from rfl]
    ring
  have hnormal : rescaleEven z 1 * planeEll K = (w : ℂ) := by
    rw [hw, planeNormalizedQuartic, rescaleEven, Complex.ofReal_add, Complex.ofReal_one, hz]
    ring
  have hs := (hK.1.hasSum.mul_left (rescaleEven z 1)).mul_right (F id)
  rw [show (∑' x, planeQuarticTerm K x) = planeEll K from rfl, hnormal] at hs
  exact hs.congr_fun fun x => by rw [hsum, mul_assoc]

private theorem collapsedQuartic_symbol (x : Position × Position × Position)
    (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → Fin 4)
    (k : Fin 4 → Momentum) :
    wordSymbol (fun i => planeFieldAt
      (((localizedQuarticWord x.1 x.2.1 x.2.2 σ) 0).1,
        ((localizedQuarticWord x.1 x.2.1 x.2.2 σ) i).2)) c k =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * localQuarticSymbol 1 c k := by
  let M := Matrix.of fun i t : Fin 4 => if c t = i then (1 : ℂ) else 0
  have he : (Matrix.of fun i t => fieldSymbol (c t) (k t) (planeFieldAt
      (((localizedQuarticWord x.1 x.2.1 x.2.2 σ) 0).1,
        ((localizedQuarticWord x.1 x.2.1 x.2.2 σ) i).2))) = M.submatrix σ id := by
    ext i t
    simp [M, localizedQuarticWord, fieldSymbol_at, positionCharacter, eq_comm]
  rw [wordSymbol, he, Matrix.det_permute]
  simp [M, localQuarticSymbol]

/-- The rooted collapse of (6.11), p. 48, summed with the signed
color assignments and field rescaling, gives the exact onsite local
quartic of (6.47), p. 53. The projection still uses the original
positions in its phase factor. -/
theorem rootedCollapsedQuartic_hasSum_localQuartic {K : PlaneKernel}
    (hK : PlaneReadoutsSummable K) {w z : ℝ} (hz : (z : ℂ) = planeRatio K)
    (hw : (w : ℂ) = planeNormalizedQuartic K) (q : Probe 2 4) :
    HasSum (fun x : Position × Position × Position =>
      (rescaleEven z 1 * ∑ σ : Equiv.Perm (Fin 4),
        let u := localizedQuarticWord x.1 x.2.1 x.2.2 σ
        K 1 u * (∏ i, fermiPhase (u i).2 (u i).1) *
          torusPairing q (wordSymbol (fun i => planeFieldAt ((u 0).1, (u i).2)) q.color)))
      (localQuartic 2 w 1 q) := by
  let t := localQuartic 2 1 1 q
  have ht (x : Position × Position × Position) (σ : Equiv.Perm (Fin 4)) :
      torusPairing q (wordSymbol (fun i => planeFieldAt
        (((localizedQuarticWord x.1 x.2.1 x.2.2 σ) 0).1,
          ((localizedQuarticWord x.1 x.2.1 x.2.2 σ) i).2)) q.color) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * t := by
    rw [show wordSymbol _ q.color = fun k =>
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * localQuarticSymbol 1 q.color k from
      funext (collapsedQuartic_symbol x σ q.color)]
    simp only [t, localQuartic, torusPairing, mul_assoc, MeasureTheory.integral_const_mul]
    ring
  have hs := (hK.1.hasSum.mul_left (rescaleEven z 1)).mul_right t
  have hnormal : rescaleEven z 1 * planeEll K = (w : ℂ) := by
    rw [hw, planeNormalizedQuartic, rescaleEven, Complex.ofReal_add, Complex.ofReal_one, hz]
    ring
  rw [show (∑' x, planeQuarticTerm K x) = planeEll K from rfl, hnormal,
    ← localQuartic_quartic_linearity] at hs
  refine hs.congr_fun fun x => ?_
  simp only [mul_assoc (rescaleEven z 1), planeQuarticTerm, ht, Finset.sum_mul]
  apply congrArg (rescaleEven z 1 * ·)
  refine Finset.sum_congr rfl fun σ _ => ?_
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
