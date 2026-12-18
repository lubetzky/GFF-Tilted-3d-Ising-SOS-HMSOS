-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedScalarVanishing
public import TiltedIsing.Impl.RG.ReferenceUVTorusMarkedLabelReindex
public import TiltedIsing.Impl.RG.ReferenceUVTorusLabeledTraceReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # The quadratic coupling derivative with no unmarked sources -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
private theorem bareCouplingMarked_scalar_zero
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    let X : Fin (r+1) → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
      Fin.lastCases (referenceUV_densityOnTorus L hL M ω z) (fun _ : Fin r => V)
    (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution P (X i))) = 0 := by
  classical
  intro C V X
  have H := referenceUV_torusMarkedOneSource_scalar_eq_zero r L hL M h n hM v hv hev P ω z
  let χ : Fin 1 → Bool := fun i => Fin.addCases (Fin.elim0 : Fin 0 → Bool) (fun _ : Fin 1 => ω) i
  let φ : Fin 1 → ℝ × ℝ → ℂ := fun i => Fin.addCases (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ)) i
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+1) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r 1 i => m
  let W (i : Fin (r+1)) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ i x ∂μ i)
  let mark : Fin (r+1) := (finSumFinEquiv (m := r) (n := 1)) (.inr (Fin.natAdd 0 (0 : Fin 1)))
  let D := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
  change (monomialBasis d).coord ∅
    (gaussianCovarianceJointCumulant C (Function.update W mark D)) = 0 at H
  have hmark : mark = Fin.last r := by
    apply Fin.ext
    rfl
  have he : (fun i => referenceUV_externalSubstitution P (X i)) = Function.update W mark D := by
    funext i
    refine Fin.lastCases (motive := fun i =>
      referenceUV_externalSubstitution P (X i) = Function.update W mark D i) ?_ ?_ i
    · rw [hmark, Function.update_self]
      simp only [X, Fin.lastCases_last, D]
    · intro j
      rw [hmark, Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last j))]
      simp only [X, Fin.lastCases_castSucc]
      change referenceUV_externalSubstitution P V =
        W ((finSumFinEquiv (m := r) (n := 1)) (Sum.inl j))
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL M v hv hev χ φ j]
  rwa [he]

set_option backward.isDefEq.respectTransparency false in
private theorem bareCouplingMarked_subtype_scalar_zero
    {I : Type*} [LinearOrder I] {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L)
    (Z : Finset I) (a : I) (ha : a ∉ Z)
    (W : I → Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
    (he : ∀ i, GrassmannEven (W i))
    (hBase : ∀ i : Z, W i = referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v))
    (hMark : W a = referenceUV_densityOnTorus L hL M ω z) :
    (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant
      (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
      (fun i : ↥(insert a Z) => referenceUV_externalSubstitution P (W i))) = 0 := by
  classical
  let k := Fintype.card Z
  let e : Fin k ≃ Z := (Fintype.equivFin Z).symm
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let D := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let X (i : I) := referenceUV_externalSubstitution P (W i)
  have hCom (i j : I) : Commute (X i) (X j) := ((he i).commute _).map _
  change (monomialBasis d).coord ∅ (gaussianCovarianceJointCumulant C
    (fun i : ↥(insert a Z) => X i)) = 0
  rw [referenceUV_gaussianCovarianceJointCumulant_insert_last C Z a ha e X hCom]
  let U : Fin (k+1) → Algebra D := Fin.lastCases (referenceUV_densityOnTorus L hL M ω z)
    (fun _ : Fin k => referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v))
  have hWords : Fin.lastCases (X a) (fun i => X (e i)) =
      fun i => referenceUV_externalSubstitution P (U i) := by
    funext i
    refine Fin.lastCases (motive := fun i => Fin.lastCases (X a) (fun i => X (e i)) i =
      referenceUV_externalSubstitution P (U i)) ?_ ?_ i
    · simp only [Fin.lastCases_last, U, X, hMark]
    · intro j
      simp only [Fin.lastCases_castSucc, U, X, hBase (e j)]
  rw [hWords]
  exact bareCouplingMarked_scalar_zero k L hL M h n hM v hv hev P ω z

set_option backward.isDefEq.respectTransparency false in
private theorem quadratic_markedProducts_eq_zero
    {I : Type*} [Fintype I] [DecidableEq I] {d : ℕ}
    (S : Finset I) (p m : I)
    (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) :
    let T := ReferenceUVSquareTorus L
    ∀ B : Finset I → T × T → Algebra d,
      (∀ Z, Continuous (B Z)) →
      (∀ Z z, GrassmannEven (B Z z)) →
      (∀ Z ⊆ S, ∀ z, (monomialBasis d).coord ∅ (B (insert p Z) z) = 0 ∧
        (monomialBasis d).coord ∅ (B (insert m Z) z) = 0) →
      (monomialBasis d).coord u
        (∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
          ∫ z : T × T, v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z)) = 0 := by
  classical
  intro T B hB hR hmarkScalar
  let read := ((monomialBasis d).coord u).toContinuousLinearMap
  change read (∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
    ∫ z : T × T, v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z)) = 0
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro b hb
  have hsum : b.1+b.2 = referenceUV_labelIndex S := by simpa using hb
  have hs₁ : b.1.support ⊆ S := by
    intro i hi
    by_contra hn
    have h := congrArg (fun f : I →₀ ℕ => f i) hsum
    simp only [Finsupp.add_apply, referenceUV_labelIndex_apply, ite_eq_right hn] at h
    exact (Finsupp.mem_support_iff.mp hi) (by omega)
  have hs₂ : b.2.support ⊆ S := by
    intro i hi
    by_contra hn
    have h := congrArg (fun f : I →₀ ℕ => f i) hsum
    simp only [Finsupp.add_apply, referenceUV_labelIndex_apply, ite_eq_right hn] at h
    exact (Finsupp.mem_support_iff.mp hi) (by omega)
  have hI : Integrable (fun z : T × T => v (z.1-z.2) •
      (B (insert p b.1.support) z * B (insert m b.2.support) z)) :=
    ((hv.comp (continuous_fst.sub continuous_snd)).smul ((hB _).mul (hB _))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← read.integral_comp_comm hI]
  have hzero (z : T × T) : read (B (insert p b.1.support) z * B (insert m b.2.support) z) = 0 :=
    referenceUV_quadraticCoord_mul_eq_zero_of_even_scalarZero _ _ (hR _ z) (hR _ z)
      (hmarkScalar _ hs₁ z).1 (hmarkScalar _ hs₂ z).2 u hu
  simp only [map_smul, hzero, smul_zero, integral_zero]

set_option backward.isDefEq.respectTransparency false in
/-- For the actual reference interaction, the exterior-degree-two
coupling derivative has only the opposite-source trace. The products
of the two marked factors vanish before taking any norm. -/
theorem referenceUV_torusCouplingQuadratic_eq_markedTrace
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (hu : u.card = 2) :
    let T := ReferenceUVSquareTorus L
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let V := referenceDensityTorusInteraction L hL M 1 (referenceUV_potentialFourier L v)
    let ρ (ω : Bool) (z : T) := referenceUV_densityOnTorus L hL M ω z
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V)) =
    (monomialBasis d).coord u (∫ z : T × T, v (z.1-z.2) •
      gaussianCovarianceJointCumulant C (fun i : Fin (r+2) => referenceUV_externalSubstitution P
        (Fin.lastCases (motive := fun _ => Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
          (ρ false z.2) (Fin.lastCases
            (motive := fun _ => Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
            (ρ true z.1) (fun _ : Fin r => V)) i))) := by
  classical
  intro T C V ρ
  let I := Fin (r+3)
  let e₀ : Fin r ↪ I := Fin.castLEEmb (by omega)
  let S : Finset I := Finset.univ.map e₀
  let s : Fin r ≃ S := Equiv.ofBijective
    (fun i => ⟨e₀ i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j h => e₀.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  let g : I := Fin.natAdd r (0 : Fin 3)
  let p : I := Fin.natAdd r (1 : Fin 3)
  let m : I := Fin.natAdd r (2 : Fin 3)
  have hs {i : I} (hi : i ∈ S) : i.val < r := by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact a.isLt
  have hg : g ∉ S := fun h => (Nat.lt_irrefl r) (hs h)
  have hp : p ∉ S := by intro hi; have H := hs hi; change r+1 < r at H; omega
  have hm : m ∉ S := by intro hi; have H := hs hi; change r+2 < r at H; omega
  have hgp : g ≠ p := by intro he; have H := congrArg Fin.val he; change r+0 = r+1 at H; omega
  have hgm : g ≠ m := by intro he; have H := congrArg Fin.val he; change r+0 = r+2 at H; omega
  have hpm : p ≠ m := by intro he; have H := congrArg Fin.val he; change r+1 = r+2 at H; omega
  have hV : GrassmannEven V :=
    (referenceDensityTorusInteraction_even_zeroScalar L hL M 1 (referenceUV_potentialFourier L v)).1
  have F := referenceUV_torusCumulant_insertInteraction_traceProduct
    L h (h+(n : ℤ)) M P (fun _ : I => V) (fun _ => hV) g p m hgp hgm hpm S hg hp hm v hv
  let W (i : I) (z : T × T) :=
    if i = g then ρ true z.1 * ρ false z.2 else
    if i = p then ρ true z.1 else if i = m then ρ false z.2 else V
  let B (Z : Finset I) (z : T × T) :=
    gaussianCovarianceJointCumulant C (fun i : Z => referenceUV_externalSubstitution P (W i z))
  have hW (i : I) (z : T × T) : GrassmannEven (W i z) := by
    unfold W
    split_ifs
    · exact (referenceUV_densityOnTorus_even L hL M true _).mul
        (referenceUV_densityOnTorus_even L hL M false _)
    · exact referenceUV_densityOnTorus_even L hL M true _
    · exact referenceUV_densityOnTorus_even L hL M false _
    · exact hV
  have hCom (z : T × T) (i j : I) : Commute (referenceUV_externalSubstitution P (W i z))
      (referenceUV_externalSubstitution P (W j z)) :=
    ((hW i z).commute _).map _
  have hR (Z : Finset I) (z : T × T) : GrassmannEven (B Z z) := by
    let he (i : I) := hW i z
    have h := referenceUV_torusFormalLog_coeff_labels_eq_cumulant L hL h (h+(n : ℤ)) M
      Z P (fun i => W i z) he
    change _ = B Z z at h
    rw [← h]
    exact Subtype.property _
  have hLHS : gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) =>
      referenceUV_externalSubstitution P V) =
      gaussianCovarianceJointCumulant C (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V) :=
    referenceUV_gaussianCovarianceJointCumulant_equiv C
      (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V)
      (fun _ _ => Commute.refl (referenceUV_externalSubstitution P V))
      (referenceUV_markedLabelEquiv S g hg s)
  have hF :
      gaussianCovarianceJointCumulant C (fun _ : Fin (r+1) => referenceUV_externalSubstitution P V) =
        (∫ z : T × T, v (z.1-z.2) • B (insert m (insert p S)) z) +
        ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
          ∫ z : T × T, v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z) := by
    have hArg : (fun i : ↥(insert g S) =>
        referenceUV_externalSubstitution P (if i.val = g then V else V)) =
        (fun _ : ↥(insert g S) => referenceUV_externalSubstitution P V) := by
      funext i
      rw [ite_self]
    change gaussianCovarianceJointCumulant C
      (fun i : ↥(insert g S) => referenceUV_externalSubstitution P (if i.val = g then V else V)) =
        (∫ z : T × T, v (z.1-z.2) • B (insert m (insert p S)) z) +
        ∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
          ∫ z : T × T, v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z) at F
    exact hLHS.trans ((congrArg (gaussianCovarianceJointCumulant C) hArg).symm.trans F)
  have hbase (z : T × T) (i : I) (hi : i ∈ S) : W i z = V := by
    have h₁ : i ≠ g := fun h => hg (h ▸ hi)
    have h₂ : i ≠ p := fun h => hp (h ▸ hi)
    have h₃ : i ≠ m := fun h => hm (h ▸ hi)
    simp only [W, ite_eq_right h₁, ite_eq_right h₂, ite_eq_right h₃]
  have hPlus (z : T × T) : W p z = ρ true z.1 := by simp [W, hgp.symm]
  have hMinus (z : T × T) : W m z = ρ false z.2 := by simp [W, hgm.symm, hpm.symm]
  have hmarkScalar (Z : Finset I) (hZ : Z ⊆ S) (z : T × T) :
      (monomialBasis d).coord ∅ (B (insert p Z) z) = 0 ∧
      (monomialBasis d).coord ∅ (B (insert m Z) z) = 0 :=
    ⟨bareCouplingMarked_subtype_scalar_zero L hL M h n hM v hv hev P true z.1
        Z p (fun H => hp (hZ H)) (fun i => W i z) (fun i => hW i z)
        (fun i => hbase z i (hZ i.property)) (hPlus z),
      bareCouplingMarked_subtype_scalar_zero L hL M h n hM v hv hev P false z.2
        Z m (fun H => hm (hZ H)) (fun i => W i z) (fun i => hW i z)
        (fun i => hbase z i (hZ i.property)) (hMinus z)⟩
  have hρ (ω : Bool) : Continuous (ρ ω) := referenceUV_densityOnTorus_continuous L hL M ω
  have hB (Z : Finset I) : Continuous (B Z) := by
    unfold B
    apply referenceUV_gaussianCumulant_continuous_of_words
    intro i
    apply (referenceUV_externalSubstitution P).toLinearMap.continuous_of_finiteDimensional.comp
    unfold W
    split_ifs
    · exact ((hρ true).comp continuous_fst).mul ((hρ false).comp continuous_snd)
    · exact (hρ true).comp continuous_fst
    · exact (hρ false).comp continuous_snd
    · exact continuous_const
  let read := ((monomialBasis d).coord u).toContinuousLinearMap
  have hzero := quadratic_markedProducts_eq_zero S p m L v hv u hu B hB hR hmarkScalar
  change read (∑ b ∈ Finset.HasAntidiagonal.antidiagonal (referenceUV_labelIndex S),
    ∫ z : T × T, v (z.1-z.2) • (B (insert p b.1.support) z * B (insert m b.2.support) z)) = 0 at hzero
  have H := congrArg read hF
  simp only [map_add] at H
  rw [hzero, add_zero] at H
  refine H.trans ?_
  apply congrArg (fun x : Algebra d => (monomialBasis d).coord u x)
  apply integral_congr_ae
  filter_upwards [] with z
  apply congrArg (v (z.1-z.2) • ·)
  let X (i : I) := referenceUV_externalSubstitution P (W i z)
  have he := referenceUV_gaussianCovarianceJointCumulant_insert_two_last
    C S p m hp hm hpm s X (hCom z) (referenceUV_externalSubstitution P V)
    (fun i => congrArg (referenceUV_externalSubstitution P) (hbase z i i.property))
  change B (insert m (insert p S)) z = _ at he
  refine he.trans (congrArg (gaussianCovarianceJointCumulant C) ?_)
  have hxp : X p = referenceUV_externalSubstitution P (ρ true z.1) :=
    congrArg (referenceUV_externalSubstitution P) (hPlus z)
  have hxm : X m = referenceUV_externalSubstitution P (ρ false z.2) :=
    congrArg (referenceUV_externalSubstitution P) (hMinus z)
  rw [hxp, hxm]
  funext i
  refine Fin.lastCases (motive := fun i =>
    Fin.lastCases (referenceUV_externalSubstitution P (ρ false z.2))
      (Fin.lastCases (referenceUV_externalSubstitution P (ρ true z.1))
        (fun _ : Fin r => referenceUV_externalSubstitution P V)) i =
    referenceUV_externalSubstitution P (Fin.lastCases (ρ false z.2)
      (Fin.lastCases (ρ true z.1) (fun _ : Fin r => V)) i)) ?_ ?_ i
  · simp only [Fin.lastCases_last]
  · intro i
    simp only [Fin.lastCases_castSucc]
    refine Fin.lastCases (motive := fun i =>
      Fin.lastCases (referenceUV_externalSubstitution P (ρ true z.1))
        (fun _ : Fin r => referenceUV_externalSubstitution P V) i =
      referenceUV_externalSubstitution P (Fin.lastCases (ρ true z.1) (fun _ : Fin r => V) i)) ?_ ?_ i
    · simp only [Fin.lastCases_last]
    · intro j; simp only [Fin.lastCases_castSucc]

end TiltedIsing.Impl.RG
