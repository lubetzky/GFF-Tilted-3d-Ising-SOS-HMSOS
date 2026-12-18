-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TorusShell
public import TiltedIsing.Impl.RG.ReferenceUVTorusLiftMeasure
public import TiltedIsing.Impl.RG.ForestFormulaPairVariables
public import TiltedIsing.Impl.RG.TruncatedExpectationConnected
import all TiltedIsing.Impl.Reference.NativeUVInputC3TorusShell
import TiltedIsing.Impl.RG.TorusFirstStepImageLineLiftEquiv
import TiltedIsing.Impl.RG.JetKernelTreeInfiniteExpansion

/-! # Exact signed images of the selected native tree lines -/

public section

open scoped BigOperators FourierTransform SchwartzMap

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The reflected native planar shell has absolutely summable signed images
at every displacement, including coincident endpoints. -/
theorem nativeUVC3ShellImages_norm_summable (L : ℝ) (hL : 0 < L) (h : ℤ)
    (ω : Bool) (x : ℝ × ℝ) :
    Summable (fun z : ℤ × ℤ => ‖referenceDensityTorusImageSign z *
      shellInverseFourierInterpolation (nativeUVC3ShellPropagator h ω)
        (-(x + referenceUV_imageDisplacement L z))‖) := by
  obtain ⟨f, _, hf, _⟩ := c3Shell_profileSchwartz L hL h ω x
  let e := finTwoArrowEquiv ℤ
  have hn := (e.symm.summable_iff).mpr (referenceSchwartz_lattice_norm_summable (𝓕 f))
  have hLnorm : ‖(L : ℂ)^2‖ ≠ 0 := norm_ne_zero_iff.mpr
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))
  refine (hn.mul_left ‖(L : ℂ)^2‖⁻¹).congr fun z => ?_
  have hc := referenceUV_sampled_fourier_apply (nativeUVC3ShellPropagator h ω) L hL x f hf
    (e.symm z)
  have hsign : ‖referenceDensityTorusImageSign z‖ = 1 := by
    unfold referenceDensityTorusImageSign
    split_ifs <;> simp
  change ‖(L : ℂ)^2‖⁻¹ * ‖𝓕 f (referenceLatticePoint (e.symm z))‖ = _
  rw [hc, norm_mul, ← mul_assoc, inv_mul_cancel₀ hLnorm, one_mul, norm_mul, hsign, one_mul]
  rfl

/-- With one vertex image fixed at zero, the oriented edge differences
of a tree give all the independent edge images. -/
private noncomputable def pinnedTreeLineImagesEquiv {b : ℕ}
    (S : Finset (ForestPair (Fin (b+1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (b+1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (root : Fin (b+1)) :
    {γ : Fin (b+1) → ℤ × ℤ // γ root = 0} ≃ (Fin S.toList.length → ℤ × ℤ) := by
  let e := torusFirstStep_treeLineLiftEquiv (G := ℤ × ℤ) (t := 0) S hS src
    (fun _ => root) (fun _ => true)
  let v (x : Fin S.toList.length → ℤ × ℤ) := e.symm (x, fun _ => 0)
  have hout (y : (Fin (b+1) → ℤ × ℤ) × (Fin 0 → ℤ × ℤ)) :
      (e y).2 = fun _ => y.1 root := by
    rw [torusFirstStep_treeLineLiftEquiv_apply S hS src dst hends]
    funext i
    have hi : i = 0 := Fin.ext (by have h := i.isLt; omega)
    subst i
    simp
  have hv (x : Fin S.toList.length → ℤ × ℤ) : (v x).1 root = 0 := by
    have he := congrFun (hout (v x)) 0
    have hr : e (v x) = (x, fun _ => 0) := e.apply_symm_apply _
    rw [hr] at he
    exact he.symm
  refine
    { toFun := fun γ => (e (γ.val, fun _ => 0)).1
      invFun := fun x => ⟨(v x).1, hv x⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro γ
    apply Subtype.ext
    change (v (e (γ.val, fun _ => 0)).1).1 = γ.val
    have he : ((e (γ.val, fun _ => 0)).1, fun _ => 0) = e (γ.val, fun _ => 0) := by
      refine Prod.ext ?_ ?_
      · rfl
      · rw [hout]
        change (fun _ : Fin 1 => (0 : ℤ × ℤ)) = fun _ => γ.val root
        rw [γ.property]
    simp only [v, he, Equiv.symm_apply_apply]
  · intro x
    have he : ((v x).1, fun _ => (0 : ℤ × ℤ)) = v x := Prod.ext rfl (Subsingleton.elim _ _)
    change (e ((v x).1, fun _ => 0)).1 = x
    rw [he, show e (v x) = (x, fun _ => 0) from e.apply_symm_apply _]

set_option backward.isDefEq.respectTransparency false in
/-- Every selected tree line can be unfolded at once. The resulting series
is indexed by vertex images with the root fixed and retains the product
of the antiperiodic characters. -/
theorem nativeUVC3TreeLineImages_eq (L : ℝ) (hL : 0 < L) (M : ℕ)
    (h : ℤ) (hM : h ≤ M) {b : ℕ}
    (S : Finset (ForestPair (Fin (b+1)))) (hS : S ∈ wickSpanningTrees)
    (src dst : Fin S.toList.length → Fin (b+1))
    (hends : ∀ l, s(src l, dst l) = s((S.toList.get l).1.1, (S.toList.get l).1.2))
    (root : Fin (b+1)) (ω active : Fin S.toList.length → Bool)
    (x : Fin S.toList.length → ℝ × ℝ) :
    let Z := {γ : Fin (b+1) → ℤ × ℤ // γ root = 0}
    let A (l : Fin S.toList.length) (z : ℤ × ℤ) :=
      if active l then -referenceDensityTorusImageSign z *
        shellInverseFourierInterpolation (nativeUVC3ShellPropagator h (ω l))
          (-(x l + referenceUV_imageDisplacement L z)) else 0
    let F (γ : Z) := ∏ l, A l (γ.val (src l) - γ.val (dst l))
    Summable (fun γ => ‖F γ‖) ∧ (∑' γ, F γ) =
      ∏ l, if active l then -nativeUVC3FiniteShellKernel L hL M h (ω l) (x l) else 0 := by
  intro Z A F
  let e := pinnedTreeLineImagesEquiv S hS src dst hends root
  have he (γ : Z) : e γ = fun l => γ.val (src l) - γ.val (dst l) := by
    change ((torusFirstStep_treeLineLiftEquiv (G := ℤ × ℤ) (t := 0) S hS src
      (fun _ => root) (fun _ => true)) (γ.val, fun _ => 0)).1 = _
    exact congrArg Prod.fst (torusFirstStep_treeLineLiftEquiv_apply S hS src dst hends
      (fun _ => root) (fun _ => true) γ.val (fun _ : Fin 0 => 0))
  have hA (l : Fin S.toList.length) : Summable (fun z => ‖A l z‖) := by
    cases hactive : active l
    · simp [A, hactive]
    · simpa only [A, hactive, ite_true, neg_mul, norm_neg] using
        nativeUVC3ShellImages_norm_summable L hL h (ω l) (x l)
  obtain ⟨hs, hsum⟩ := jetKernelTree_finPi_product_hasSum S.toList.length
    (fun _ => ℤ × ℤ) A hA
  have hF (γ : Z) : F γ = ∏ l, A l (e γ l) := by
    unfold F
    rw [he γ]
  refine ⟨(e.summable_iff.mpr hs).congr (fun γ => congrArg norm (hF γ).symm), ?_⟩
  calc
    _ = ∑' γ : Z, ∏ l, A l (e γ l) := tsum_congr hF
    _ = ∑' z : Fin S.toList.length → ℤ × ℤ, ∏ l, A l (z l) :=
      e.tsum_eq (fun z => ∏ l, A l (z l))
    _ = _ := hsum.tsum_eq.trans ?_
  refine Finset.prod_congr rfl fun l _ => ?_
  cases hactive : active l
  · simp [A, hactive]
  · simp only [A, hactive, ite_true, neg_mul, tsum_neg]
    rw [nativeUVC3FiniteShell_eq_reflected_image L hL M h hM]
    rfl

end TiltedIsing.Impl.Reference
