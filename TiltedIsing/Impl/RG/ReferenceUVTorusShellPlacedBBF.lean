-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementAmbient
public import TiltedIsing.Impl.RG.ReferenceUVGaussianBBFLog
import Mathlib.Tactic

/-! # BBF expansion of the actual balanced shell integrand -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Color the actual incoming occurrences by the fixed placement. -/
@[expose] noncomputable def referenceUV_torusPlacedRole
    {b t : ℕ} {f : Fin b → ℕ}
    (β : ∀ i, Fin (f i) → Bool × Bool) (κ : ∀ i, Fin (f i) → Option (Fin t))
    (j : Fin (Fintype.card (JetKernelOneStepInputSlots f))) : FirstTreeFieldRole :=
  let i := (jetKernelOneStepInputEnum f).symm j
  match κ i.1 i.2 with
  | some _ => .external
  | none => if (β i.1 i.2).2 then .fastBlack else .fastWhite

/-- For a balanced placement the pointwise spatial shell cumulant is
the signed BBF tree sum on the original occurrences. The two position
lists in its covariance are the actual black and white contracted slots. -/
theorem referenceUV_torusPlacedCumulant_eq_markedTree_of_balanced
    {b d t : ℕ} [Nonempty (Fin b)] {f q : Fin b → ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (s : ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (hb : ∀ i, Even (f i))
    (hc : firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β κ) .fastBlack)
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ) (u : Finset (Fin (2*d))) :
    let role := referenceUV_torusPlacedRole β κ
    let n := firstTreeRoleCount role .fastBlack
    let σ := firstTreeBalancedRoleEnum role hc
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let B := fun j : Fin n =>
      slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.castAdd n j))
    let W := fun j : Fin n =>
      slot (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd n j))
    let E := fun j : Fin (firstTreeRoleCount role .external) =>
      let z := slot (Fin.natAdd (n+n) j)
      (κ z.1 z.2).elim 0 e
    let a := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let C := referenceUV_torusOccurrenceCovariance L hL M h s
      (fun j => (β (B j).1 (B j).2).1) (fun j => (β (W j).1 (W j).2).1)
      (fun j => x (B j).1 (.inl (B j).2)) (fun j => x (W j).1 (.inl (W j).2))
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (-referenceUV_bandCovariance L hL h (h + (s : ℤ)) M)
      (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i))) =
      gaussianMarkedTreeCoefficient a id id E C u := by
  intro role n σ slot B W E a C
  let N := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let Bp := fun j : Fin n =>
    referenceUV_positionProbe L hL M (β (B j).1 (B j).2).1 (x (B j).1 (.inl (B j).2))
  let Wp := fun j : Fin n =>
    referenceUV_positionProbe L hL M (β (W j).1 (W j).2).1 (-x (W j).1 (.inl (W j).2))
  let g := (firstStepGaussianLinearGeneratorMap Bp Wp).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let V (z : JetKernelOneStepInputSlots f) : GeneratorSpace N × GeneratorSpace d :=
    (κ z.1 z.2).elim
      (referenceUV_positionFieldVector L hL M (β z.1 z.2).1 (β z.1 z.2).2 (x z.1 (.inl z.2)), 0)
      (fun j => (0,e j))
  have hV : g ∘ gaussianPhysicalSourceVectors id id E = V ∘ slot := by
    funext j
    cases j using Fin.addCases with
    | left j =>
      cases j using Fin.addCases with
      | left j =>
        have hr := firstTreeBalancedRoleEnum_black role hc j
        change (match κ (B j).1 (B j).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (B j).1 (B j).2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = FirstTreeFieldRole.fastBlack at hr
        cases hκ : κ (B j).1 (B j).2 <;> cases hβ : (β (B j).1 (B j).2).2 <;>
          simp [hκ, hβ] at hr
        change g (gaussianPhysicalSourceVectors id id E _) = V (B j)
        simp [gaussianPhysicalSourceVectors, g, V, hκ, hβ, Bp, referenceUV_positionFieldVector]
      | right j =>
        have hr := firstTreeBalancedRoleEnum_white role hc j
        change (match κ (W j).1 (W j).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (W j).1 (W j).2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = FirstTreeFieldRole.fastWhite at hr
        cases hκ : κ (W j).1 (W j).2 <;> cases hβ : (β (W j).1 (W j).2).2 <;>
          simp [hκ, hβ] at hr
        change g (gaussianPhysicalSourceVectors id id E
          (Fin.castAdd (firstTreeRoleCount role .external) (Fin.natAdd n j))) = V (W j)
        rw [gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right]
        simp [g, V, hκ, hβ, Wp, referenceUV_positionFieldVector]
    | right j =>
      have hr := firstTreeBalancedRoleEnum_external role hc j
      let z := slot (Fin.natAdd (n+n) j)
      change (match κ z.1 z.2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β z.1 z.2).2 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = FirstTreeFieldRole.external at hr
      cases hκ : κ z.1 z.2 with
      | none => cases hβ : (β z.1 z.2).2 <;> simp [hκ,hβ] at hr
      | some k =>
        change g (gaussianPhysicalSourceVectors id id E _) = V z
        have hE : E j = e k := by change (κ z.1 z.2).elim 0 e = e k; simp [hκ]
        simp [gaussianPhysicalSourceVectors, g, hE, V, hκ]
  have hw (i : Fin b) :
      ExteriorAlgebra.map g (a.insertion (gaussianPhysicalSourceVectors id id E) i) =
        referenceUV_torusPlacedWord L hL M β κ e i (x i) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear, hV]
    change (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ).insertion
      ((V ∘ (jetKernelOneStepInputEnum f).symm) ∘ σ) i = _
    rw [firstTreeOccurrenceRelabel_insertion]
    simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, referenceUV_torusPlacedWord,
      List.map_ofFn, Function.comp_def]
    have hh (l : Fin (f i)) :
        (jetKernelOneStepInputEnum f).symm ((jetKernelOneStepInputEnum f) ⟨i,l⟩) = ⟨i,l⟩ :=
      (jetKernelOneStepInputEnum f).symm_apply_apply ⟨i,l⟩
    simp only [hh, V]
  have hEven := firstTreeOccurrenceRelabel_even (jetKernelOneStepInputFamily f) σ
    (fun i => by simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using hb i)
  simp_rw [← hw]
  rw [referenceUV_covarianceCumulant_linear]
  have hC : C = Matrix.of (fun i j => ∑ k, ∑ l, Bp i k *
      (-referenceUV_bandCovariance L hL h (h + (s : ℤ)) M) k l * Wp j l) :=
    referenceUV_torusOccurrenceCovariance_eq_pullback L hL M h s _ _ _ _
  rw [← hC, a.physical_tree_expansion id id E C hEven]
  simp only [map_sum, gaussianMarkedTreeCoefficient]

end TiltedIsing.Impl.RG
