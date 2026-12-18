-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedCumulant
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacedBBF
import TiltedIsing.Impl.RG.FirstTreesUnbalancedChoices
import Mathlib.Tactic

/-! # Signed placed cumulants for the native centered shell -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The fast generator of a restored position probe in the native
Gaussian carrier. The probe orientation selects its Wick colour. -/
@[expose] noncomputable def nativeCenteredFastProbe
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) :
    GeneratorSpace (irDim c L) :=
  if β.2 then
    ∑ j, packet7C3RetainedPositionProbe c L T a β y (phiIdx j false) • blackVector j
  else
    ∑ j, packet7C3RetainedPositionProbe c L T a β y (phiIdx j true) • whiteVector j

private theorem nativeCenteredFastProbe_black
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) (h : β.2 = true) :
    nativeCenteredFastProbe c L T a β y =
      ∑ j, packet7C3RetainedPositionProbe c L T a (β.1,true) y (phiIdx j false) • blackVector j := by
  rcases β with ⟨χ,b⟩
  cases b <;> simp_all [nativeCenteredFastProbe]

private theorem nativeCenteredFastProbe_white
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (y : ℝ × ℝ) (h : β.2 = false) :
    nativeCenteredFastProbe c L T a β y =
      ∑ j, packet7C3RetainedPositionProbe c L T a (β.1,false) y (phiIdx j true) • whiteVector j := by
  rcases β with ⟨χ,b⟩
  cases b <;> simp_all [nativeCenteredFastProbe]

/-- The placed word uses the native fast probe at an integrated slot
and the prescribed external vector at a retained slot. The product
keeps the original order of the block. -/
@[expose] noncomputable def nativeCenteredPlacedWord
    {b d t : ℕ} {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (k : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (i : Fin b) (y : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    GaussianExternalAlgebra (irDim c L) d :=
  ExteriorAlgebra.ιMulti ℂ (f i) fun l => (k i l).elim
    (nativeCenteredFastProbe c L T a (β i l) (y (.inl l)), 0) (fun q => (0, e q))

/-- The native centered covariance of a balanced placement contracts
the original ordered words with the signed tree expansion. The two
sets of positions in the covariance are exactly the integrated slots
of the chosen placement, including in the residual determinant. -/
theorem nativeCenteredPlacedCumulant_eq_histories
    {b d t : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (x : (ℝ × ℝ) × (ℝ × ℝ)) (τ : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (k : ∀ i, Fin (f i) → Option (Fin t))
    (e : Fin t → GeneratorSpace d) (hf : ∀ i, Even (f i))
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let c := packet7InitialRadius D
    let s := c/2
    let T := s*L
    let a : ℂ := (Real.sqrt (s^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let role := referenceUV_torusPlacedRole β k
    let m := firstTreeRoleCount role .fastBlack
    let r := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role h
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (q : Fin m) := slot (Fin.castAdd r (Fin.castAdd m q))
    let v (q : Fin m) := slot (Fin.castAdd r (Fin.natAdd m q))
    let E (q : Fin r) := let z := slot (Fin.natAdd (m+m) q); (k z.1 z.2).elim 0 e
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let C l := nativeReceivingCovariance D g L j l *
      (1 + τ * nativeCenteredCovarianceDirection D g w L j x l)
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      packet7C3RetainedPositionProbe c L T a ((β (u p).1 (u p).2).1,true)
        (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
      packet7C3RetainedPositionProbe c L T a ((β (v q).1 (v q).2).1,false)
        (y (v q).1 (.inl (v q).2)) (phiIdx l true)
    gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)) =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex,
          (((A.wickSign * (contractionHistorySign H : ℂ)) * contractionCovarianceProduct K H *
            ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S A.blackVertex A.whiteVertex K p H).det) •
            ExteriorAlgebra.ιMulti ℂ r E) := by
  classical
  intro c s T a role m r σ slot u v E A C K
  let χ (q : Fin m) := (β (u q).1 (u q).2).1
  let ψ (q : Fin m) := (β (v q).1 (v q).2).1
  let U (q : Fin m) := y (u q).1 (.inl (u q).2)
  let V (q : Fin m) := y (v q).1 (.inl (v q).2)
  let B p l := packet7C3RetainedPositionProbe c L T a (χ p,true) (U p) (phiIdx l false)
  let W q l := packet7C3RetainedPositionProbe c L T a (ψ q,false) (V q) (phiIdx l true)
  let F := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let P (z : JetKernelOneStepInputSlots f) : GeneratorSpace (irDim c L) × GeneratorSpace d :=
    (k z.1 z.2).elim
      (nativeCenteredFastProbe c L T a (β z.1 z.2) (y z.1 (.inl z.2)), 0)
      (fun q => (0, e q))
  have hP : F ∘ gaussianPhysicalSourceVectors id id E = P ∘ slot := by
    funext q
    cases q using Fin.addCases with
    | left q =>
      cases q using Fin.addCases with
      | left q =>
        have hr := firstTreeBalancedRoleEnum_black role h q
        change (match k (u q).1 (u q).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (u q).1 (u q).2).2 then .fastBlack else .fastWhite) = .fastBlack at hr
        cases hk : k (u q).1 (u q).2 <;> cases hb : (β (u q).1 (u q).2).2 <;>
          simp [hk, hb] at hr
        change F (gaussianPhysicalSourceVectors id id E _) = P (u q)
        simp [gaussianPhysicalSourceVectors, F, P, hk, B, χ, U,
          nativeCenteredFastProbe_black _ _ _ _ _ _ hb]
      | right q =>
        have hr := firstTreeBalancedRoleEnum_white role h q
        change (match k (v q).1 (v q).2 with
          | some _ => FirstTreeFieldRole.external
          | none => if (β (v q).1 (v q).2).2 then .fastBlack else .fastWhite) = .fastWhite at hr
        cases hk : k (v q).1 (v q).2 <;> cases hb : (β (v q).1 (v q).2).2 <;>
          simp [hk, hb] at hr
        change F (gaussianPhysicalSourceVectors id id E
          (Fin.castAdd r (Fin.natAdd m q))) = P (v q)
        rw [gaussianPhysicalSourceVectors, Fin.append_left, Fin.append_right]
        simp [F, P, hk, W, ψ, V, nativeCenteredFastProbe_white _ _ _ _ _ _ hb]
    | right q =>
      have hr := firstTreeBalancedRoleEnum_external role h q
      let z := slot (Fin.natAdd (m+m) q)
      change (match k z.1 z.2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β z.1 z.2).2 then .fastBlack else .fastWhite) = .external at hr
      cases hk : k z.1 z.2 with
      | none => cases hb : (β z.1 z.2).2 <;> simp [hk,hb] at hr
      | some q' =>
        change F (gaussianPhysicalSourceVectors id id E _) = P z
        have hE : E q = e q' := by change (k z.1 z.2).elim 0 e = e q'; simp [hk]
        simp [gaussianPhysicalSourceVectors, F, P, hk, hE]
  have hw (i : Fin b) :
      A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) i =
        nativeCenteredPlacedWord c L T a β k e i (y i) := by
    rw [hP]
    change (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ).insertion
      ((P ∘ (jetKernelOneStepInputEnum f).symm) ∘ σ) i = _
    rw [firstTreeOccurrenceRelabel_insertion]
    simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, nativeCenteredPlacedWord,
      List.map_ofFn, Function.comp_def]
    have hh (l : Fin (f i)) :
        (jetKernelOneStepInputEnum f).symm ((jetKernelOneStepInputEnum f) ⟨i,l⟩) = ⟨i,l⟩ :=
      (jetKernelOneStepInputEnum f).symm_apply_apply ⟨i,l⟩
    simp only [hh, P]
  have hEven := firstTreeOccurrenceRelabel_even (jetKernelOneStepInputFamily f) σ
    (fun i => by simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using hf i)
  have H := nativeCenteredRestoredCumulant_eq_signedHistories D g w L j x τ A hEven χ ψ U V E
  change gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) i) = _ at H
  simp_rw [hw] at H
  exact H

/-- A placement with unequal fast black and white counts gives zero
for the native centered pencil, including its contact subtraction. -/
theorem nativeCenteredPlacedCumulant_eq_zero_of_unbalanced
    {b d t : ℕ} {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ) (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (k : ∀ i, Fin (f i) → Option (Fin t))
    (e : Fin t → GeneratorSpace d) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite ≠
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    gaussianCovarianceJointCumulant C
      (fun i => nativeCenteredPlacedWord c L T a β k e i (y i)) = 0 := by
  let A := jetKernelOneStepInputFamily f
  let σ := jetKernelOneStepInputEnum f
  let role := referenceUV_torusPlacedRole β k
  let color j := (β (σ.symm j).1 (σ.symm j).2).1
  let pos j := y (σ.symm j).1 (.inl (σ.symm j).2)
  let B j l := packet7C3RetainedPositionProbe c L T a (color j,true) (pos j) (phiIdx l false)
  let W j l := packet7C3RetainedPositionProbe c L T a (color j,false) (pos j) (phiIdx l true)
  let E j := (k (σ.symm j).1 (σ.symm j).2).elim 0 e
  let F := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let V := firstTreeRoleVectors role id id E
  have hw (i : Fin b) :
      ExteriorAlgebra.map F (A.insertion V i) = nativeCenteredPlacedWord c L T a β k e i (y i) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    simp only [A, GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, nativeCenteredPlacedWord,
      List.map_ofFn]
    congr 1
    apply congrArg List.ofFn
    funext l
    apply congrArg (ExteriorAlgebra.ι ℂ)
    change F (V (σ ⟨i,l⟩)) = _
    have hh : σ.symm (σ ⟨i,l⟩) = ⟨i,l⟩ := σ.symm_apply_apply ⟨i,l⟩
    have hr : role (σ ⟨i,l⟩) = (match k i l with
      | some _ => FirstTreeFieldRole.external
      | none => if (β i l).2 then .fastBlack else .fastWhite) := by
      change (match k (σ.symm (σ ⟨i,l⟩)).1 (σ.symm (σ ⟨i,l⟩)).2 with
        | some _ => FirstTreeFieldRole.external
        | none => if (β (σ.symm (σ ⟨i,l⟩)).1 (σ.symm (σ ⟨i,l⟩)).2).2 then
            FirstTreeFieldRole.fastBlack else .fastWhite) = _
      rw [hh]
    cases hk : k i l with
    | none =>
      cases hb : (β i l).2
      · simp [F, V, firstTreeRoleVectors, hr, W, color, pos, hk, hb,
          nativeCenteredFastProbe_white _ _ _ _ _ _ hb]
        rw [hh]
      · simp [F, V, firstTreeRoleVectors, hr, B, color, pos, hk, hb,
          nativeCenteredFastProbe_black _ _ _ _ _ _ hb]
        rw [hh]
    | some q =>
      simp [F, V, firstTreeRoleVectors, hr, E, hk]
      rw [hh, hk]
      rfl
  simp_rw [← hw]
  rw [referenceUV_covarianceCumulant_linear]
  exact firstTreeUnbalancedChoice_cumulant _ A role id id E (Ne.symm h)

end TiltedIsing.Impl.Reference.Packet7R1
