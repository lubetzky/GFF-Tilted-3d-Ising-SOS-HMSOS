-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledContraction
public import TiltedIsing.Impl.Reference.SelectedCenteredOccupiedCumulant
public import TiltedIsing.Impl.Reference.SelectedCenteredPlacedIdentity
import Mathlib.Tactic

/-! # The signed Wick expansion of a labelled placement -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The labelled placement uses the same Wick histories as the ordinary
placement. Differentiated probes belong to the entries of the single
contraction matrix, including inside its residual determinant. The
retained vectors may already include their own occurrence derivatives. -/
theorem nativeOrdinaryLabelledCumulant_eq_signedHistories
    {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V] {m t d : ℕ}
    (c L T : ℝ) (a : ℂ) (C : Fin (irDim c L) → ℂ)
    (A : GaussianOccurrenceFamily V (m+m+t)) (heven : ∀ i, Even (A.words i).length)
    (χ ψ : Fin m → Bool) (u v : Fin m → ℝ × ℝ)
    (du dv : Fin m → List (ℝ × ℝ)) (E : Fin t → GeneratorSpace d) :
    let B h l :=
      nativeOrdinaryOccurrenceJet c L T a (χ h,true) (du h) (u h) (phiIdx l false)
    let W k l :=
      nativeOrdinaryOccurrenceJet c L T a (ψ k,false) (dv k) (v k) (phiIdx l true)
    let F := (firstStepGaussianLinearGeneratorMap B W).prodMap
      (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun h k => ∑ l, B h l * C l * W k l
    gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (A.insertion (F ∘ gaussianPhysicalSourceVectors id id E)) =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex,
          (((A.wickSign * (contractionHistorySign H : ℂ)) * contractionCovarianceProduct K H *
            ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S A.blackVertex A.whiteVertex K p H).det) •
            ExteriorAlgebra.ιMulti ℂ t E) := by
  classical
  intro B W F K
  have hword (i : V) :
      A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) i =
        ExteriorAlgebra.map F (A.insertion (gaussianPhysicalSourceVectors id id E) i) :=
    (A.insertion_map_linear F _ i).symm
  rw [show A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) =
      (fun i => ExteriorAlgebra.map F (A.insertion (gaussianPhysicalSourceVectors id id E) i))
    from funext hword]
  rw [referenceUV_covarianceCumulant_linear]
  have hK : (Matrix.of fun h k => ∑ l, ∑ l', B h l * Matrix.diagonal C l l' * W k l') = K := by
    ext h k
    simp [Matrix.of_apply, K, Matrix.diagonal_apply, mul_ite, ite_mul]
  rw [hK, A.physical_tree_expansion id id E K heven, Matrix.submatrix_id_id]

/-- The fast generator of a restored derivative-labelled probe in the native
Gaussian carrier. The probe orientation selects its Wick colour. -/
@[expose] noncomputable def nativeOrdinaryFastJet
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (y : ℝ × ℝ) :
    GeneratorSpace (irDim c L) :=
  if β.2 then
    ∑ j, nativeOrdinaryOccurrenceJet c L T a β dirs y (phiIdx j false) • blackVector j
  else
    ∑ j, nativeOrdinaryOccurrenceJet c L T a β dirs y (phiIdx j true) • whiteVector j

private theorem nativeOrdinaryFastJet_black
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (y : ℝ × ℝ) (h : β.2 = true) :
    nativeOrdinaryFastJet c L T a β dirs y =
      ∑ j, nativeOrdinaryOccurrenceJet c L T a (β.1,true) dirs y (phiIdx j false) • blackVector j := by
  rcases β with ⟨χ,b⟩
  cases b <;> simp_all [nativeOrdinaryFastJet]

private theorem nativeOrdinaryFastJet_white
    (c L T : ℝ) (a : ℂ) (β : Bool × Bool) (dirs : List (ℝ × ℝ)) (y : ℝ × ℝ) (h : β.2 = false) :
    nativeOrdinaryFastJet c L T a β dirs y =
      ∑ j, nativeOrdinaryOccurrenceJet c L T a (β.1,false) dirs y (phiIdx j true) • whiteVector j := by
  rcases β with ⟨χ,b⟩
  cases b <;> simp_all [nativeOrdinaryFastJet]

/-- The placed word uses the derivative-labelled fast probe at an integrated slot
and the prescribed external vector at a retained slot. The product
keeps the original order of the block. -/
@[expose] noncomputable def nativeOrdinaryPlacedJetWord
    {b d t : ℕ} {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ) (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (k : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (i : Fin b) (y : (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    GaussianExternalAlgebra (irDim c L) d :=
  ExteriorAlgebra.ιMulti ℂ (f i) fun l => (k i l).elim
    (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y (.inl l)), 0) (fun q => (0, e q))

/-- A balanced placement of ordered jet words expands on the same
signed histories as the unlabelled placement, with the original
occurrence derivatives in the two contracted factors. -/
theorem nativeOrdinaryPlacedJetCumulant_eq_signedHistories
    {b d t : ℕ} [Nonempty (Fin b)] {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ) (C : Fin (irDim c L) → ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ)) (k : ∀ i, Fin (f i) → Option (Fin t))
    (e : Fin t → GeneratorSpace d) (hf : ∀ i, Even (f i))
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let role := referenceUV_torusPlacedRole β k
    let m := firstTreeRoleCount role .fastBlack
    let r := firstTreeRoleCount role .external
    let σ := firstTreeBalancedRoleEnum role h
    let slot := (jetKernelOneStepInputEnum f).symm ∘ σ
    let u (q : Fin m) := slot (Fin.castAdd r (Fin.castAdd m q))
    let v (q : Fin m) := slot (Fin.castAdd r (Fin.natAdd m q))
    let E (q : Fin r) := let z := slot (Fin.natAdd (m+m) q); (k z.1 z.2).elim 0 e
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ
    let K : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q => ∑ l,
      nativeOrdinaryOccurrenceJet c L T a ((β (u p).1 (u p).2).1,true) (dirs (u p).1 (u p).2)
        (y (u p).1 (.inl (u p).2)) (phiIdx l false) * C l *
      nativeOrdinaryOccurrenceJet c L T a ((β (v q).1 (v q).2).1,false) (dirs (v q).1 (v q).2)
        (y (v q).1 (.inl (v q).2)) (phiIdx l true)
    gaussianCovarianceJointCumulant (Matrix.diagonal C)
      (fun i => nativeOrdinaryPlacedJetWord c L T a β dirs k e i (y i)) =
        ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
          A.blackVertex A.whiteVertex,
          (((A.wickSign * (contractionHistorySign H : ℂ)) * contractionCovarianceProduct K H *
            ∫ p in Set.Icc (fun _ : S => (0 : ℝ)) (fun _ => 1),
              (wickResidualMatrix S A.blackVertex A.whiteVertex K p H).det) •
            ExteriorAlgebra.ιMulti ℂ r E) := by
  classical
  intro role m r σ slot u v E A K
  let χ (q : Fin m) := (β (u q).1 (u q).2).1
  let ψ (q : Fin m) := (β (v q).1 (v q).2).1
  let U (q : Fin m) := y (u q).1 (.inl (u q).2)
  let V (q : Fin m) := y (v q).1 (.inl (v q).2)
  let Du (p : Fin m) := dirs (u p).1 (u p).2
  let Dv (q : Fin m) := dirs (v q).1 (v q).2
  let B p l := nativeOrdinaryOccurrenceJet c L T a (χ p,true) (Du p) (U p) (phiIdx l false)
  let W q l := nativeOrdinaryOccurrenceJet c L T a (ψ q,false) (Dv q) (V q) (phiIdx l true)
  let F := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let P (z : JetKernelOneStepInputSlots f) : GeneratorSpace (irDim c L) × GeneratorSpace d :=
    (k z.1 z.2).elim
      (nativeOrdinaryFastJet c L T a (β z.1 z.2) (dirs z.1 z.2) (y z.1 (.inl z.2)), 0)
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
        simp [gaussianPhysicalSourceVectors, F, P, hk, B, χ, U, Du,
          nativeOrdinaryFastJet_black _ _ _ _ _ _ _ hb]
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
        simp [F, P, hk, W, ψ, V, Dv, nativeOrdinaryFastJet_white _ _ _ _ _ _ _ hb]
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
        nativeOrdinaryPlacedJetWord c L T a β dirs k e i (y i) := by
    rw [hP]
    change (firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) σ).insertion
      ((P ∘ (jetKernelOneStepInputEnum f).symm) ∘ σ) i = _
    rw [firstTreeOccurrenceRelabel_insertion]
    simp only [GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, nativeOrdinaryPlacedJetWord,
      List.map_ofFn, Function.comp_def]
    have hh (l : Fin (f i)) :
        (jetKernelOneStepInputEnum f).symm ((jetKernelOneStepInputEnum f) ⟨i,l⟩) = ⟨i,l⟩ :=
      (jetKernelOneStepInputEnum f).symm_apply_apply ⟨i,l⟩
    simp only [hh, P]
  have hEven := firstTreeOccurrenceRelabel_even (jetKernelOneStepInputFamily f) σ
    (fun i => by simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using hf i)
  have H := nativeOrdinaryLabelledCumulant_eq_signedHistories c L T a C A hEven χ ψ U V Du Dv E
  change gaussianCovarianceJointCumulant (Matrix.diagonal C)
    (fun i => A.insertion (F ∘ gaussianPhysicalSourceVectors id id E) i) = _ at H
  simp_rw [hw] at H
  exact H

end TiltedIsing.Impl.Reference.Packet7R1
