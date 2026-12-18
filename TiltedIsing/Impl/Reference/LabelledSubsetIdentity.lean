-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledResidual
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusIdentity
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusIdentity
import all TiltedIsing.Impl.Reference.SelectedOrdinaryLabelledHistories
import Mathlib.Tactic

/-! # Signed Wick identification for retained derivative-labelled words -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- A placement with unequal fast black and white counts gives zero
for the native centered pencil, including its contact subtraction. -/
theorem nativeOrdinaryPlacedJetCumulant_eq_zero_of_unbalanced
    {b d t : ℕ} {f : Fin b → ℕ}
    (c L T : ℝ) (a : ℂ) (C : Matrix (Fin (irDim c L)) (Fin (irDim c L)) ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool) (k : ∀ i, Fin (f i) → Option (Fin t))
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ))
    (e : Fin t → GeneratorSpace d) (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ)
    (h : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite ≠
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack) :
    gaussianCovarianceJointCumulant C
      (fun i => nativeOrdinaryPlacedJetWord c L T a β dirs k e i (y i)) = 0 := by
  let A := jetKernelOneStepInputFamily f
  let σ := jetKernelOneStepInputEnum f
  let role := referenceUV_torusPlacedRole β k
  let color j := (β (σ.symm j).1 (σ.symm j).2).1
  let pos j := y (σ.symm j).1 (.inl (σ.symm j).2)
  let dir j := dirs (σ.symm j).1 (σ.symm j).2
  let B j l := nativeOrdinaryOccurrenceJet c L T a (color j,true) (dir j) (pos j) (phiIdx l false)
  let W j l := nativeOrdinaryOccurrenceJet c L T a (color j,false) (dir j) (pos j) (phiIdx l true)
  let E j := (k (σ.symm j).1 (σ.symm j).2).elim 0 e
  let F := (firstStepGaussianLinearGeneratorMap B W).prodMap
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
  let V := firstTreeRoleVectors role id id E
  have hw (i : Fin b) :
      ExteriorAlgebra.map F (A.insertion V i) = nativeOrdinaryPlacedJetWord c L T a β dirs k e i (y i) := by
    rw [GaussianOccurrenceFamily.insertion_map_linear]
    simp only [A, GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, ExteriorAlgebra.ιMulti_apply, nativeOrdinaryPlacedJetWord,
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
      · simp [F, V, firstTreeRoleVectors, hr, W, color, pos, dir, hk, hb,
          nativeOrdinaryFastJet_white _ _ _ _ _ _ _ hb]
        rw [hh]
      · simp [F, V, firstTreeRoleVectors, hr, B, color, pos, dir, hk, hb,
          nativeOrdinaryFastJet_black _ _ _ _ _ _ _ hb]
        rw [hh]
    | some q =>
      simp [F, V, firstTreeRoleVectors, hr, E, hk]
      rw [hh, hk]
      rfl
  simp_rw [← hw]
  rw [referenceUV_covarianceCumulant_linear]
  exact firstTreeUnbalancedChoice_cumulant _ A role id id E (Ne.symm h)

/-- Labelling the retained subset leaves each original block in its original order. -/
theorem labelledRetainedPlaced_word_eq_subset
    {b t : ℕ} {f : Fin b → ℕ} (c L T : ℝ) (a : ℂ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (ℝ × ℝ)) (S : ∀ i, Finset (Fin (f i)))
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) (i : Fin b) :
    let V (z : JetKernelOneStepInputSlots f) :=
      phiGen (nativeOrdinaryOccurrenceJet c L T a (β z.1 z.2) (dirs z.1 z.2) (y z.1 (.inl z.2)))
    let pick (l : Fin t) : JetKernelOneStepInputSlots f :=
      let z := referenceUV_placedSlotEquiv k hk l
      ⟨z.1, z.2.val⟩
    nativeOrdinaryPlacedJetWord c L T a β dirs k (V ∘ pick) i (y i) = ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => if l ∈ S i then (0, V ⟨i,l⟩) else
        (nativeOrdinaryFastJet c L T a (β i l) (dirs i l) (y i (.inl l)), 0)) := by
  classical
  intro V pick
  unfold nativeOrdinaryPlacedJetWord
  congr 1
  funext l
  have hs : l ∈ S i ↔ (k i l).isSome = true := by
    rw [← hS]
    simp [referenceUV_placedSlots]
  cases h : k i l with
  | none => simp [h, hs]
  | some p =>
    have hp : k (pick p).1 (pick p).2 = some p :=
      referenceUV_placedSlotEquiv_apply k hk p
    have he : pick p = ⟨i,l⟩ := retainedSlot_eq_of_label hk hp h
    simp only [Option.elim_some, ite_eq_left (hs.mpr (by simp [h])), Function.comp_apply, he]

/-- For a balanced retained subset, the native cumulant is the sum of
signed Wick densities with the ordered wedge of the surviving probes.
A coordinate of the ordered unit wedge has coefficient one. -/
theorem nativeOrdinaryLabelledRetainedSubset_eq_wickDensities
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (L : ℝ)
    {r t : ℕ} {f : Fin (r+1) → ℕ} (hf : ∀ i, Even (f i))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (S : ∀ i, Finset (Fin (f i)))
    (k : ∀ i, Fin (f i) → Option (Fin t))
    (hk : referenceUV_hasUniquePlacementLabels k) (hS : referenceUV_placedSlots k = S)
    (hb : firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastWhite =
      firstTreeRoleCount (referenceUV_torusPlacedRole β k) .fastBlack)
    (y : ∀ i, (Fin (f i) ⊕ Fin 0) → ℝ × ℝ) :
    let R := referenceUV_torusPlacedRole β k
    let q := firstTreeRoleCount R .fastBlack
    let n := firstTreeRoleCount R .external
    let A := firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f) (firstTreeBalancedRoleEnum R hb)
    let pick := centeredProjectedWickSlot β k hb
    let c := packet7InitialRadius D
    let T := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    let C := Matrix.diagonal (nativeReceivingCovariance D g L j)
    let E : Fin 2 → ℝ × ℝ := ![(1,0),(0,1)]
    let dir (i : Fin (r+1)) (l : Fin (f i)) := (dirs i l).map E
    let V (i : Fin (r+1)) (l : Fin (f i)) :=
      nativeOrdinaryOccurrenceJet c L T a (β i l) (dir i l) (y i (.inl l))
    let pos (z : JetKernelOneStepInputSlots f) := y z.1 (.inl z.2)
    let black (l : Fin q) := pick (.inl l)
    let white (l : Fin q) := pick (.inr (.inl l))
    let out (l : Fin n) := pick (.inr (.inr l))
    let M := nativeOrdinaryLabelledPlacementCovariance D g j L
      (fun l => (β (black l).1 (black l).2).1) (fun l => (β (white l).1 (white l).2).1)
      (pos ∘ black) (pos ∘ white)
      (fun l => dirs (black l).1 (black l).2) (fun l => dirs (white l).1 (white l).2)
    let e (l : Fin n) : GeneratorSpace n := Pi.single (nativeCenteredRetainedGenerator l) 1
    let u := Finset.univ.image (@nativeCenteredRetainedGenerator n)
    gaussianCovarianceJointCumulant C (fun i => ExteriorAlgebra.ιMulti ℂ (f i)
      (fun l => if l ∈ S i then (0, phiGen (V i l)) else
        (nativeOrdinaryFastJet c L T a (β i l) (dir i l) (y i (.inl l)), 0))) =
      (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        referenceUV_markedDensity A id id e M u H.1.val H.2.val) •
          ExteriorAlgebra.ιMulti ℂ n (fun l => phiGen (V (out l).1 (out l).2)) := by
  classical
  intro R q n A pick c T a C E dir V pos black white out M e u
  let labels := nativeCenteredExternalLabels β k hk
  let Y (p : Fin t) : JetKernelOneStepInputSlots f :=
    let z := referenceUV_placedSlotEquiv k hk p
    ⟨z.1,z.2.val⟩
  let X (z : JetKernelOneStepInputSlots f) := phiGen (V z.1 z.2)
  let F := X ∘ Y
  have hOut (l : Fin n) : k (out l).1 (out l).2 = some (labels l) :=
    nativeCenteredExternalLabels_apply β k hk hb l
  have hY (l : Fin n) : Y (labels l) = out l := by
    exact retainedSlot_eq_of_label hk (referenceUV_placedSlotEquiv_apply k hk (labels l)) (hOut l)
  have hWord := fun i => labelledRetainedPlaced_word_eq_subset c L T a β dir S k hk hS y i
  have hHist := nativeOrdinaryPlacedJetCumulant_eq_signedHistories c L T a
    (nativeReceivingCovariance D g L j) β dir k F hf hb y
  have hw := congrArg (gaussianCovarianceJointCumulant C) (funext hWord)
  rw [← hw, hHist]
  have hExt (l : Fin n) : (k (out l).1 (out l).2).elim 0 F = X (out l) := by
    simp only [hOut, Option.elim_some, F, Function.comp_apply, hY]
  exact (signedHistories_eq_unitDensities A M _).trans
    (congrArg (fun E : Fin n → GeneratorSpace (irDim c L) =>
      (∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
        referenceUV_markedDensity A id id e M u H.1.val H.2.val) •
        ExteriorAlgebra.ιMulti ℂ n E) (funext hExt))

end TiltedIsing.Impl.Reference.Packet7R1
