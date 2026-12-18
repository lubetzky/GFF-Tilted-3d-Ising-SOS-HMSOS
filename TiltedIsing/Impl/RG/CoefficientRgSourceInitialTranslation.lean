-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceInitialOffsetMass
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTranslation
import Mathlib.Tactic

/-! # Physical translations of ordered initial source coefficients -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Filter Topology
open scoped ENNReal NNReal

private noncomputable def initialSourceShift {E E' : Finset CoefficientRgEdge}
    (d : HexCoord) (h : E' = E.map (movingSourceEdgeShift d).toEmbedding) :
    E ≃ E' :=
  { toFun := fun e => ⟨movingSourceEdgeShift d e.val, by
      rw [h]
      exact Finset.mem_map.mpr ⟨e.val, e.property, rfl⟩⟩
    invFun := fun e => ⟨(movingSourceEdgeShift d).symm e.val, by
      have mem (u : CoefficientRgEdge) (hu : u ∈ E') :
          (movingSourceEdgeShift d).symm u ∈ E := by
        rw [h, Finset.mem_map] at hu
        obtain ⟨v, hv, he⟩ := hu
        change movingSourceEdgeShift d v = u at he
        rw [← he, Equiv.symm_apply_apply]
        exact hv
      exact mem e.val e.property⟩
    left_inv := fun e => Subtype.ext ((movingSourceEdgeShift d).symm_apply_apply e.val)
    right_inv := fun e => Subtype.ext ((movingSourceEdgeShift d).apply_symm_apply e.val) }

private noncomputable def initialSourceShiftField {E E' : Finset CoefficientRgEdge}
    (b : E ≃ E') : CoefficientRgFiniteSource E →L[ℂ] CoefficientRgFiniteSource E' :=
  { toLinearMap :=
      { toFun := fun A e => A (b.symm e)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    cont := continuous_pi fun e => continuous_apply (b.symm e) }

private theorem initialSourceShift_monomial {E E' : Finset CoefficientRgEdge}
    (d : HexCoord) (h : E' = E.map (movingSourceEdgeShift d).toEmbedding)
    (A : CoefficientRgFiniteSource E) (m : CoefficientRgFirstStepPlanarMultiIndex) :
    coefficientRgFirstStepSourceMonomial (initialSourceShiftField (initialSourceShift d h) A)
      (movingMultiIndexShift d m) = coefficientRgFirstStepSourceMonomial A m := by
  unfold coefficientRgFirstStepSourceMonomial
  rw [movingMultiIndexShift_apply, Finsupp.support_embDomain, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro e _
  rw [Finsupp.embDomain_apply_self]
  have hh : movingSourceEdgeShift d e ∈ E' ↔ e ∈ E := by
    rw [h, Finset.mem_map]
    constructor
    · rintro ⟨v, hv, he⟩
      exact (movingSourceEdgeShift d).injective he ▸ hv
    · exact fun he => ⟨e, he, rfl⟩
  change (if _ : movingSourceEdgeShift d e ∈ E' then _ else _) ^ m e = _
  by_cases he : e ∈ E
  · rw [dite_eq_left he, dite_eq_left (hh.mpr he)]
    change A ((initialSourceShift d h).symm (initialSourceShift d h ⟨e, he⟩)) ^ m e = _
    rw [Equiv.symm_apply_apply]
  · rw [dite_eq_right he, dite_eq_right (fun he' => he (hh.mp he'))]

private theorem initialSourceShift_part
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (d : HexCoord) (S : Finset FieldOccurrence)
    (hw : ∀ m, w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) =
      w S m * initialEndpoint_transportSign (firstBulkFieldTranslation d) S)
    {E E' : Finset CoefficientRgEdge}
    (h : E' = E.map (movingSourceEdgeShift d).toEmbedding)
    (A : CoefficientRgFiniteSource E) :
    coefficientRgFirstStepSourcePart w (initialSourceShiftField (initialSourceShift d h) A)
      (S.image (firstBulkFieldTranslation d)) =
      coefficientRgFirstStepSourcePart w A S *
        initialEndpoint_transportSign (firstBulkFieldTranslation d) S := by
  unfold coefficientRgFirstStepSourcePart
  rw [← (movingMultiIndexShift d).tsum_eq, ← tsum_mul_right]
  apply tsum_congr
  intro m
  simp only [movingMultiIndexShift_eq_zero, hw, initialSourceShift_monomial d h]
  split <;> ring

private theorem initialSourceShift_field
    [LinearOrder FieldOccurrence]
    (w : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ)
    (d : HexCoord)
    (hw : ∀ S, FirstTreePhysicalSupport S → ∀ m,
      w (S.image (firstBulkFieldTranslation d)) (movingMultiIndexShift d m) =
        w S m * initialEndpoint_transportSign (firstBulkFieldTranslation d) S)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ)
    {E E' : Finset CoefficientRgEdge}
    (h : E' = E.map (movingSourceEdgeShift d).toEmbedding)
    (A : CoefficientRgFiniteSource E) :
    let t := selectedPatchFourierCoord d
    coefficientRgFirstStepSourceField w p (initialSourceShiftField (initialSourceShift d h) A)
        k α (fun i => x i + t) =
      (infraredFermiPhase p (fun i => (α i).1) (fun _ => t) *
        coefficientRgFirstStepSourceField w p A k α x) := by
  classical
  intro t
  simp only [coefficientRgFirstStepSourceField, coefficientRgZeroJetRaw]
  split_ifs
  · let v := initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -x i)
    let S := Finset.univ.image v
    let b := firstBulkFieldTranslation d
    have hv : initialEndpoint_originalTuple (fun i => (α i).1) (fun i => -(x i + t)) = b ∘ v := by
      funext i
      rcases x i with ⟨u₁,u₂⟩
      rcases d with ⟨d₁,d₂⟩
      simp [b, v, t, initialEndpoint_originalTuple, firstBulkFieldTranslation,
        firstBulkFourierShift, selectedPatchFourierCoord, add_comm]
    have hp : infraredFermiPhase p (fun i => (α i).1) (fun i => x i + t) =
        infraredFermiPhase p (fun i => (α i).1) x *
          infraredFermiPhase p (fun i => (α i).1) (fun _ => t) := by
      rw [infraredFermiPhase_translate,
        show (fun _ : Fin k => t) = (fun i => (0 : Fin k → ℤ × ℤ) i + t) by simp,
        infraredFermiPhase_translate]
      simp [infraredFermiPhase, rgIntegerDisplacement, sourceMomentumDot]
    simp only [coefficientRgTorusFirstStepOrderedBulkKernel, hv, hp]
    by_cases hi : Function.Injective v
    · have hS : FirstTreePhysicalSupport S := by
        rintro u hu
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
        change initialEndpoint_originalColor (α i).1 = 0 ∨ initialEndpoint_originalColor (α i).1 = 1
        generalize (α i).1 = l
        fin_cases l <;> decide
      have hdec (u : Fin k → FieldOccurrence) : @Finset.image (Fin k) FieldOccurrence
          (fun a b => LinearOrder.toDecidableEq a b) u Finset.univ = Finset.univ.image u := by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have him : Finset.univ.image (b ∘ v) = S.image b := (Finset.image_image).symm
      unfold initialEndpoint_orderedSupport
      rw [initialEndpoint_orderingSign_transport b v hi, hdec, hdec, him,
        initialSourceShift_part w d S (hw S hS) h]
      have hs := initialEndpoint_transportSign_sq b S
      calc
        _ = (initialEndpoint_transportSign b S)^2 *
            (infraredFermiPhase p (fun i => (α i).1) (fun _ => t) *
              (initialEndpoint_orderingSign v * coefficientRgFirstStepSourcePart w A S *
                infraredFermiPhase p (fun i => (α i).1) x)) := by ring
        _ = _ := by rw [pow_two, hs, one_mul]
    · rw [initialEndpoint_orderedSupport_repeated _ v hi,
        initialEndpoint_orderedSupport_repeated _ _ (fun hf => hi (Function.Injective.of_comp hf))]
      ring
  · ring

/-- At the moving first step, a common translation of all physical source
edges preserves the norm of their ordered Taylor coefficient when the raw
field coordinates are shifted by the reflected Fourier displacement.
The signed support transport cancels against the exterior ordering, and
the remaining Fermi character has unit norm (the proof of Theorem 5.34 [`thm:bulk-source-functional`]). -/
theorem norm_movingFirstStepSourceTupleReadout_translate
    [LinearOrder FieldOccurrence]
    {Ξ : Type} {ι : Type*} [TopologicalSpace Ξ] {F : RGAdmissible Ξ}
    {β : ℝ} {hβ : β ∈ F.betaRange} {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord) (y : ι)
    (a c : {x : ℝ // 0 < x}) (ρ : ℝ≥0) (hρ : 0 < ρ)
    (hnorm : firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q K L M sites y) a c ρ < ⊤)
    (p : Fin 2 → ℝ × ℝ) (k : ℕ) (α : Fin k → JetLeg) (x : Fin k → ℤ × ℤ)
    {n : ℕ} (e : Fin n → CoefficientRgEdge) (d : HexCoord) :
    let w := movingFirstStepBulkKernel Q K L M sites y
    ‖coefficientRgSourceTupleReadout
      (fun E A => coefficientRgFirstStepSourceField w p (F := E) A k α
        (fun i => x i + selectedPatchFourierCoord d))
      (fun i => ((e i).1 + d, (e i).2))‖ =
    ‖coefficientRgSourceTupleReadout
      (fun E A => coefficientRgFirstStepSourceField w p (F := E) A k α x) e‖ := by
  classical
  intro w
  let t := selectedPatchFourierCoord d
  let e' := movingSourceEdgeShift d ∘ e
  let E := coefficientRgSourceTupleSupport e
  let E' := coefficientRgSourceTupleSupport e'
  have hE : E' = E.map (movingSourceEdgeShift d).toEmbedding := by
    dsimp only [E, E', e', coefficientRgSourceTupleSupport]
    rw [Finset.map_eq_image, Finset.image_image]
    rfl
  let b := initialSourceShift d hE
  let A := initialSourceShiftField b
  let G (B : CoefficientRgFiniteSource E) := coefficientRgFirstStepSourceField w p B k α x
  let G' (B : CoefficientRgFiniteSource E') :=
    coefficientRgFirstStepSourceField w p B k α (fun i => x i + t)
  let phase := infraredFermiPhase p (fun i => (α i).1) (fun _ : Fin k => t)
  let f (i : Fin n) : E := ⟨e i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg : G' ∘ A = fun B => phase • G B := by
    funext B
    exact initialSourceShift_field w d
      (fun S hS m => movingFirstStepBulkKernel_translate Q K L M sites y d S hS m)
      p k α x hE B
  obtain ⟨P, r, hP⟩ := coefficientRgFirstStepSourceField_analyticAt_of_markedNorm
    w a c ρ hρ hnorm p E' k α (fun i => x i + t)
  obtain ⟨P₀, r₀, hP₀⟩ :=
    coefficientRgFirstStepSourceField_analyticAt_of_markedNorm w a c ρ hρ hnorm p E k α x
  have hA (i : Fin n) : A (Pi.single (f i) 1) = Pi.single (b (f i)) 1 := by
    funext j
    change (Pi.single (f i) 1 : CoefficientRgFiniteSource E) (b.symm j) = _
    by_cases hj : j = b (f i)
    · subst j
      simp
    · have hnj : b.symm j ≠ f i := fun h => hj (b.symm_apply_eq.mp h)
      simp [Pi.single_eq_of_ne, hnj, hj]
  have ht := coefficientRgSourceTaylorReadout_eq_of_extension A Metric.isOpen_eball
    (Metric.mem_eball_self hP.r_pos) hP.analyticOnNhd.contDiffOn_of_completeSpace
    (Eventually.of_forall (fun B => congrFun hg.symm B)) f (fun i => b (f i)) hA
  change ‖coefficientRgSourceTaylorReadout G' (fun i => b (f i))‖ =
    ‖coefficientRgSourceTaylorReadout G f‖
  rw [← ht]
  unfold coefficientRgSourceTaylorReadout
  rw [iteratedFDeriv_const_smul_apply' hP₀.analyticAt.contDiffAt]
  have hphase : ‖phase‖ = 1 := infraredFermiPhase_norm _ _ _
  simp only [smul_apply, smul_eq_mul, norm_mul, hphase, one_mul]
  rfl

end TiltedIsing.Impl.RG

end
