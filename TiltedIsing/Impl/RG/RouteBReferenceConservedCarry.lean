-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedCuts
import all TiltedIsing.Impl.RG.RouteBReferenceReceiverExteriorAverage
import TiltedIsing.Impl.RG.RouteBReferenceConservedTaylorRead
import TiltedIsing.Impl.Reference.PositionPlaneCarryCoefficient

/-! # The pairless cut in the conserved ordinary receiver -/

public section

open MeasureTheory
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem receiverAlt_signedPermutation
    {f : ℕ} (α : Fin f → Bool × Bool) (β : ReceiverLegs f)
    (μ : Slots f 0 → Plane) (π : Equiv.Perm (Fin f)) (read : (Slots f 0 → Plane) → ℂ) :
    let e (τ : Equiv.Perm (Fin f)) := Equiv.sumCongr τ (Equiv.refl (Fin 0))
    receiverAlt α μ (fun γ q => if γ = β ∘ π then (π.sign : ℂ) * read (q ∘ e π.symm) else 0) =
      receiverAlt α μ (fun γ q => if γ = β then read q else 0) := by
  classical
  intro e
  rw [receiverAlt_singleWord, receiverAlt_singleWord]
  refine Fintype.sum_equiv (Equiv.mulRight π.symm) _ _ (fun σ => ?_)
  let τ : Equiv.Perm (Fin f) := σ * π.symm
  have hc : (fun k => (β (π k)).1) = α ∘ σ ↔ (fun k => (β k).1) = α ∘ τ := by
    constructor
    · intro h
      funext k
      simpa only [τ, Equiv.Perm.mul_apply, Function.comp_apply, Equiv.apply_symm_apply] using
        congrFun h (π.symm k)
    · intro h
      funext k
      simpa only [τ, Equiv.Perm.mul_apply, Function.comp_apply, Equiv.symm_apply_apply] using
        congrFun h (π k)
  have hμ : (μ ∘ e σ) ∘ e π.symm = μ ∘ e τ := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim0
  have hs : (τ.sign : ℂ) = (Equiv.Perm.sign σ : ℂ) * (π.sign : ℂ) := by
    change (Equiv.Perm.sign (σ * π⁻¹) : ℂ) = _
    simp only [map_mul, Equiv.Perm.sign_inv, Units.val_mul, Int.cast_mul]
  change (Equiv.Perm.sign σ : ℂ) * ((if (fun k => (β (π k)).1) = α ∘ σ then (1 : ℂ) else 0) *
      ((π.sign : ℂ) * read ((μ ∘ e σ) ∘ e π.symm))) =
    (τ.sign : ℂ) * ((if (fun k => (β k).1) = α ∘ τ then (1 : ℂ) else 0) * read (μ ∘ e τ))
  simp only [hc, hμ, hs]
  ring

/-- A single signed reordering of an ordinary word has the same exterior
Taylor remainder on conserved momenta, including its first moment. -/
theorem packet9RouteB_receiverRemainder_signed_reanchored
    {f : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f 0)
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f) (π : Equiv.Perm (Fin f))
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0) (U : VM f 0)
    [IsFiniteMeasure U.variation]
    (hm : ∀ a b, Integrable (fun x => ‖x a - x b‖) U.variation) :
    let V := (π.sign : ℂ) • U.map (fun x => referenceUV_reanchor pin
      (x ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))))
    receiverAlt α μ (fun γ q => if γ = β ∘ π then
      receiverLeaf D V (selectedPlaneDirections ∘ γ) q -
        receiverLocal D (selectedPlaneDirections ∘ γ) V q else 0) =
    receiverAlt α μ (fun γ q => if γ = β then
      receiverLeaf D U (selectedPlaneDirections ∘ β) q -
        receiverLocal D (selectedPlaneDirections ∘ β) U q else 0) := by
  classical
  intro V
  let e (τ : Equiv.Perm (Fin f)) := Equiv.sumCongr τ (Equiv.refl (Fin 0))
  let W := U.map (fun x => referenceUV_reanchor pin (x ∘ e π))
  let a : ℝ := (π.sign : ℝ)
  let d := selectedPlaneDirections ∘ β
  have hV : V = a • W := by
    ext E hE
    simp [V, a, W, e, Complex.real_smul]
  have hRead (q : Slots f 0 → Plane) (hq : ∑ k, q k = 0) :
      receiverLeaf D V (d ∘ π) q - receiverLocal D (d ∘ π) V q =
        (π.sign : ℂ) * (receiverLeaf D U d (q ∘ e π.symm) -
          receiverLocal D d U (q ∘ e π.symm)) := by
    have hLeaf : receiverLeaf D (a • W) (d ∘ π) q = (a : ℂ) * receiverLeaf D W (d ∘ π) q := by
      unfold receiverLeaf planeLeafSymbolTerm planeLeafReadout
      rw [VectorMeasure.integral_smul_vectorMeasure, Complex.real_smul]
      ring
    have hLocal : receiverLocal D (d ∘ π) (a • W) q = (a : ℂ) * receiverLocal D (d ∘ π) W q := by
      simp only [receiverLocal]
      unfold planeTrimLocal
      split_ifs
      · simp [Complex.real_smul]
      · simp [Complex.real_smul, mul_left_comm]
      · unfold planeFirstMoment
        split_ifs <;> simp [VectorMeasure.integral_smul_vectorMeasure,
          Complex.real_smul, mul_add]
      · simp
    rw [hV, hLeaf, hLocal, ← mul_sub]
    rw [packet9RouteB_ordinaryRemainder_eq_of_reanchor_permutation D pin π d q hq U hm]
    simp [a, e]
  refine Eq.trans ?_ (receiverAlt_signedPermutation α β μ π
    (fun q => receiverLeaf D U d q - receiverLocal D d U q))
  unfold receiverAlt
  refine Finset.sum_congr rfl (fun τ _ => congrArg ((τ.sign : ℂ) * ·) ?_)
  refine Finset.sum_congr rfl (fun γ _ => congrArg
    (fun z : ℂ => (if (fun k => (γ k).1) = α ∘ τ then (1 : ℂ) else 0) * z) ?_)
  by_cases hγ : γ = β ∘ π
  · subst γ
    simp only [ite_true]
    exact hRead (μ ∘ e τ) ((Equiv.sum_comp (e τ) μ).trans hμ)
  · simp only [ite_eq_right hγ]

private theorem carry_read_cast
    {f n : ℕ} (h : f = n) (D : AdaptedInfraredCutoffData) (pin : Slots f 0)
    (α : Fin f → Bool × Bool) (β : ReceiverLegs n) (π : Equiv.Perm (Fin f))
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0) (U : VM n 0)
    [IsFiniteMeasure U.variation]
    (hm : ∀ a b, Integrable (fun x => ‖x a - x b‖) U.variation) :
    let β' := β ∘ Fin.cast h ∘ π
    let V := (π.sign : ℂ) • U.map (fun x => referenceUV_reanchor pin
      (fun l => l.elim (fun k => x (.inl (Fin.cast h (π k)))) Fin.elim0))
    receiverAlt α μ (fun γ q => if γ = β' then
      receiverLeaf D V (selectedPlaneDirections ∘ γ) q -
        receiverLocal D (selectedPlaneDirections ∘ γ) V q else 0) =
    receiverAlt (cast (congrArg (fun d => Fin d → Bool × Bool) h) α)
      (cast (congrArg (fun d => Slots d 0 → Plane) h) μ) (fun γ q => if γ = β then
        receiverLeaf D U (selectedPlaneDirections ∘ β) q -
          receiverLocal D (selectedPlaneDirections ∘ β) U q else 0) := by
  subst n
  intro β' V
  have hβ : β' = β ∘ π := rfl
  have hV : V = (π.sign : ℂ) • U.map (fun x => referenceUV_reanchor pin
      (x ∘ Equiv.sumCongr π (Equiv.refl (Fin 0)))) := by
    apply congrArg (fun F => (π.sign : ℂ) • U.map F)
    funext x
    apply congrArg (referenceUV_reanchor pin)
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim0
  rw [hβ, hV]
  simp only [cast_eq]
  exact packet9RouteB_receiverRemainder_signed_reanchored D pin α β π μ hμ U hm

/-- The actual pairless grouped cut and the native incoming carry have
the same exterior Fourier remainder at each conserved tuple. -/
theorem packet9RouteB_ordinaryCutRemainder_pairless
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (p : FiniteWindowGroupedCutIndex 0) (U : SelectedPlaneWords)
    (hK : (finiteWindowGroupedCut p.1 p.2).pairs = 0)
    (hd : (finiteWindowGroupedCut p.1 p.2).degree = (p.1 0).1.val)
    (α : Fin (finiteWindowGroupedCut p.1 p.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut p.1 p.2).degree 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hMass : IsFiniteMeasure (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation)
    (hMoment : ∀ a b, Integrable (fun x => ‖x a - x b‖)
      (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation) :
    packet9RouteB_ordinaryCutRemainder D g j U ⟨0,p⟩ α μ =
      receiverAlt (cast (congrArg (fun d => Fin d → Bool × Bool) hd) α)
        (cast (congrArg (fun d => Slots d 0 → Plane) hd) μ) (fun γ q => if γ = (p.1 0).2 then
          receiverLeaf D (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0) (selectedPlaneDirections ∘ (p.1 0).2) q -
            receiverLocal D (selectedPlaneDirections ∘ (p.1 0).2) (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0) q
          else 0) := by
  classical
  let K := finiteWindowGroupedCut p.1 p.2
  let d (i : Fin 1) := selectedPlaneDirections ∘ (p.1 i).2
  let X (i : Fin 1) := U (p.1 i).1.val 0 (p.1 i).2 Fin.elim0
  let (i : Fin 1) : IsFiniteMeasure (X i).variation := by
    rw [Fin.eq_zero i]
    exact hMass
  obtain ⟨π, hsign, hπ⟩ := K.wickSign_plane_oneVertex_of_pairs_eq_zero hK hd
  let β (l : Fin K.degree) : SelectedPlaneLeg :=
    let a := K.pick (.inr (.inr l))
    (p.1 a.1).2 a.2
  have hβ : β = (p.1 0).2 ∘ Fin.cast hd ∘ π := by
    funext l
    have h := hπ l
    unfold β
    generalize hr : K.pick (.inr (.inr l)) = a at h ⊢
    obtain ⟨i,k⟩ := a
    obtain rfl := Fin.eq_zero i
    change k = Fin.cast hd (π l) at h
    exact congrArg (p.1 0).2 h
  let pin : Slots K.degree 0 := .inl ⟨0,K.degree_pos⟩
  let A := K.coefficient (nativePositionShellGeometryP D g j) 0 d (noSource 0) X
    (fun _ => 1) ((0+1 : ℕ) : ℂ)⁻¹
  have hA : A = (π.sign : ℂ) • (X 0).map (fun x => referenceUV_reanchor pin
      (fun l => l.elim (fun k => x (.inl (Fin.cast hd (π k)))) Fin.elim0)) := by
    have h := K.coefficient_plane_oneVertex_of_pairs_eq_zero hK D g j d X
    have hs : (noSource 0 : Fin 0 → Σ i : Fin 1, Fin 0) = Fin.elim0 := Subsingleton.elim _ _
    simpa only [A, hs, Nat.zero_add, Nat.cast_one, inv_one, hsign, hπ, pin, Function.comp_def] using h
  change receiverAlt α μ (fun γ q => if γ = β then
    receiverLeaf D A (selectedPlaneDirections ∘ β) q -
      receiverLocal D (selectedPlaneDirections ∘ β) A q else 0) = _
  rw [hA, hβ]
  have h := carry_read_cast hd D pin α (p.1 0).2 π μ hμ (X 0) hMoment
  refine Eq.trans ?_ h
  apply congrArg (receiverAlt α μ)
  funext γ q
  split
  · rename_i he
    subst γ
    rfl
  · rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
