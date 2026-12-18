-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceGeneratedConservedLocal
import all TiltedIsing.Impl.RG.RouteBReferenceConservedCarry
import all TiltedIsing.Impl.RG.RouteBReferenceGeneratedCarrySeries
import TiltedIsing.Impl.Reference.PositionPlaneCarryCoefficient

/-! # The local Taylor polynomial of the pairless ordinary cut -/

public section

open MeasureTheory Set
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- A single signed reordering of an ordinary word has the same exterior
Taylor polynomial on conserved momenta, including its first moment. -/
private theorem receiverLocal_signed_reanchored
    {f : ℕ} (D : AdaptedInfraredCutoffData) (pin : Slots f 0)
    (α : Fin f → Bool × Bool) (β : ReceiverLegs f) (π : Equiv.Perm (Fin f))
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0) (U : VM f 0)
    (hm : ∀ a b, Integrable (fun x => ‖x a - x b‖) U.variation) :
    let V := (π.sign : ℂ) • U.map (fun x => referenceUV_reanchor pin
      (x ∘ Equiv.sumCongr π (Equiv.refl (Fin 0))))
    receiverAlt α μ (fun γ q => if γ = β ∘ π then
      receiverLocal D (selectedPlaneDirections ∘ γ) V q else 0) =
    receiverAlt α μ (fun γ q => if γ = β then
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
      receiverLocal D (d ∘ π) V q =
        (π.sign : ℂ) * receiverLocal D d U (q ∘ e π.symm) := by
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
    rw [hV, hLocal]
    have h := packet9RouteB_ordinaryTaylor_eq_of_reanchor_permutation
      (packet7C3Parameters D) (packet7C3PositionScale_pos D) pin π d q hq U hm
    change receiverLocal D (d ∘ π) W q = receiverLocal D d U (q ∘ e π.symm) at h
    rw [h]
    simp [a]
  refine Eq.trans ?_ (receiverAlt_signedPermutation α β μ π (receiverLocal D d U))
  unfold receiverAlt
  refine Finset.sum_congr rfl (fun τ _ => congrArg ((τ.sign : ℂ) * ·) ?_)
  refine Finset.sum_congr rfl (fun γ _ => congrArg
    (fun z : ℂ => (if (fun k => (γ k).1) = α ∘ τ then (1 : ℂ) else 0) * z) ?_)
  by_cases hγ : γ = β ∘ π
  · subst γ
    simp only [ite_true]
    exact hRead (μ ∘ e τ) ((Equiv.sum_comp (e τ) μ).trans hμ)
  · simp only [ite_eq_right hγ]

private theorem localCarry_read_cast
    {f n : ℕ} (h : f = n) (D : AdaptedInfraredCutoffData) (pin : Slots f 0)
    (α : Fin f → Bool × Bool) (β : ReceiverLegs n) (π : Equiv.Perm (Fin f))
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0) (U : VM n 0)
    (hm : ∀ a b, Integrable (fun x => ‖x a - x b‖) U.variation) :
    let β' := β ∘ Fin.cast h ∘ π
    let V := (π.sign : ℂ) • U.map (fun x => referenceUV_reanchor pin
      (fun l => l.elim (fun k => x (.inl (Fin.cast h (π k)))) Fin.elim0))
    receiverAlt α μ (fun γ q => if γ = β' then
      receiverLocal D (selectedPlaneDirections ∘ γ) V q else 0) =
    receiverAlt (cast (congrArg (fun d => Fin d → Bool × Bool) h) α)
      (cast (congrArg (fun d => Slots d 0 → Plane) h) μ) (fun γ q => if γ = β then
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
  exact receiverLocal_signed_reanchored D pin α β π μ hμ U hm

/-- The actual pairless grouped cut and the native incoming carry have
the same exterior Taylor polynomial at each conserved tuple. -/
theorem packet9RouteB_ordinaryCutLocal_pairless
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (p : FiniteWindowGroupedCutIndex 0) (U : SelectedPlaneWords)
    (hK : (finiteWindowGroupedCut p.1 p.2).pairs = 0)
    (hd : (finiteWindowGroupedCut p.1 p.2).degree = (p.1 0).1.val)
    (α : Fin (finiteWindowGroupedCut p.1 p.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut p.1 p.2).degree 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hMass : IsFiniteMeasure (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation)
    (hMoment : ∀ a b, Integrable (fun x => ‖x a - x b‖)
      (U (p.1 0).1.val 0 (p.1 0).2 Fin.elim0).variation) :
    packet9RouteB_ordinaryCutLocal D g j U ⟨0,p⟩ α μ =
      receiverAlt (cast (congrArg (fun d => Fin d → Bool × Bool) hd) α)
        (cast (congrArg (fun d => Slots d 0 → Plane) hd) μ) (fun γ q => if γ = (p.1 0).2 then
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
    receiverLocal D (selectedPlaneDirections ∘ β) A q else 0) = _
  rw [hA, hβ]
  have h := localCarry_read_cast hd D pin α (p.1 0).2 π μ hμ (X 0) hMoment
  refine Eq.trans ?_ h
  apply congrArg (receiverAlt α μ)
  funext γ q
  split
  · rename_i he
    subst γ
    rfl
  · rfl

private theorem disconnectedLocal_zero
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (q : Σ r, FiniteWindowGroupedCutIndex r)
    (hr : 0 < q.1) (hz : (finiteWindowGroupedCut q.2.1 q.2.2).pairs = 0)
    (α : Fin (finiteWindowGroupedCut q.2.1 q.2.2).degree → Bool × Bool)
    (μ : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0 → Plane) :
    packet9RouteB_ordinaryCutLocal D g j U q α μ = 0 := by
  unfold packet9RouteB_ordinaryCutLocal
  dsimp only
  have h := (finiteWindowGroupedCut q.2.1 q.2.2).coefficient_eq_zero_of_pairs_lt
    (hz.symm ▸ hr) (nativePositionShellGeometryP D g j) 0
    (fun i => selectedPlaneDirections ∘ (q.2.1 i).2) (noSource q.1)
    (fun i => U (q.2.1 i).1.val 0 (q.2.1 i).2 Fin.elim0) (fun _ => 1)
    ((q.1+1 : ℕ) : ℂ)⁻¹
  rw [h]
  unfold receiverAlt
  have hLocal (β : ReceiverLegs (finiteWindowGroupedCut q.2.1 q.2.2).degree)
      (p : Slots (finiteWindowGroupedCut q.2.1 q.2.2).degree 0 → Plane) :
      receiverLocal D (selectedPlaneDirections ∘ β) 0 p = 0 :=
    planeTrimLocal_zero (packet7C3Parameters D) (packet7C3PositionScale_pos D) _ p
  simp only [hLocal, ite_self, mul_zero, Finset.sum_const_zero]

private noncomputable def pairlessLocalRead (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ)
    (U : SelectedPlaneWords) {f : ℕ} (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (q : PairlessDegreeCut f) : ℂ :=
  packet9RouteB_ordinaryCutLocal D g j U q.val.val
    (cast (congrArg (fun n => Fin n → Bool × Bool) q.val.property.symm) α)
    (cast (congrArg (fun n => Slots n 0 → Plane) q.val.property.symm) μ)

private theorem pairlessLocalRead_zero_off_range
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (q : PairlessDegreeCut f) (hn : q ∉ range (pairlessInclusion he hf)) :
    pairlessLocalRead D g j U α μ q = 0 := by
  obtain ⟨⟨⟨r,p⟩,hd⟩,hz⟩ := q
  have hz' : (finiteWindowGroupedCut p.1 p.2).pairs = 0 := Nat.eq_zero_of_not_pos hz
  by_cases hr : r = 0
  · subst r
    let t : Pairless := ⟨p,hz'⟩
    have hdeg : f = (p.1 0).1.val := hd.symm.trans (pairlessDegree t)
    revert hn hd
    subst f
    intro hd hz hn
    have hEq : incomingPairlessCut he hf (p.1 0).2 = t := by
      apply pairlessInput_injective
      change (incomingPairlessCut he hf (p.1 0).2).val.1 0 = p.1 0
      rw [incomingPairlessCut_word]
      exact Sigma.ext (Subtype.ext rfl) HEq.rfl
    exact (hn ⟨(p.1 0).2, by
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun t : Pairless => (⟨0,t.val⟩ : Σ r, FiniteWindowGroupedCutIndex r)) hEq⟩).elim
  · exact disconnectedLocal_zero D g j U ⟨r,p⟩ (Nat.pos_of_ne_zero hr) hz' _ _

private noncomputable def carryLocal (D : AdaptedInfraredCutoffData) (U : SelectedPlaneWords)
    {f : ℕ} (β : ReceiverLegs f) (p : Slots f 0 → Plane) : ℂ :=
  receiverLocal D (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p

private theorem pairlessLocalRead_inclusion
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0)
    (β : ReceiverLegs f)
    (hm : ∀ a b, Integrable (fun x => ‖x a - x b‖) (U f 0 β Fin.elim0).variation) :
    pairlessLocalRead D g j U α μ (pairlessInclusion he hf β) =
      receiverAlt α μ (fun γ p => if γ = β then carryLocal D U β p else 0) := by
  classical
  let t := incomingPairlessCut he hf β
  have hdeg : (finiteWindowGroupedCut t.val.1 t.val.2).degree = f :=
    (pairlessDegree t).trans (congrArg (fun q => q.1.val) (incomingPairlessCut_word he hf β))
  let α' := cast (congrArg (fun n => Fin n → Bool × Bool) hdeg.symm) α
  let μ' := cast (congrArg (fun n => Slots n 0 → Plane) hdeg.symm) μ
  have castConserved {d : ℕ} (h : d = f) :
      ∑ k, (cast (congrArg (fun n => Slots n 0 → Plane) h.symm) μ) k = 0 := by
    subst d
    exact hμ
  have hμ' := castConserved hdeg
  have hm' : ∀ a b, Integrable (fun x => ‖x a - x b‖)
      (U (t.val.1 0).1.val 0 (t.val.1 0).2 Fin.elim0).variation := by
    rw [incomingPairlessCut_word]
    exact hm
  have h := packet9RouteB_ordinaryCutLocal_pairless D g j t.val U t.property
    (pairlessDegree t) α' μ' hμ' (complexMeasure_isFiniteMeasure_variation _) hm'
  change packet9RouteB_ordinaryCutLocal D g j U ⟨0,t.val⟩ α' μ' = _
  rw [h]
  have recast (v : SelectedScalarInputWord) (hv : v = carryWord he hf β) {d : ℕ}
      (h₁ : d = f) (h₂ : d = v.1.val) :
      receiverAlt
        (cast (congrArg (fun n => Fin n → Bool × Bool) h₂)
          (cast (congrArg (fun n => Fin n → Bool × Bool) h₁.symm) α))
        (cast (congrArg (fun n => Slots n 0 → Plane) h₂)
          (cast (congrArg (fun n => Slots n 0 → Plane) h₁.symm) μ))
        (fun γ p => if γ = v.2 then
          receiverLocal D (selectedPlaneDirections ∘ v.2) (U v.1.val 0 v.2 Fin.elim0) p
          else 0) =
      receiverAlt α μ (fun γ p => if γ = β then carryLocal D U β p else 0) := by
    subst v
    subst d
    rfl
  exact recast (t.val.1 0) (incomingPairlessCut_word he hf β) hdeg (pairlessDegree t)

/-- At a fixed field degree, the pairless part of the generated series is
the finite alternating sum of the incoming word Taylor polynomials. -/
theorem packet9RouteB_generatedPairlessLocal_hasSum
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    {f : ℕ} (he : Even f) (hf : 0 < f) (α : Fin f → Bool × Bool)
    (μ : Slots f 0 → Plane) (hμ : ∑ k, μ k = 0)
    (hm : ∀ (β : ReceiverLegs f) a b, Integrable (fun x => ‖x a - x b‖)
      (U f 0 β Fin.elim0).variation) :
    let Q := Σ r, FiniteWindowGroupedCutIndex r
    let K (q : Q) := finiteWindowGroupedCut q.2.1 q.2.2
    let A := {q : Q // (K q).degree = f}
    HasSum (fun q : {q : A // ¬ 0 < (K q.val).pairs} =>
      packet9RouteB_ordinaryCutLocal D g j U q.val.val
        (cast (congrArg (fun n => Fin n → Bool × Bool) q.val.property.symm) α)
        (cast (congrArg (fun n => Slots n 0 → Plane) q.val.property.symm) μ))
      (receiverAlt α μ (fun β p =>
        receiverLocal D (selectedPlaneDirections ∘ β) (U f 0 β Fin.elim0) p)) := by
  classical
  intro Q K A
  change HasSum (pairlessLocalRead D g j U α μ) (receiverAlt α μ (carryLocal D U))
  apply (Function.Injective.hasSum_iff (pairlessInclusion_injective he hf)
    (pairlessLocalRead_zero_off_range D g j U he hf α μ)).mp
  rw [← receiverAlt_sum_singleton α μ (carryLocal D U)]
  exact (hasSum_fintype _).congr_fun (fun β =>
    pairlessLocalRead_inclusion D g j U he hf α μ hμ β (hm β))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
