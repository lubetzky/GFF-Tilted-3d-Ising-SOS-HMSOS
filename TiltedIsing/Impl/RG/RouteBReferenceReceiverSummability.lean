-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceContractedRegroup
import all TiltedIsing.Impl.RG.RouteBReferenceContractedReceiver
import all TiltedIsing.Impl.RG.RouteBReferenceContractedRegroup
import TiltedIsing.Impl.RG.SelectedReceivingHistorySeries
import TiltedIsing.Impl.RG.RouteBReferenceOrdinaryTaylorFibre
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Summability of the ordinary receiver at fixed field degree -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.RG TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem retainedCutReceiver_directionPerm
    {f n : ℕ} (D : AdaptedInfraredCutoffData) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (β : ReceiverLegs n) (d e : Fin n → List (Fin 2)) (V : VM n 0)
    (hd : ∀ k, (d k).Perm (e k)) :
    packet9RouteB_retainedCutReceiver D α μ β d V =
      packet9RouteB_retainedCutReceiver D α μ β e V := by
  classical
  unfold packet9RouteB_retainedCutReceiver
  split
  · apply congrArg (receiverAlt _ _)
    funext γ q
    split
    · exact ordinaryReceiverRemainder_directionPerm D d e hd V q
    · rfl
  · rfl

private theorem retainedCutReceiver_castWord {f : ℕ}
    (D : AdaptedInfraredCutoffData) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    {q q' : SectorWord 0} (h : q = q') (V : VM q.1 0) :
    packet9RouteB_retainedCutReceiver D α μ q.2.1 (selectedPlaneDirections ∘ q.2.1) V =
      packet9RouteB_retainedCutReceiver D α μ q'.2.1 (selectedPlaneDirections ∘ q'.2.1)
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) h) V) := by
  subst q'
  rfl

/-- At a fixed external field degree the all-degree engineering bound
pays both the Fourier phase and the first Taylor moment. The finitely
many ordered colour and derivative tags are summed after their fibres. -/
theorem packet9RouteB_retainedCutReceiver_summable_of_mass
    {I : Type*} [Countable I] {f : ℕ} (hf : 0 < f)
    (D : AdaptedInfraredCutoffData) (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (κ a R : ℝ) (hκ : 0 < κ) (ha : 0 < a) (hR : 0 < R)
    (p : I → SectorWord 0) (d : ∀ i, Fin (p i).1 → List (Fin 2)) (U : ∀ i, VM (p i).1 0)
    (hd : ∀ i l, (d i l).Perm (selectedPlaneDirections ((p i).2.1 l)))
    (hMass : nativeJetPlaneFamilyMass (fun i => (p i).1) κ a R R d U < ⊤) :
    Summable (fun i => packet9RouteB_retainedCutReceiver D α μ (p i).2.1 (d i) (U i)) := by
  classical
  let q (β : ReceiverLegs f) : SectorWord 0 := ⟨f,β,Fin.elim0⟩
  let word (i : I) := packet9RouteB_retainedCutReceiver D α μ (p i).2.1 (d i) (U i)
  let J := Σ β : ReceiverLegs f, p ⁻¹' {q β}
  let castRow (β : ReceiverLegs f) (i : p ⁻¹' {q β}) : VM f 0 :=
    cast (congrArg (fun y : SectorWord 0 => VM y.1 0) i.property) (U i.val)
  have hOrder (i : I) : ordinaryJetOrder (d i) =
      ordinaryJetOrder (selectedPlaneDirections ∘ (p i).2.1) :=
    Finset.sum_congr rfl fun l _ => (hd i l).length_eq
  let weight (t : SectorWord 0) := ENNReal.ofReal
    (a^t.1*(Real.sqrt R)^t.1*R^ordinaryJetOrder (selectedPlaneDirections ∘ t.2.1)/R^2)
  let cost (i : I) := weight (p i) *
    ∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U i).variation
  have hCost : (∑' i, cost i) < ⊤ := by
    unfold nativeJetPlaneFamilyMass at hMass
    simpa only [cost, weight, ← hOrder, Nat.add_zero] using hMass
  have hFibre (β : ReceiverLegs f) :
      Summable (fun i : p ⁻¹' {q β} => word i.val) := by
    let w (y : Pos f 0) := referencePlanar_steinerWeight κ (R • y)
    let : Nonempty (Slots f 0) := ⟨.inl ⟨0,hf⟩⟩
    let spatial (i : p ⁻¹' {q β}) := ∫⁻ y, w y ∂(castRow β i).variation
    have hRow (i : p ⁻¹' {q β}) : weight (q β) * spatial i = cost i.val := by
      have H (t : SectorWord 0) (h : p i.val = t) :
          weight t * (∫⁻ y, referencePlanar_steinerWeight κ (R • y)
            ∂(cast (congrArg (fun t : SectorWord 0 => VM t.1 0) h) (U i.val)).variation) = cost i.val := by
        subst t
        rfl
      exact H (q β) i.property
    have hSum : weight (q β) * (∑' i, spatial i) < ⊤ := by
      rw [← ENNReal.tsum_mul_left]
      simp_rw [hRow]
      exact (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective cost).trans_lt hCost
    have hWeight : 0 < weight (q β) := ENNReal.ofReal_pos.mpr (by positivity)
    have hSpace := ENNReal.lt_top_of_mul_ne_top_right hSum.ne hWeight.ne'
    obtain ⟨V,_,hSet⟩ := exists_receivingWord_of_weightedHistoryMass (castRow β) w
      (fun _ => referencePlanar_steinerWeight_one_le κ hκ.le _) _ hSpace.ne le_rfl
    have hRead := packet9RouteB_ordinaryRemainder_hasSum_of_setwise hf (packet7C3Parameters D)
      (packet7C3PositionScale_pos D) R κ hR hκ (selectedPlaneDirections ∘ β) (castRow β) V hSpace hSet
    have h := retainedCutReceiver_hasSum D α μ β _ (castRow β) V hRead
    refine (h.congr_fun fun i => ?_).summable
    unfold word
    rw [retainedCutReceiver_directionPerm D α μ _ _ _ _ (hd i.val)]
    exact retainedCutReceiver_castWord D α μ i.property (U i.val)
  let inject : J → I := fun i => i.2.val
  have hi : Function.Injective inject := by
    rintro ⟨β,i⟩ ⟨γ,j⟩ h
    change i.val = j.val at h
    have ht : q β = q γ := i.property.symm.trans ((congrArg p h).trans j.property)
    have hβ : β = γ := congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp ht).2)
    subst γ
    cases Subtype.ext h
    rfl
  have hz : ∀ i ∉ range inject, word i = 0 := by
    intro i hi'
    have hdegree : (p i).1 ≠ f := by
      intro h
      apply hi'
      let β := cast (congrArg ReceiverLegs h) (p i).2.1
      have hq : p i = q β := by
        have hCast (t : SectorWord 0) (h : t.1 = f) :
            t = q (cast (congrArg ReceiverLegs h) t.2.1) := by
          rcases t with ⟨n,γ,col⟩
          dsimp at h
          subst n
          have hc : col = Fin.elim0 := Subsingleton.elim _ _
          subst col
          rfl
        exact hCast (p i) h
      exact ⟨⟨β,⟨i,hq⟩⟩,rfl⟩
    simp only [word, packet9RouteB_retainedCutReceiver, dite_eq_right hdegree]
  have hJ : Summable (fun j : J => ‖word (inject j)‖) :=
    (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun β => (hFibre β).norm, (hasSum_fintype _).summable⟩
  exact ((Function.Injective.hasSum_iff hi hz).mp hJ.of_norm.hasSum).summable

/-- The spatial mass over the actual native parent tuples and retained
slots pays the contracted receiver over all logarithmic arities. -/
theorem packet9RouteB_nativeContractedReceiver_summable_of_mass
    {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
    (Y : NativePositionWords L) (hd : ∀ t k, (L.directions 0 t k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {f : ℕ} (hf : 0 < f)
    (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane)
    (κ a R : ℝ) (hκ : 0 < κ) (ha : 0 < a) (hR : 0 < R) :
    let tag := nativePositionGroupedWordIndex L hd
    let Q := Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (tag ∘ t)
    let K (x : Q) := finiteWindowGroupedCut (tag ∘ x.2.1) x.2.2.val
    let e (x : Q) (k : Fin (x.1+1)) := L.directions 0 (x.2.1 k)
    let A (x : Q) := (K x).coefficient (nativePositionShellGeometryP D g j) 0 (e x)
      (noSource x.1) (fun k => Y 0 (x.2.1 k)) (fun _ => 1) ((x.1+1 : ℂ)⁻¹)
    nativeJetPlaneFamilyMass (fun x => (K x).degree) κ a R R (fun x => (K x).directions (e x)) A < ⊤ →
    Summable (fun x : Q => packet9RouteB_nativeParentCutReceiver L Y hd D g j α μ x.2.1 x.2.2) := by
  intro tag Q K e A hMass
  let : Countable Q := inferInstanceAs
    (Countable (Σ r : ℕ, Σ t : Fin (r+1) → I 0, ContractedCut (tag ∘ t)))
  let β (x : Q) (l : Fin (K x).degree) : SelectedPlaneLeg :=
    let z := (K x).pick (.inr (.inr l))
    (tag (x.2.1 z.1)).2 z.2
  let p (x : Q) : SectorWord 0 := ⟨(K x).degree,β x,Fin.elim0⟩
  have hp (x : Q) (l : Fin (p x).1) :
      ((K x).directions (e x) l).Perm (selectedPlaneDirections ((p x).2.1 l)) := by
    let z := (K x).pick (.inr (.inr l))
    change (L.directions 0 (x.2.1 z.1) z.2).Perm
      (selectedPlaneDirections ((tag (x.2.1 z.1)).2 z.2))
    exact (List.perm_iff_count.mpr (receiverJet_counts _ _ (hd (x.2.1 z.1) z.2))).symm
  exact packet9RouteB_retainedCutReceiver_summable_of_mass hf D α μ κ a R hκ ha hR p _ A hp hMass

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
