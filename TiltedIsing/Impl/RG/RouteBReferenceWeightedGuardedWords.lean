-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceWeightedReceiverLoop
public import TiltedIsing.Impl.RG.RouteBReferenceGuardedReceiverExpansion
import TiltedIsing.Impl.RG.RouteBTailPeriod
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead

/-! # The weighted Item 5 loop in the sorted datum comparison -/

public section

open Classical MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The Item 5 list of ordered source slots as one dependent equivalence. -/
@[expose] def routeBItem5OrderedKeep {r m : ℕ} (owner : Fin m → Fin r) :
    Fin m ≃ Σ v, Fin (item5AllocationSlots owner v).length :=
  (Equiv.sigmaFiberEquiv owner).symm.trans
    (Equiv.sigmaCongrRight fun v => (item5AllocationSlotsEquiv owner v).symm)

/-- The child order inherited from Item 5 is the order of the original source slots. -/
theorem routeBItem5OrderedKeep_strictMono {r m : ℕ} (owner : Fin m → Fin r) (v : Fin r) :
    StrictMono (fun l => (routeBItem5OrderedKeep owner).symm ⟨v,l⟩) :=
  packet9_item5AllocationSlots_strictMono owner v

private theorem receiverAction_cast
    {n f m : ℕ} (h : n = f) (D : AdaptedInfraredCutoffData)
    (U : SelectedPlaneWords) (col : Fin m → Fin 3)
    (γ : Fin n → Bool × Bool) (μ : Slots n m → Plane) :
    receiverAction D U col (γ ∘ finCongr h.symm)
      (μ ∘ Equiv.sumCongr (finCongr h.symm) (Equiv.refl (Fin m))) =
      receiverAction D U col γ μ := by
  subst f
  apply congrArg (receiverAction D U col γ)
  funext l
  rcases l with l | l <;> rfl

/-- The actual weighted allocated Item 5 contraction expands into the rows
used by the fixed-word datum sum. The one inverse factorial for each child
appears outside the word and permutation sum. -/
theorem routeB_weightedAllocatedPreparedLoop_eq_guardedWordSum
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ < 1)
    (B : SelectedPlaneWords) {r m : ℕ} (L : JetKernelOneStepColorDatum (r+1))
    (owner : Fin m → Fin (r+1)) (ext : Equiv.Perm (Fin L.external)) (τ : Equiv.Perm (Fin L.pairs))
    (ω : Fin L.pairs → Fin 2)
    (hc : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤)
    (α : Fin L.external → Fin 4) (u : Fin L.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) :
    let D := physicalNativeShellChart D₀
    let A := L.family
    let n v := (item5AllocationSlots owner v).length
    let U : SelectedPlaneWords := fun f k β c =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    let W := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (∏ v, ((n v).factorial : ℂ)) *
      (((L.external.factorial : ℂ)⁻¹ * (ext.sign : ℂ)) * (jetKernelOneStepDatumNormalization A * A.wickSign))
    W * routeBAllocatedPreparedLoop D (nativeStepRatio D g) j U L owner τ ω hc (α ∘ ext) (u ∘ ext) η col =
      ((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (∏ v, ((L.degree v+2).factorial : ℂ)⁻¹) * (packet7C3SeedPhysicalFactor D L.external : ℂ)) *
      ∑ i : ∀ v, Equiv.Perm (Fin (L.degree v+2)) × ReceiverLegs (L.degree v+2),
        routeB_latticeGuardedMatchingTerm D g j L (fun v => (i v).2) (fun v => (i v).1.symm)
          (routeBItem5OrderedKeep owner) ext (α ∘ ext) (u ∘ ext) η B col τ ω := by
  intro D A n U W
  have hSum := routeB_connectedLatticeLoop_eq_sum_guardedWords D₀ g j hz L
    (routeBItem5OrderedKeep owner) ext (α ∘ ext) (u ∘ ext) η B col τ ω hc
  dsimp only at hSum
  have hw := routeB_weightedAllocatedPreparedLoop_eq_receiverActions D (nativeStepRatio D g) j B
    L owner ext τ ω hc α u η col
  dsimp only at hw
  rw [hw, ← hSum]
  have hDegrees : (∏ v, (((A.words v).length).factorial : ℂ)⁻¹) =
      ∏ v, ((L.degree v+2).factorial : ℂ)⁻¹ :=
    Finset.prod_congr rfl fun v _ => by rw [show (A.words v).length = L.degree v+2 from L.length v]
  rw [hDegrees]
  let G := diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex τ hc
  let a := A.wickCenterCharges τ D.shell.p ω (α ∘ ext) (u ∘ ext) +
    fun v => referenceWickCenterMomentum (∑ l, if owner l = v then η l else 0)
  let X := {i : Fin L.pairs // i ∉ Set.range G.parentLine} → ReferenceSamplingPlane
  let raw v := routedSlotLabels τ ω (α ∘ ext) ∘ (A.words v).get
  let valid v := L.mask v (fun l => (raw v l, JetMultiIndex.zero)) ∧
    (∑ l, referenceFlavorCharge (raw v l)) = 0
  let child (v : Fin (r+1)) (k : X) : Slots (A.words v).length (n v) → Plane :=
    Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (raw v l) •
      (routedSlotMomenta τ (referenceWickAngularMomentum ∘ G.routeMomenta a k) (u ∘ ext)
        ((A.words v).get l))))
      (fun l => referenceWickCenterMomentum (η ((item5AllocationSlotsEquiv owner v) l).val))
  let line (k : X) := ∏ i, criticalComplexShells D (nativeStepRatio D g) true j (ω i)
    (referenceWickAngularMomentum (G.routeMomenta a k i))
  let I₁ := ∫ k : X, line k * ∏ v, if valid v then receiverAction D B
    (fun l => col ((item5AllocationSlotsEquiv owner v) l).val)
    (planeColourOfLabel D ∘ raw v) (child v k) else 0
  let I₂ := ∫ k : X, line k * ∏ v, if valid v then receiverAction D B
    (fun l => col ((item5AllocationSlotsEquiv owner v) l).val)
    ((planeColourOfLabel D ∘ raw v) ∘ finCongr (L.length v).symm)
    (child v k ∘ Equiv.sumCongr (finCongr (L.length v).symm) (Equiv.refl (Fin (n v)))) else 0
  have hI : I₁ = I₂ := by
    unfold I₁ I₂
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro k
    apply congrArg (line k * ·)
    refine Finset.prod_congr rfl fun v _ => ?_
    by_cases hv : valid v
    · rw [ite_eq_left hv, ite_eq_left hv]
      exact (receiverAction_cast (L.length v) D B _ _ _).symm
    · rw [ite_eq_right hv, ite_eq_right hv]
  let weight := ((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
    (∏ v, ((L.degree v+2).factorial : ℂ)⁻¹) *
    ((packet7C3SeedPhysicalFactor D L.external : ℂ) *
      ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r *
        (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ L.pairs))) *
    (A.wickSign * (τ.sign : ℂ) * (ext.sign : ℂ))
  calc
    _ = weight * I₁ := by
      apply congrArg (weight * ·)
      unfold I₁
      simp only [volume_pi]
      apply routeB_loopIntegral_eq_of_same_integrand
      funext k
      apply congrArg (line k * ·)
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : valid v <;> simp only [valid, raw] at hv ⊢
      · rw [ite_eq_left hv, ite_eq_left hv]
        rfl
      · rw [ite_eq_right hv, ite_eq_right hv]
    _ = weight * I₂ := congrArg (weight * ·) hI
    _ = _ := by
      let outer := ((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
        (∏ v, ((L.degree v+2).factorial : ℂ)⁻¹) * (packet7C3SeedPhysicalFactor D L.external : ℂ))
      let sign := A.wickSign * (τ.sign : ℂ) * (ext.sign : ℂ)
      let c := ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ r *
        (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ L.pairs)
      change weight * I₂ = outer * (sign * c * _)
      have hReassoc (z : ℂ) : outer * (sign * c * z) = weight * z := by
        dsimp only [outer, sign, c, weight]
        ac_rfl
      rw [hReassoc]
      apply congrArg (weight * ·)
      unfold I₂
      simp only [volume_pi]
      apply routeB_loopIntegral_eq_of_same_integrand
      funext k
      apply congrArg (line k * ·)
      refine Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : valid v <;> simp only [valid, raw] at hv ⊢
      · rw [ite_eq_left hv, ite_eq_left hv]
        apply congrArg (receiverAction D B _ _)
        funext l
        rcases l with l | l <;> rfl
      · rw [ite_eq_right hv, ite_eq_right hv]

/-- A lattice word that fails flavour neutrality or disagrees with the datum's
complemented polarity contributes zero to its expanded matching sum. -/
theorem routeB_latticeGuardedMatchingTerm_eq_zero_of_wordGuard
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) {r m : ℕ} {src : Fin (r+1) → ℕ}
    (L : JetKernelOneStepColorDatum (r+1)) (legs : ∀ v, Fin (L.degree v+2) → SelectedPlaneLeg)
    (π : ∀ v, Equiv.Perm (Fin (L.degree v+2))) (keep : Fin m ≃ Σ v, Fin (src v))
    (ext : Equiv.Perm (Fin L.external)) (α : Fin L.external → Fin 4)
    (u : Fin L.external → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (U : SelectedPlaneWords)
    (col : Fin m → Fin 3) (τ : Equiv.Perm (Fin L.pairs)) (ω : Fin L.pairs → Fin 2)
    (h : ¬ ∀ v, (∀ l, L.color v l = !(legs v (π v l)).1.2) ∧
      PlaneFlavourNeutral D (Prod.fst ∘ legs v)) :
    routeB_latticeGuardedMatchingTerm D g j L legs π keep ext α u η U col τ ω = 0 := by
  unfold routeB_latticeGuardedMatchingTerm
  dsimp only
  split
  · split
    · rename_i hWord
      exfalso
      apply h
      intro v
      let lab := routedSlotLabels τ ω α ∘ (L.family.words v).get
      exact (routeB_orderedWordMask_neutral_iff D L v (π v) (Prod.fst ∘ legs v) lab
        (fun l => ((hWord v).1 l).symm)).mp (hWord v).2
    · rfl
  · rfl

/-- The allocated Item 5 matching sum equals the guarded expansion over all
ordered words and local permutations, at each exterior ordering. -/
theorem routeB_weightedAllocatedMatchingSum_eq_guardedWordSum
    (D₀ : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (hz : ‖nativeStepRatio (physicalNativeShellChart D₀) g j‖ < 1)
    (B : SelectedPlaneWords) {r m : ℕ} (L : JetKernelOneStepColorDatum (r+1))
    (owner : Fin m → Fin (r+1)) (ext : Equiv.Perm (Fin L.external))
    (α : Fin L.external → Fin 4) (u : Fin L.external → ℝ × ℝ)
    (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3) :
    let D := physicalNativeShellChart D₀
    let n v := (item5AllocationSlots owner v).length
    let U : SelectedPlaneWords := fun f k β c =>
      ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
        (B f k (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) c).map
          (fun x => x ∘ Sum.map π.symm id)
    let W := (((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (∏ v, ((n v).factorial : ℂ)) *
      (((L.external.factorial : ℂ)⁻¹ * (ext.sign : ℂ)) *
        (jetKernelOneStepDatumNormalization L.family * L.family.wickSign))
    let C := ((((r+1).factorial : ℂ)⁻¹ * (m.factorial : ℂ)⁻¹) *
      (∏ v, ((L.degree v+2).factorial : ℂ)⁻¹) * (packet7C3SeedPhysicalFactor D L.external : ℂ))
    W * (∑ τ : Equiv.Perm (Fin L.pairs),
      if hc : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤ then
        ∑ ω, routeBAllocatedPreparedLoop D (nativeStepRatio D g) j U L owner τ ω hc (α ∘ ext) (u ∘ ext) η col
      else 0) =
      C * ∑ π : ∀ v, Equiv.Perm (Fin (L.degree v+2)),
        ∑ β : ∀ v, ReceiverLegs (L.degree v+2),
        ∑ τ, ∑ ω, routeB_latticeGuardedMatchingTerm D g j L β π
          (routeBItem5OrderedKeep owner) ext (α ∘ ext) (u ∘ ext) η B col τ ω := by
  intro D n U W C
  let P := ∀ v, Equiv.Perm (Fin (L.degree v+2))
  let F := ∀ v, ReceiverLegs (L.degree v+2)
  let e : P × F ≃ (∀ v, Equiv.Perm (Fin (L.degree v+2)) × ReceiverLegs (L.degree v+2)) :=
    ⟨fun a v => ((a.1 v).symm, a.2 v), fun a => (fun v => (a v).1.symm, fun v => (a v).2),
      fun a => Prod.ext (funext fun _ => Equiv.symm_symm _) rfl,
      fun a => funext fun v => Prod.ext (Equiv.symm_symm _) rfl⟩
  let read (i : P × F) := fun τ ω => routeB_latticeGuardedMatchingTerm D g j L i.2 i.1
    (routeBItem5OrderedKeep owner) ext (α ∘ ext) (u ∘ ext) η B col τ ω
  have hEach (τ : Equiv.Perm (Fin L.pairs)) :
      W * (if hc : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤ then
        ∑ ω, routeBAllocatedPreparedLoop D (nativeStepRatio D g) j U L owner τ ω hc (α ∘ ext) (u ∘ ext) η col
        else 0) = C * ∑ ω : Fin L.pairs → Fin 2, ∑ i : P × F, read i τ ω := by
    by_cases hc : (diracWickContractionGraph L.family.blackVertex L.family.whiteVertex τ).reachableSetoid = ⊤
    · rw [dite_eq_left hc, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have h := routeB_weightedAllocatedPreparedLoop_eq_guardedWordSum D₀ g j hz B L owner ext τ ω hc α u η col
      refine h.trans (congrArg (C * ·) ?_)
      symm
      apply Fintype.sum_equiv e
      intro i
      have hπ : (fun v => (e i v).1.symm) = i.1 := funext fun v => Equiv.symm_symm _
      rw [hπ]
      rfl
    · rw [dite_eq_right hc, mul_zero]
      have hZero (i : P × F) (ω : Fin L.pairs → Fin 2) : read i τ ω = 0 := by
        unfold read routeB_latticeGuardedMatchingTerm
        rw [dite_eq_right hc]
      simp only [hZero, Finset.sum_const_zero, mul_zero]
  rw [Finset.mul_sum]
  simp_rw [hEach]
  rw [← Finset.mul_sum]
  apply congrArg (C * ·)
  have hSwap (τ : Equiv.Perm (Fin L.pairs)) :
      (∑ ω : Fin L.pairs → Fin 2, ∑ i : P × F, read i τ ω) =
        ∑ i : P × F, ∑ ω : Fin L.pairs → Fin 2, read i τ ω := Finset.sum_comm
  simp_rw [hSwap]
  rw [Finset.sum_comm]
  exact Fintype.sum_prod_type _

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
