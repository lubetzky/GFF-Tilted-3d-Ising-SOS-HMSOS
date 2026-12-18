-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import TiltedIsing.Impl.RG.RouteBReferenceProjectedChildFactorial
import all TiltedIsing.Impl.RG.RouteBReferenceSeedProjection
import all TiltedIsing.Impl.RG.SelectedReceiverLocalReadouts
import TiltedIsing.Impl.RG.RouteBReferenceSelectedScalarSingletonContact
import TiltedIsing.Impl.RG.RouteBReferenceOrientedScalarRoots
import TiltedIsing.Impl.RG.RouteBReferenceAllOrderRun
import TiltedIsing.Impl.RG.RouteBReferenceSingletonZeroMomentum
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.Reference.NativeSeedTransfer

/-! # Positive-shell singleton read on the selected incoming receiver -/

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The incoming Fourier identity fixes the diagonal singleton value at
zero momentum on the supplied plane receiver and at its lattice contact. -/
theorem routeB_preparedSingleton_atZero_eq_latticeContact
    (D : AdaptedInfraredCutoffData) {K : KernelChart} (Q : Item5PrimitivePrefix K)
    (k : ℕ) {band : ℝ} (hb : 0 ≤ band) (B : SelectedPlaneWords)
    (hIncoming : Packet9RouteBPreparedIncomingOnBand D (k+1) band 2
      (Q.sourcePrepared (k+1)) (routeBReceiverAlternated B))
    (col : Fin 1 → Fin 3) (i : Fin 2) :
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    (packet7C3SeedPhysicalFactor D 2 : ℂ) *
      receiverAction D B col (planeColourOfLabel D ∘ α) 0 =
      Q.source (k+1) (0,col 0) i i := by
  intro α
  have hCharge : ∑ l, referenceFlavorCharge (α l) = 0 := by
    fin_cases i <;> ext w <;> fin_cases w <;> decide
  have hField : ∀ l : Fin 2, momentumNorm (D.A ((0 : Fin 2 → ℝ × ℝ) l)) <
      2 * infraredScale D.shell (k+1) := by
    intro l
    have hScale : 0 < infraredScale D.shell (k+1) :=
      div_pos D.shell.dStar.property (by positivity)
    simpa [momentumNorm] using (mul_pos (by norm_num : (0 : ℝ) < 2) hScale)
  have hAngular : referenceWickAngularMomentum (0 : Plane) = 0 := by
    simp [referenceWickAngularMomentum, referencePairCoordinates]
  have hSource : ∀ l : Fin 1, ‖referenceWickAngularMomentum ((0 : Fin 1 → Plane) l)‖ ≤ band := by
    simpa only [Pi.zero_apply, hAngular, norm_zero] using (fun _ : Fin 1 => hb)
  have hCons : (∑ l, infraredPhysicalMomenta D.shell.p α 0 l) +
      ∑ l : Fin 1, referenceWickAngularMomentum ((0 : Fin 1 → Plane) l) = 0 := by
    simp only [Pi.zero_apply, hAngular, Finset.sum_const_zero, add_zero, Fin.sum_univ_two]
    fin_cases i <;>
      simp [α, infraredPhysicalMomenta, infraredSignedMomentum, infraredLabelFlavor,
        jetBlackLabel, jetWhiteLabel]
  have hRec : InfraredReciprocalMomentum _ :=
    show InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p α 0 l) +
      ∑ l : Fin 1, referenceWickAngularMomentum ((0 : Fin 1 → Plane) l)) from
      ⟨0, 0, by rw [hCons]; simp <;> rfl⟩
  have hIn := hIncoming 2 1 (by decide) (by decide) (by decide)
    α 0 0 col hCharge hField hSource hRec
  dsimp only at hIn
  rw [ite_eq_left hCons] at hIn
  have hMom : Sum.elim (fun l : Fin 2 =>
      referenceWickCenterMomentum (jetLabelSign (α l) • ((0 : Fin 2 → ℝ × ℝ) l)))
      (0 : Fin 1 → Plane) = 0 := by
    funext l
    cases l <;> simp [referenceWickCenterMomentum_zero]
  rw [hMom] at hIn
  simp only [routeBReceiverAlternated] at hIn
  rw [routeB_projectedChildFactorial_cancel D B col α 0
    (fun β => complexMeasure_isFiniteMeasure_variation _)] at hIn
  simp only [Nat.factorial_one, Nat.cast_one, div_one] at hIn
  refine hIn.unique ((packet9RouteB_sourcePrepared_singleton_hasSum_atZero Q k (col 0) i i).congr_fun ?_)
  intro y
  simp only [List.ofFn_succ, List.ofFn_zero, Fin.prod_univ_one,
    Pi.zero_apply, hAngular]
  rfl

/-- The diagonal marked contact, including its field-exchange sign, matches
the incoming Fourier read of the same receiver at positive shells. -/
theorem routeB_preparedSingleton_atZero_eq_contact_of_incoming
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (k : ℕ) (hb : 0 ≤ band)
    (B : SelectedPlaneWords) (col : Fin 1 → Fin 3) (i : Fin 2) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g cL V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}).toPrimitive
    let c (r : Fin 3) (χ : Bool) := cL r (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    let α : Fin 2 → Fin 4 := ![jetBlackLabel i, jetWhiteLabel i]
    (‖nativeStepRatio D g (k+1)‖ ≤ 1/2) →
    Packet9RouteBPreparedIncomingOnBand D (k+1) band 2
      (Q.sourcePrepared (k+1)) (routeBReceiverAlternated B) →
    receiverAction D B col (planeColourOfLabel D ∘ α) 0 =
      receiverAction D (receiverContact D g c (k+1)) col (planeColourOfLabel D ∘ α) 0 := by
  classical
  intro D Z Q c α hz hIn
  let χ := decide (referenceLatticeOrientedFlavor D i = 0)
  let γ := nativePositionLocalPairColors χ
  let τ := Equiv.swap (0 : Fin 2) 1
  let e : CoefficientRgEdge := (0,col 0)
  let W := receiverContact D g c (k+1)
  have hCol : (fun _ : Fin 1 => e.2) = col := by
    funext l
    rw [Subsingleton.elim l 0]
  have hColour : planeColourOfLabel D ∘ α = γ ∘ τ := by
    funext l
    fin_cases l <;> simp [α, γ, τ, χ, planeColourOfLabel_black, planeColourOfLabel_white,
      packet7C3Chirality, nativePositionLocalPairColors]
  have hAtom := routeBOrientedTaylorRun_receiverContact_eq_auxiliary
    A band g cL V hfin (k+1) e i (nativeDivisor_ne_zero_of_stepRatio_le D g (k+1) hz)
  change W 2 1 (fun l => (γ l, JetMultiIndex.zero)) (fun _ => e.2) =
    VectorMeasure.dirac 0 (-Q.source (k+1) e i i /
      (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)) at hAtom
  rw [hCol] at hAtom
  have hSum (π : Equiv.Perm (Fin 2)) :
      (∑ δ : Fin 2 → JetMultiIndex,
        receiverLocal D (selectedPlaneDirections ∘ fun l => ((γ ∘ τ) (π l), δ (π l)))
          (W 2 1 (fun l => ((γ ∘ τ) (π l), δ (π l))) col)
          (0 : Slots 2 1 → Plane)) =
      W 2 1 (fun l => ((γ ∘ τ) (π l), JetMultiIndex.zero)) col Set.univ := by
    rw [Finset.sum_eq_single (fun _ : Fin 2 => JetMultiIndex.zero)]
    · simp [receiverLocal, ordinaryJetOrder, selectedPlaneDirections, JetMultiIndex.zero]
    · intro δ _ hδ
      have hOrder : ordinaryJetOrder
          (selectedPlaneDirections ∘ fun l => ((γ ∘ τ) (π l), δ (π l))) ≠ 0 := by
        intro h
        apply hδ
        funext l
        simpa only [Equiv.apply_symm_apply] using receiverOrderZero_jetZero _ h (π.symm l)
      simp only [receiverLocal, true_and, ite_eq_right hOrder]
    · simp
  have hPerm : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, τ} := by
    dsimp [τ]
    decide
  have hNot : (1 : Equiv.Perm (Fin 2)) ∉ ({τ} : Finset _) := by
    dsimp [τ]
    decide
  have hSwap : (γ ∘ τ) ∘ τ = γ := by
    funext l
    simp [τ, Function.comp_def]
  have hRev : W 2 1 (fun l => ((γ ∘ τ) l, JetMultiIndex.zero)) col Set.univ = 0 := by
    have h (η : Bool) : (fun l => γ (τ l)) ≠ nativePositionLocalPairColors η := by
      intro he
      have := congrArg (fun f : Fin 2 → Bool × Bool => (f 0).2) he
      simp [γ, τ, nativePositionLocalPairColors] at this
    simp [W, receiverContact, nativePositionPrescribedMarkedContacts]
    have ht := h true
    have hf := h false
    split_ifs <;> (first | contradiction | simp)
  have hContact :
      receiverAction D W col (planeColourOfLabel D ∘ α) 0 =
        Q.source (k+1) e i i /
          (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) := by
    rw [hColour, ← routeB_receiverLocalAction_singleton_eq_atZero D W col (γ ∘ τ) 0]
    unfold receiverLocalAction
    rw [receiverAlt_selectedJets]
    simp only [show ∀ π : Equiv.Perm (Fin 2),
      (0 : Slots 2 1 → Plane) ∘ Equiv.sumCongr π (Equiv.refl (Fin 1)) = 0 from fun _ => rfl,
      hSum, hPerm, Finset.sum_insert hNot, Finset.sum_singleton,
      Equiv.Perm.one_apply, hRev, mul_zero, zero_add]
    change (τ.sign : ℂ) * W 2 1 (fun l => (((γ ∘ τ) ∘ τ) l, JetMultiIndex.zero)) col Set.univ = _
    rw [hSwap, hAtom, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp [neg_div]
  have hRead := routeB_preparedSingleton_atZero_eq_latticeContact D Q k hb B hIn col i
  change (packet7C3SeedPhysicalFactor D 2 : ℂ) * receiverAction D B col (planeColourOfLabel D ∘ α) 0 =
    Q.source (k+1) e i i at hRead
  rw [packet7C3SeedPhysicalFactor_two] at hRead
  have hScale : (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_pos (packet7C3PositionScale_pos D)
      (packet7C3Parameters D).sqrtDisc_pos).ne'
  exact ((eq_div_iff hScale).2 (by rw [mul_comm]; exact hRead)).trans hContact.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
