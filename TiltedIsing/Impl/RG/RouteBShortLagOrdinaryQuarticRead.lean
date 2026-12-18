-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
import TiltedIsing.Impl.RG.RouteBReferenceProjectedChildFactorial
import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryContacts
import TiltedIsing.Impl.RG.JetKernelSymbolJets
import TiltedIsing.Impl.RG.JetKernelLocalReadout
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits
import TiltedIsing.Impl.RG.RouteBReferenceLocalizedQuarticRead
import TiltedIsing.Impl.Reference.PositionContactAtomReadout

/-! # The ordinary quartic receiver at zero momentum -/

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

private theorem bulk_quartic_zeroJet_eq_local
    (D : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint) (g : ℂ) (j : ℕ)
    (α : Fin 4 → Fin 4) (x : Fin 4 → Pt) :
    (bulk D ν g j).value 4 (fun i => (α i, JetMultiIndex.zero)) x =
      (JetKernel.localize D.shell.p (infraredScale D.shell j)
        ((packet7C3NativeOrdinaryHistory D g).localCoefficients j)).value 4 (fun i => (α i, JetMultiIndex.zero)) x := by
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let G := sourceRGIntegration D
    (criticalComplexShells D (packet7C3SelectedNativeRatios D g) true)
  let H := packet7C3NativeOrdinaryHistory D g
  let V := packet7C3SampledOrdinarySeed D (ν g) (1 + packet7C3SelectedNativeRatios D g 0)
  let a : Fin 4 → JetLeg := fun i => (α i, JetMultiIndex.zero)
  have hOrder : jetWordOrder a < 1 := by
    simp [a, jetWordOrder, JetMultiIndex.order, JetMultiIndex.zero]
  have hI := (G.irrelevantFlow_isIrrelevant D.shell H V j).2.2 a hOrder x
  change (G.flowInput D.shell H V j).value 4 a x = _
  rw [JetKernelIntegration.flowInput]
  change (JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).value
    4 a x + (G.irrelevantFlow D.shell H V j).value 4 a x = _
  rw [hI, add_zero]

/-- The ordinary incoming Fourier read at zero evaluates the prescribed local
quartic symbol on the same receiver, with the physical four-field factor. -/
theorem routeB_preparedQuartic_atZero_eq_latticeContact
    (D : AdaptedInfraredCutoffData) (g : ℝ) (j : ℕ) (band : ℝ)
    (ν : ℂ → OrdinaryEndpoint) (Q : SourceWord → Raw) (B : SelectedPlaneWords)
    (hQ : Q [] = (bulk D ν g j).value)
    (hIn : Packet9RouteBPreparedIncomingOnBand D j band 2 Q (routeBReceiverAlternated B))
    (α : Fin 4 → Fin 4) (hα : ∑ l, referenceFlavorCharge (α l) = 0) :
    (packet7C3SeedPhysicalFactor D 4 : ℂ) *
      receiverAction D B Fin.elim0 (planeColourOfLabel D ∘ α) 0 =
      (JetKernel.localize D.shell.p (infraredScale D.shell j)
        ((packet7C3NativeOrdinaryHistory D g).localCoefficients j)).symbol 3 α 0 := by
  have hScale : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hField : ∀ l : Fin 4, momentumNorm (D.A ((0 : Fin 4 → ℝ × ℝ) l)) <
      2 * infraredScale D.shell j := by
    intro l
    simpa [momentumNorm] using (mul_pos (by norm_num : (0 : ℝ) < 2) hScale)
  have hCons : ∑ l, infraredPhysicalMomenta D.shell.p α 0 l = 0 := by
    simpa only [infraredPhysicalMomenta, Pi.zero_apply, add_zero, jetWordMomentum] using
      referenceWordMomentum_eq_zero_of_flavorNeutral D.shell.p
        (fun l => (α l, JetMultiIndex.zero)) hα
  have hRec : InfraredReciprocalMomentum
      ((∑ l, infraredPhysicalMomenta D.shell.p α 0 l) +
        ∑ l, referenceWickAngularMomentum (Fin.elim0 l)) := by
    simp only [hCons, Finset.sum_of_isEmpty, add_zero]
    exact ⟨0,0,by simp <;> rfl⟩
  have h := hIn 4 0 (by decide) (by decide) (by decide) α 0 Fin.elim0 Fin.elim0 hα
    hField (fun l => l.elim0) hRec
  let e := nativeUVC3LatticeSlots 4 0 (by decide)
  have hPin (y : RGAnchoredPositionTuple 3) :
      (y.val ∘ e.symm) ∘ Sum.inl = y.val := by
    funext l
    exact congrArg y.val (Fin.ext rfl)
  have hP : Sum.elim (fun l : Fin 4 =>
      referenceWickCenterMomentum (jetLabelSign (α l) • ((0 : Fin 4 → ℝ × ℝ) l)))
      (Fin.elim0 : Fin 0 → Plane) = 0 := by
    funext l
    cases l with
    | inl l => simp [referenceWickCenterMomentum_zero]
    | inr l => exact l.elim0
  dsimp only at h
  simp only [Nat.add_zero, List.ofFn_zero, Finset.sum_of_isEmpty, Finset.prod_of_isEmpty,
    mul_one, add_zero, hCons, ite_true, hP, routeBReceiverAlternated] at h
  rw [routeB_projectedChildFactorial_cancel D B Fin.elim0 α 0
    (fun β => complexMeasure_isFiniteMeasure_variation _)] at h
  simp only [Nat.factorial_zero, Nat.cast_one, div_one] at h
  let s := infraredScale D.shell j
  let L := JetKernel.localize D.shell.p s ((packet7C3NativeOrdinaryHistory D g).localCoefficients j)
  have hL : L.FiniteAt 0 1 s := JetKernel.localize_finiteAt _ _ _ _ _
  refine h.unique ((finiteSymbolHasSum hL le_rfl one_pos hScale 2 α 0).congr_fun ?_)
  intro y
  rw [show ((y.2.val ∘ (nativeUVC3LatticeSlots 4 0 (by decide)).symm) ∘ Sum.inl) = y.2.val
    from hPin y.2, hQ, jetWordMultiplier_at_zero]
  by_cases hm : y.1 = (fun _ => JetMultiIndex.zero)
  · rw [hm, bulk_quartic_zeroJet_eq_local]
  · simp [hm]

private theorem receiverAction_atZero_permute
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords) {f m : ℕ}
    (col : Fin m → Fin 3) (α : Fin f → Bool × Bool) (σ : Equiv.Perm (Fin f)) :
    receiverAction D B col (α ∘ σ) 0 = (σ.sign : ℂ) * receiverAction D B col α 0 := by
  classical
  unfold receiverAction receiverAlt
  simp only [show ∀ π : Equiv.Perm (Fin f),
    (0 : Slots f m → Plane) ∘ Equiv.sumCongr π (Equiv.refl (Fin m)) = 0 from fun _ => rfl,
    Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => ?_
  have hsign : (σ.sign : ℂ) * ((σ * π).sign : ℂ) = (π.sign : ℂ) := by
    have h : σ.sign * (σ * π).sign = π.sign := by
      rw [← Equiv.Perm.sign_inv σ, ← map_mul, inv_mul_cancel_left]
    simpa only [Units.val_mul, Int.cast_mul] using congrArg (fun z : ℤˣ => ((z : ℤ) : ℂ)) h
  apply Finset.sum_congr rfl
  intro β _
  simp only [show (Equiv.mulLeft σ) π = σ * π from rfl, ← mul_assoc, hsign]
  rfl

private theorem receiverAction_atZero_eq_zero_of_repeated
    (D : AdaptedInfraredCutoffData) (B : SelectedPlaneWords) {f m : ℕ}
    (col : Fin m → Fin 3) (α : Fin f → Bool × Bool) (hα : ¬ Function.Injective α) :
    receiverAction D B col α 0 = 0 := by
  classical
  obtain ⟨i, k, heq, hik⟩ : ∃ i k, α i = α k ∧ i ≠ k := by
    simpa [Function.Injective] using hα
  let τ := Equiv.swap i k
  have he : α ∘ τ = α := by
    funext l
    by_cases hi : l = i
    · subst l
      simpa [τ] using heq.symm
    by_cases hk : l = k
    · subst l
      simpa [τ] using heq
    · simp [τ, Equiv.swap_apply_of_ne_of_ne hi hk]
  have h := receiverAction_atZero_permute D B col α τ
  rw [he, Equiv.Perm.sign_swap hik] at h
  push_cast at h
  linear_combination h / 2

private theorem quarticPlaneColour_eq_even_perm (D : AdaptedInfraredCutoffData) :
    ∃ π : Equiv.Perm (Fin 4), planeColourOfLabel D = nativePositionLocalQuarticColors ∘ π ∧
      π.sign = 1 := by
  let F := referenceLatticeOrientedFlavor D
  have hFInj : Function.Injective F :=
    (show Function.Involutive F from referenceLatticeOrientedFlavor_involutive D).injective
  have hEven (a b c d : Fin 4) (hab : a ≠ b) (hcd : c ≠ d) :
      ((Equiv.swap a b) * (Equiv.swap c d)).sign = 1 := by
    simp [map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hcd]
  have hF : ∀ i : Fin 2, F i = 0 ∨ F i = 1 := by
    intro i
    omega
  obtain h0 | h0 := hF 0
  · have h1 : F 1 = 1 := by
      have hne : F 0 ≠ F 1 := hFInj.ne (by decide)
      omega
    refine ⟨Equiv.swap 0 1 * Equiv.swap 2 3, ?_, hEven 0 1 2 3 (by decide) (by decide)⟩
    funext l
    fin_cases l <;>
      simp [planeColourOfLabel, packet7C3NativeModeChirality,
        packet7C3NativeModeColour, infraredLabelFlavor, nativePositionLocalQuarticColors,
        Equiv.swap_apply_def, show referenceLatticeOrientedFlavor D 0 = 0 from h0,
        show referenceLatticeOrientedFlavor D 1 = 1 from h1]
  · have h1 : F 1 = 0 := by
      have hne : F 0 ≠ F 1 := hFInj.ne (by decide)
      omega
    refine ⟨Equiv.swap 0 3 * Equiv.swap 1 2, ?_, hEven 0 3 1 2 (by decide) (by decide)⟩
    funext l
    fin_cases l <;>
      simp [planeColourOfLabel, packet7C3NativeModeChirality,
        packet7C3NativeModeColour, infraredLabelFlavor, nativePositionLocalQuarticColors,
        Equiv.swap_apply_def, show referenceLatticeOrientedFlavor D 0 = 1 from h0,
        show referenceLatticeOrientedFlavor D 1 = 0 from h1]

private theorem receiverQuarticContact_canonical_atZero
    (D : AdaptedInfraredCutoffData) (g : ℝ) (c : Fin 3 → Bool → ℂ) (j : ℕ) :
    receiverAction D (receiverContact D g c j) Fin.elim0 (planeColourOfLabel D) 0 =
      packet7C3ComplexQuartic D j g / (packet7C3Parameters D).sqrtDisc ^ 2 := by
  classical
  obtain ⟨π, hπ, hsign⟩ := quarticPlaneColour_eq_even_perm D
  rw [hπ, receiverAction_atZero_permute, hsign]
  simp only [Units.val_one, Int.cast_one, one_mul]
  change receiverAction D (receiverContact D g 0 j) Fin.elim0 nativePositionLocalQuarticColors 0 = _
  rw [packet9RouteB_receiverContactAction_quartic]
  rw [Finset.sum_eq_single 1]
  · simp [nativePositionPrescribedOrdinaryContacts, packet7C3NativeOrdinaryHistory_quartic_eq]
  · intro σ _ hσ
    have hne : nativePositionLocalQuarticColors ∘ σ ≠ nativePositionLocalQuarticColors := by
      intro he
      apply hσ
      apply Equiv.ext
      intro l
      exact nativePositionLocalQuarticEquiv.injective (congrFun he l)
    simp [nativePositionPrescribedOrdinaryContacts, hne]
  · simp

/-- The selected ordinary incoming Fourier identity fixes the receiver's
quartic contact at every depth. Both reads use the identical sampled bulk
and the same normalized plane field convention. -/
theorem routeB_preparedQuarticContact_of_incoming
    (A : AdaptedInfraredCutoffData) (band g : ℝ) (cL : Fin 3 → Fin 2 → ℂ)
    (V : RouteBReferenceOrders) (hfin) (j : ℕ) (B : SelectedPlaneWords)
    (α : Fin 4 → Bool × Bool) :
    let D := physicalNativeShellChart A
    let Z := packet9RouteBReferenceAllOrderTaylorRun A band g cL V hfin
    let Q := (routeBRestoreInitialOrdinaryQuartic A g {Z with source := -Z.source}).toPrimitive
    let c (r : Fin 3) (χ : Bool) := cL r (referenceLatticeOrientedFlavor D (if χ then 0 else 1))
    (∀ k, 1 + routeBReferenceIncoming D g k ≠ 0) →
    Packet9RouteBPreparedIncomingOnBand D j band 2 (Q.sourcePrepared j) (routeBReceiverAlternated B) →
    receiverAction D B Fin.elim0 α 0 =
      receiverAction D (receiverContact D g c j) Fin.elim0 α 0 := by
  classical
  intro D Z Q c hz hIn
  by_cases ha : Function.Injective α
  · let e := Equiv.ofBijective (planeColourOfLabel D)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨planeColourOfLabel_injective D, by simp⟩)
    let σ : Equiv.Perm (Fin 4) := (Equiv.ofBijective α
      ((Fintype.bijective_iff_injective_and_card α).mpr ⟨ha, by simp⟩)).trans e.symm
    have hα : α = planeColourOfLabel D ∘ σ := by
      funext l
      exact (e.apply_symm_apply (α l)).symm
    rw [hα, receiverAction_atZero_permute, receiverAction_atZero_permute]
    congr 1
    have hCharge : ∑ l : Fin 4, referenceFlavorCharge (id l) = 0 := by
      funext l
      fin_cases l <;> decide
    have hQ := (packet9RouteB_allOrderOrdinary_eq_bulk_of_ratio A band g cL V hfin hz j).1
    have hRead := routeB_preparedQuartic_atZero_eq_latticeContact D g j band _ _ B hQ hIn id hCharge
    rw [Function.comp_id, JetKernel.localize_quartic_symbol, packet7C3NativeOrdinaryHistory_quartic_eq,
      packet7C3SeedPhysicalFactor_four, ← (packet7C3Parameters D).sqrtDisc_sq, Complex.ofReal_pow,
      mul_comm] at hRead
    rw [receiverQuarticContact_canonical_atZero]
    exact (eq_div_iff (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
      (packet7C3Parameters D).sqrtDisc_pos.ne'))).2 hRead
  · rw [receiverAction_atZero_eq_zero_of_repeated D B Fin.elim0 α ha,
      receiverAction_atZero_eq_zero_of_repeated D _ Fin.elim0 α ha]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
