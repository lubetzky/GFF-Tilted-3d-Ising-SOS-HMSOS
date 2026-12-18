-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceOrderedFieldReciprocal
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedSingletonFourier
import TiltedIsing.Impl.RG.RouteBReferenceSelectedFourierGuards
import TiltedIsing.Impl.RG.RouteBReferencePinnedNeutral
import TiltedIsing.Impl.RG.RouteBReferenceOrientedPairing
import TiltedIsing.Impl.RG.RouteBReferenceDiagonalMarginal
import Mathlib.Tactic

/-! # Nonzero reciprocal transfers of the prepared sourced successor -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

private theorem sourcedReceiving_hasSum_of_nonexceptional
    {D : KernelChart} (Q : Item5PrimitivePrefix D) (j : ℕ) {I : Type*} {f m : ℕ}
    (e : I → SourceWord) (hLen : ∀ i, (e i).length = m) (hm : 0 < m)
    (hOrder : f ≠ 2 ∨ m ≠ 1) (a : I → Fin f → JetLeg)
    (x : I → Fin f → Pt) (test : I → ℂ) {z : ℂ}
    (hSum : HasSum (fun i => orderedField (Q.paired j) (Q.sourcePrepared j) (e i)
      f (a i) (x i) * test i) z) :
    HasSum (fun i => Q.sourcePrepared (j+1) (e i) f (a i) (x i) * test i)
      (((1 + (Q.history (j+1)).2)⁻¹) ^ (f/2) * z) := by
  refine (hSum.mul_left _).congr_fun fun i => ?_
  have hPoint : Q.sourcePrepared (j+1) (e i) f (a i) (x i) =
      ((1 + (Q.history (j+1)).2)⁻¹) ^ (f/2) *
        orderedField (Q.paired j) (Q.sourcePrepared j) (e i) f (a i) (x i) := by
    have h := hLen i
    rcases he : e i with _ | ⟨u, _ | ⟨v,w⟩⟩
    · simp [he] at h
      omega
    · have hm₁ : m = 1 := by simpa [he] using h.symm
      exact Q.sourcePrepared_succ_singleton_of_degree_ne_two j u
        (hOrder.resolve_right (not_not_intro hm₁)) (a i) (x i)
    · rw [Q.routeB_sourcePrepared_succ_of_two_le_length j _ (by simp)]
      rfl
  rw [hPoint, mul_assoc]

/-- At every positive source order the actual selected receiving word
has zero Fourier sum at a nonzero reciprocal transfer. This includes
the singleton bilinear with its restored Fourier contact. -/
theorem packet9RouteB_selectedSourcedReciprocal_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ band : ℝ, 0 < band → 2*band < Real.pi →
      ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let A := movingNativeChart (P.O i.1 i.2)
        let D := packet7C3SelectedChart P i
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        let Z := packet9RouteBReferenceAllOrderTaylorRun A band g c F hfin
        let Q := (routeBRestoreInitialOrdinaryQuartic A g { Z with source := -Z.source }).toPrimitive
        (∀ k, ‖nativeStepRatio D g k‖ ≤ 1/2) →
        ∀ (j M : ℕ) (B : SelectedPlaneWords),
          Packet9RouteBPreparedIncomingOnBand D j band M (Q.sourcePrepared j) B →
          ∀ {f m : ℕ} (hf : 2 ≤ f), Even f → 0 < m → m ≤ M →
          ∀ (α : Fin f → Fin 4) (u : Fin f → ℝ × ℝ) (η : Fin m → ℝ × ℝ) (col : Fin m → Fin 3),
          (∑ l, referenceFlavorCharge (α l)) = 0 →
          (∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell (j+1)) →
          (∀ l, ‖η l‖ ≤ band) →
          let total := (∑ l, infraredPhysicalMomenta D.shell.p α u l) + ∑ l, η l
          InfraredReciprocalMomentum total → total ≠ 0 →
          let I := (Fin f → JetMultiIndex) × RGAnchoredPositionTuple (f+m-1)
          let x (y : I) := y.2.val ∘ (nativeUVC3LatticeSlots f m hf).symm
          let e (y : I) := List.ofFn (fun l => (selectedPatchFourierCoord (x y (.inr l)),col l))
          let a (y : I) (l : Fin f) := (α l,y.1 l)
          let test (y : I) := (jetSymbolPhase α u (x y ∘ Sum.inl) * jetWordMultiplier α y.1 u) *
            ∏ l, o4WardSamplingPhase (η l) (rgIntegerDisplacement (x y (.inr l)))
          HasSum (fun y => Q.sourcePrepared (j+1) (e y) f (a y) (x y ∘ Sum.inl) * test y) 0 := by
  obtain ⟨S₀,hS₀,H₀⟩ := packet9RouteB_selectedFixedPriceSectors_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁,hS₁,H₁⟩ := packet9RouteB_selectedFourierGuards_of_proposition10 support hsupport hPrinted
  obtain ⟨S₂,hS₂,H₂⟩ := packet9RouteB_selectedSingletonFourier_of_proposition10 support hsupport hPrinted
  refine ⟨min S₀ (min S₁ S₂),lt_min hS₀ (lt_min hS₁ hS₂),?_⟩
  intro W b s P hs band hBand hPi
  obtain ⟨κ,ρ,Ci,Cg,Cp,n,δ₀,hκ,hρ,hCi,hCg,_,hδ₀,hGram,hSmall,hSectors⟩ :=
    H₀ P (hs.trans (min_le_left ..)) band hBand hPi
  obtain ⟨δ₁,hδ₁,hGuard⟩ := H₁ P (hs.trans ((min_le_right ..).trans (min_le_left ..))) band hBand hPi
  obtain ⟨δ₂,hδ₂,hSingleton⟩ := H₂ P (hs.trans ((min_le_right ..).trans (min_le_right ..))) band hBand hPi
  refine ⟨min δ₀ (min δ₁ δ₂),lt_min hδ₀ (lt_min hδ₁ hδ₂),?_⟩
  intro i g hg A D F hfin c hF Z Q hz j M B hIncoming f m hf he hm hM α u η col
    hNeutral hu hη total hRec hNonzero I x e a test
  have hRatio (k : ℕ) : 1 + routeBReferenceIncoming D g k ≠ 0 := by
    cases k with
    | zero => simp [routeBReferenceIncoming]
    | succ k =>
      change 1 + nativeStepRatio D g (k+1) ≠ 0
      intro h
      have hh : nativeStepRatio D g (k+1) = -1 := eq_neg_of_add_eq_zero_right h
      have hb := hz (k+1)
      rw [hh, norm_neg, norm_one] at hb
      norm_num at hb
  have hQ : Q = (packet9RouteBReferenceAllOrderRun A band g (-c) F hfin).toPrimitive :=
    congrArg Item5PrescribedExpansion.toPrimitive
      (packet9RouteBReferenceAllOrderRun_negatedContacts A band g c F hfin)
  have hPair : Q.paired j = sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j) := by
    rw [hQ]
    exact (routeBOrientedTaylorRun_paired_eq_nativeShell A band g (-c) F hfin j (hRatio j)).1
  have hRaw : ∀ w n (a : Fin n → JetLeg) x, (∑ l, referenceFlavorCharge (a l).1) ≠ 0 →
      Q.sourcePrepared j w n a x = 0 := by
    rw [hQ]
    exact packet9RouteBReferenceAllOrderRun_prepared_neutral A band g (-c) F hfin
      (fun f m hf χ α ω => RouteBReferenceOrders.neutral_of_pinnedViaUV hF f m hf χ α ω) hRatio j
  obtain ⟨⟨hBounds⟩,hCov,hSector,hOrd,_⟩ :=
    hSectors i g (hg.trans_le (min_le_left ..)) F hfin c hF j
  have hLine := (hGuard i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..))) F hfin c hF).2 j
  have hSum := packet9RouteB_orderedFieldFourier_hasSum_zero_of_nonzeroReciprocal
    D (nativeStepRatio D g) j M band ((hz j).trans_lt (by norm_num)) B hCov
    hf he α u η col hNeutral hM hu hη hRaw hIncoming hκ.le hρ hCi.le hCg hGram hSmall
    hSector hOrd (hPair ▸ hBounds) hLine hRec hNonzero
  rw [← hPair] at hSum
  by_cases hExceptional : f = 2 ∧ m = 1
  · obtain ⟨rfl,rfl⟩ := hExceptional
    have hRec' : InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p α u l) + η 0) := by
      simpa only [total, Fin.sum_univ_one] using hRec
    obtain ⟨hUntrimmed,hPrepared⟩ :=
      hSingleton i g (hg.trans_le ((min_le_right ..).trans (min_le_right ..))) F hfin c hF j
        (col 0) α u (η 0) hNeutral hu hRec'
    have hBoth : ∃ z, HasSum (fun y : I => orderedField (Q.paired j) (Q.sourcePrepared j)
        (e y) 2 (a y) (x y ∘ Sum.inl) * test y) z ∧
      HasSum (fun y : I => Q.sourcePrepared (j+1) (e y) 2 (a y) (x y ∘ Sum.inl) * test y)
        ((1 + (Q.history (j+1)).2)⁻¹ * z) := by
      refine ⟨_,hUntrimmed.congr_fun fun y => ?_,hPrepared.congr_fun fun y => ?_⟩ <;>
        simp only [I, x, e, a, test, Fin.prod_univ_one, List.ofFn_succ, List.ofFn_zero, mul_assoc] <;> rfl
    obtain ⟨z,hz₁,hz₂⟩ := hBoth
    rw [hz₁.unique hSum, mul_zero] at hz₂
    exact hz₂
  · have hn : f ≠ 2 ∨ m ≠ 1 := by simpa only [not_and_or] using hExceptional
    have h := sourcedReceiving_hasSum_of_nonexceptional Q j e (fun _ => List.length_ofFn) hm hn a
      (fun y => x y ∘ Sum.inl) test hSum
    simpa only [mul_zero] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
