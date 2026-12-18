-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedOrdinaryReciprocal
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedSourcedReciprocal

/-! # The nonzero reciprocal branch at every source order -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- The prepared successor of the sign-corrected reference prefix vanishes at nonzero
reciprocal transfer for every allowed source order. The ordinary word uses the sampled
bulk support and the positive-source words use the incoming Fourier identity. -/
theorem packet9RouteB_selectedPreparedReciprocal_of_proposition10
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
          ∀ {f m : ℕ} (hf : 2 ≤ f), Even f → m ≤ M →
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
  obtain ⟨S₀,hS₀,H₀⟩ := packet9RouteB_selectedOrdinaryReciprocal_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁,hS₁,H₁⟩ := packet9RouteB_selectedSourcedReciprocal_of_proposition10 support hsupport hPrinted
  refine ⟨min S₀ S₁,lt_min hS₀ hS₁,?_⟩
  intro W b s P hs band hBand hPi
  obtain ⟨δ₀,hδ₀,hOrd⟩ := H₀ P (hs.trans (min_le_left ..)) band hBand hPi
  obtain ⟨δ₁,hδ₁,hSource⟩ := H₁ P (hs.trans (min_le_right ..)) band hBand hPi
  refine ⟨min δ₀ δ₁,lt_min hδ₀ hδ₁,?_⟩
  intro i g hg A D F hfin c hF Z Q hz j M B hIncoming f m hf he hM α u η col
    hNeutral hu hη total hRec hNZ I x e a test
  by_cases hm : m = 0
  · subst m
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hf
    have hEmpty : total = ∑ l, infraredPhysicalMomenta D.shell.p α u l := by simp [total]
    have h := hOrd i g (hg.trans_le (min_le_left ..)) F hfin c hF (j+1) n α u hu
      (hEmpty ▸ hRec) (hEmpty ▸ hNZ)
    refine h.congr_fun fun y => ?_
    have hPin : x y ∘ Sum.inl = y.2.val := by
      funext l
      have hl : (nativeUVC3LatticeSlots (n+2) 0 hf).symm (.inl l) = l := by
        apply Fin.ext
        rfl
      exact congrArg y.2.val hl
    simp only [test, a, e, List.ofFn_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, hPin]
    rfl
  · exact hSource i g (hg.trans_le (min_le_right ..)) F hfin c hF hz j M B hIncoming
      hf he (Nat.pos_of_ne_zero hm) hM α u η col hNeutral hu hη hRec hNZ

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
