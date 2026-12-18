-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegRowsAlternated
public import TiltedIsing.Impl.Reference.PlaneOrientation
import all TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryLegShapeLoop
import TiltedIsing.Impl.RG.RouteBReferenceLoopCoordinates

/-! # Black-white exchange of a routed readout with retained legs

Exchanging the black and white cut slots (`exchangedFamily`, `exchangedPick`), swapping the two
colours and inverting the matching multiplies the routed readout of one matching by `(-1)^q`.
The shell, the retained momenta and the ordered source momenta are unchanged. This is the
routed-readout form of `planeConnectedWickSum_exchange`; it needs no integrability. -/

public section

open MeasureTheory
open scoped BigOperators
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The routed spectrum is odd under the exchange of the two derivative lists and the reversal of
the momentum. -/
theorem planeWickSpectrum_neg_swap (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (w : Bool)
    (dl el : List (Fin 2)) (p : ReferenceSamplingPlane) :
    planeWickSpectrum D g j w el dl (-p) = -planeWickSpectrum D g j w dl el p := by
  rw [planeWickSpectrum_eq_deriv, planeWickSpectrum_eq_deriv]
  have hE : planeSpectrumEquiv (packet7C3Parameters D) (-p) =
      -(planeSpectrumEquiv (packet7C3Parameters D) p) := map_neg _ _
  rw [hE, (packet7C3Parameters D).shellMultiplier_neg, neg_neg]
  ring

/-- Reversing the orientation of the lines relabels the routed loop integral. -/
private theorem legLoop_integral_reverse
    {V : Type*} [Fintype V] {q : ℕ} (G H : DiracConnectedIncidence V q)
    (e : Equiv.Perm (Fin q)) (hs : ∀ i, H.source (e i) = G.target i)
    (ht : ∀ i, H.target (e i) = G.source i) (a : V → ReferenceSamplingPlane)
    (ha : ∑ v, a v = 0) (F : (Fin q → ReferenceSamplingPlane) → ℂ) :
    (∫ k, F (H.routeMomenta a k) ∂(legLoopVolume H)) =
      ∫ k, F (fun i => -G.routeMomenta a k (e.symm i)) ∂(legLoopVolume G) := by
  classical
  have hRoute := G.integral_routeMomenta_reverse H e hs ht a ha F
  simp only [MeasureTheory.volume_pi] at hRoute
  calc
    _ = _ := (Eq.trans ?_ hRoute)
    _ = _ := ?_
  · unfold legLoopVolume
    rw [legLoop_pi_fintype_irrel]
  · unfold legLoopVolume
    rw [legLoop_pi_fintype_irrel]

/-- The routed readout of one matching under the black-white exchange. -/
theorem routeB_legReadout_exchange
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    {ℓ r q m : ℕ} {f src : Fin (r+1) → ℕ}
    (A : GaussianOccurrenceFamily (Fin (r+1)) (q+q+ℓ))
    (pick : Fin q ⊕ (Fin q ⊕ Fin ℓ) ≃ Σ v, Fin (f v))
    (χ ψ : Fin q → Bool) (dirs : ∀ v, Fin (f v) → List (Fin 2))
    (source : Fin m → Σ v, Fin (src v)) (U : ∀ v, VM (f v) (src v))
    (κ : Fin ℓ ⊕ Fin m → ReferenceSamplingPlane) (hκ : ∑ a, κ a = 0)
    (σ : Equiv.Perm (Fin q)) :
    planeRoutedReadoutTerm D g j (exchangedFamily A) (exchangedPick pick) 0 ψ χ dirs source U κ
        σ⁻¹ =
      (-1 : ℂ) ^ q * planeRoutedReadoutTerm D g j A pick 0 χ ψ dirs source U κ σ := by
  classical
  have hG := diracWickContractionGraph_exchanged A σ
  have hColour : (∀ i, ψ (σ⁻¹ i) = χ i) ↔ ∀ i, χ (σ i) = ψ i := by
    constructor
    · intro h i
      simpa using (h (σ i)).symm
    · intro h i
      simpa using (h (σ⁻¹ i)).symm
  by_cases hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤
  · have hc' : (diracWickContractionGraph (exchangedFamily A).blackVertex
        (exchangedFamily A).whiteVertex σ⁻¹).reachableSetoid = ⊤ := by rwa [hG]
    by_cases hm : ∀ i, χ (σ i) = ψ i
    · have hm' := hColour.mpr hm
      let G : DiracConnectedIncidence (Fin (r+1)) q :=
        diracWickConnectedIncidence 0 A.blackVertex A.whiteVertex σ hc
      let H : DiracConnectedIncidence (Fin (r+1)) q :=
        diracWickConnectedIncidence 0 (exchangedFamily A).blackVertex
          (exchangedFamily A).whiteVertex σ⁻¹ hc'
      let a := retainedCharge (retainedVertex pick source) κ
      have ha : ∑ v, a v = 0 := (retainedCharge_sum _ _).trans hκ
      have hCharge : retainedCharge (retainedVertex (exchangedPick pick) source) κ = a := by
        rw [retainedVertex_exchangedPick]
      let F (p : Fin q → ReferenceSamplingPlane) :=
        (∏ i, planeWickSpectrum D g j (ψ (σ⁻¹ i))
          (planeBlackDirs (exchangedPick pick) dirs (σ⁻¹ i))
          (planeWhiteDirs (exchangedPick pick) dirs i) (p i)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum (exchangedPick pick) source σ⁻¹ p κ v)
      let E (p : Fin q → ReferenceSamplingPlane) :=
        (∏ i, planeWickSpectrum D g j (χ (σ i)) (planeBlackDirs pick dirs (σ i))
          (planeWhiteDirs pick dirs i) (p i)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum pick source σ p κ v)
      have hMom (p : Fin q → ReferenceSamplingPlane) (v : Fin (r+1)) :
          planeLegMomentum (exchangedPick pick) source σ⁻¹ (fun i => -p (σ.symm i)) κ v =
            planeLegMomentum pick source σ p κ v := by
        funext l
        rcases l with l | l
        · dsimp only [planeLegMomentum]
          rcases hx : pick.symm ⟨v, l⟩ with b | w | k
          · have h : (exchangedPick pick).symm ⟨v, l⟩ = .inr (.inl b) := by
              apply (exchangedPick pick).symm_apply_eq.mpr
              rw [exchangedPick_inr_inl, ← hx, pick.apply_symm_apply]
            rw [h]
            simp [Equiv.Perm.inv_def]
          · have h : (exchangedPick pick).symm ⟨v, l⟩ = .inl w := by
              apply (exchangedPick pick).symm_apply_eq.mpr
              rw [exchangedPick_inl, ← hx, pick.apply_symm_apply]
            rw [h]
            simp [Equiv.Perm.inv_def]
          · have h : (exchangedPick pick).symm ⟨v, l⟩ = .inr (.inr k) := by
              apply (exchangedPick pick).symm_apply_eq.mpr
              rw [exchangedPick_inr_inr, ← hx, pick.apply_symm_apply]
            rw [h]
            rfl
        · rfl
      have hIntegrand (p : Fin q → ReferenceSamplingPlane) :
          F (fun i => -p (σ.symm i)) = (-1 : ℂ) ^ q * E p := by
        have hspec : (∏ i, planeWickSpectrum D g j (ψ (σ⁻¹ i))
            (planeBlackDirs (exchangedPick pick) dirs (σ⁻¹ i))
            (planeWhiteDirs (exchangedPick pick) dirs i) ((fun i => -p (σ.symm i)) i)) =
            (-1 : ℂ) ^ q * ∏ i, planeWickSpectrum D g j (χ (σ i)) (planeBlackDirs pick dirs (σ i))
              (planeWhiteDirs pick dirs i) (p i) := by
          rw [planeBlackDirs_exchangedPick, planeWhiteDirs_exchangedPick]
          rw [← Equiv.prod_comp σ]
          have hk (k : Fin q) : planeWickSpectrum D g j (ψ (σ⁻¹ (σ k)))
              (planeWhiteDirs pick dirs (σ⁻¹ (σ k))) (planeBlackDirs pick dirs (σ k))
              (-p (σ.symm (σ k))) =
              -planeWickSpectrum D g j (χ (σ k)) (planeBlackDirs pick dirs (σ k))
                (planeWhiteDirs pick dirs k) (p k) := by
            have e1 : σ⁻¹ (σ k) = k := by simp
            have e2 : σ.symm (σ k) = k := by simp
            rw [e1, e2]
            have := hm k
            rw [← this]
            exact planeWickSpectrum_neg_swap D g j _ _ _ _
          rw [Finset.prod_congr rfl fun k _ => hk k, Finset.prod_neg]
          simp
        change (∏ i, planeWickSpectrum D g j (ψ (σ⁻¹ i))
            (planeBlackDirs (exchangedPick pick) dirs (σ⁻¹ i))
            (planeWhiteDirs (exchangedPick pick) dirs i) ((fun i => -p (σ.symm i)) i)) *
          ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
            (planeLegMomentum (exchangedPick pick) source σ⁻¹ (fun i => -p (σ.symm i)) κ v) = _
        rw [hspec]
        simp only [hMom]
        ring
      have hSource (i : Fin q) : H.source (σ i) = G.target i := by
        change (exchangedFamily A).blackVertex (σ⁻¹ (σ i)) = A.whiteVertex i
        rw [exchangedFamily_blackVertex]
        simp
      have hTarget (i : Fin q) : H.target (σ i) = G.source i := by
        change (exchangedFamily A).whiteVertex (σ i) = A.blackVertex (σ i)
        rw [exchangedFamily_whiteVertex]
      have hInt := legLoop_integral_reverse G H σ hSource hTarget a ha F
      have hReadH := legLoop_readout_connected D g j (exchangedFamily A) (exchangedPick pick) ψ χ
        dirs source U κ σ⁻¹ hc' hm'
      have hReadG := legLoop_readout_connected D g j A pick χ ψ dirs source U κ σ hc hm
      rw [hCharge] at hReadH
      have h2 : (∫ k, F (H.routeMomenta a k) ∂(legLoopVolume H)) =
          (-1 : ℂ) ^ q * ∫ k, E (G.routeMomenta a k) ∂(legLoopVolume G) := by
        rw [hInt]
        simp_rw [hIntegrand]
        exact integral_const_mul _ _
      rw [hReadH, hReadG]
      refine Eq.trans (congrArg (fun x => (((σ⁻¹).sign : ℤˣ) : ℂ) *
        ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r+1) // v ≠ 0}) * x))) h2) ?_
      rw [Equiv.Perm.sign_inv]
      ring
    · have hm' := mt hColour.mp hm
      rw [legLoop_readout_zero D g j (exchangedFamily A) (exchangedPick pick) ψ χ dirs source U κ
        σ⁻¹ (.inr hm'), legLoop_readout_zero D g j A pick χ ψ dirs source U κ σ (.inr hm)]
      simp
  · have hc' : (diracWickContractionGraph (exchangedFamily A).blackVertex
        (exchangedFamily A).whiteVertex σ⁻¹).reachableSetoid ≠ ⊤ := by rwa [hG]
    rw [legLoop_readout_zero D g j (exchangedFamily A) (exchangedPick pick) ψ χ dirs source U κ
        σ⁻¹ (.inl hc'), legLoop_readout_zero D g j A pick χ ψ dirs source U κ σ (.inl hc)]
    simp

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
