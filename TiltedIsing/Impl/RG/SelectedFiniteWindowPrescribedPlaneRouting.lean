-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRoutedLattice
import TiltedIsing.Impl.Reference.PlaneLeafSymbol

/-! # Routed plane symbols at a supplied shell ratio -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

/-- The spectrum of a differentiated line with its two oriented slot
momenta and supplied shell multiplier. -/
@[expose] noncomputable def planeWickSpectrumAtRatio
    (D : AdaptedInfraredCutoffData) (a : ℂ) (j : ℕ)
    (w : Bool) (dl el : List (Fin 2)) (p : ReferenceSamplingPlane) : ℂ :=
  (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) *
    (planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) p dl *
      planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (-p) el) *
    (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j a
      (if w then 1 else -1) (planeSpectrumEquiv (packet7C3Parameters D) p)

/-- At the generated entry the factored spectrum is the existing
differentiated plane spectrum. -/
theorem planeWickSpectrumAtRatio_generated
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (w : Bool) (dl el : List (Fin 2)) (p : ReferenceSamplingPlane) :
    planeWickSpectrumAtRatio D (nativeStepRatio D g j) j w dl el p =
      planeWickSpectrum D g j w dl el p :=
  (planeWickSpectrum_eq_deriv D g j w dl el p).symm

section Matchings

variable {r q t m : ℕ} {f src : Fin (r + 1) → ℕ}

/-- A connected colour-matched term with the supplied line spectra.
The sign and translation-area power agree with the positioned matching. -/
@[expose] noncomputable def planeRoutedReadoutTermAtRatio
    (D : AdaptedInfraredCutoffData) (a : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q)) : ℂ :=
  if hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤ then
    if _ : ∀ e, χ (σ e) = ψ e then
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ∫ k, (∏ e : Fin q, planeWickSpectrumAtRatio D a j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
              (planeWhiteDirs pick dirs e)
              ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                (retainedCharge (retainedVertex pick keepSource) κ) k e)) *
            ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
              (planeLegMomentum pick keepSource σ
                ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                  (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))
    else 0
  else 0

/-- Factor the two slot derivatives of each line in the routed integrand. -/
private theorem prod_planeWickSpectrum_atRatio (D : AdaptedInfraredCutoffData) (a : ℂ) (j : ℕ)
    (χ : Fin q → Bool) (dB dW : Fin q → List (Fin 2)) (σ : Equiv.Perm (Fin q))
    (mm : Fin q → ReferenceSamplingPlane) :
    ∏ e : Fin q, planeWickSpectrumAtRatio D a j (χ (σ e)) (dB (σ e)) (dW e) (mm e) =
      ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
          a (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (mm e)))) *
        ∏ e : Fin q, (planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (mm e) (dB (σ e)) *
          planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (-mm e) (dW e)) := by
  simp_rw [planeWickSpectrumAtRatio, planeSpectrumEquiv_apply]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  ring

/-- The plane integrand of a matching, as a product of shell multipliers and leaf symbol terms. -/
private theorem routed_integrand_eq_leafSymbols_atRatio (D : AdaptedInfraredCutoffData) (a : ℂ) (j : ℕ)
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (keepSource : Fin m → Σ i, Fin (src i))
    (χ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2)) (σ : Equiv.Perm (Fin q))
    (mm : Fin q → ReferenceSamplingPlane) (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ) :
    ((∏ e : Fin q, planeWickSpectrumAtRatio D a j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
          (planeWhiteDirs pick dirs e) (mm e)) *
      ∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum pick keepSource σ mm κ v) =
      ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q) *
        (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
          a (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (mm e)))) *
        ∏ v, planeLeafSymbolTerm (packet7C3Parameters D) (planeHalf_pos D) (U v) (dirs v)
          (planeLegMomentum pick keepSource σ mm κ v) := by
  rw [prod_planeWickSpectrum_atRatio]
  have h := prod_slot_derivFactor (packet7C3Parameters D) (planeHalf_pos D) pick keepSource σ mm κ dirs
  unfold planeLeafSymbolTerm
  have hsplit : (∏ v : Fin (r + 1), ((∏ l : Fin (f v), planeDerivFactor (packet7C3Parameters D)
        (planeHalf_pos D) (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (dirs v l)) *
        planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum pick keepSource σ mm κ v))) =
      (∏ v : Fin (r + 1), ∏ l : Fin (f v), planeDerivFactor (packet7C3Parameters D)
        (planeHalf_pos D) (planeLegMomentum pick keepSource σ mm κ v (.inl l)) (dirs v l)) *
        ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
          (planeLegMomentum pick keepSource σ mm κ v) := Finset.prod_mul_distrib
  rw [hsplit, h]
  ring

/-- Putting the retained derivatives into the routed term yields
the product of the shell multipliers and the differentiated leaves. -/
theorem planeRoutedReadoutTerm_atRatio_mul_retained_eq
    (D : AdaptedInfraredCutoffData) (a : ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + t))
    (pick : Fin q ⊕ (Fin q ⊕ Fin t) ≃ Σ i, Fin (f i)) (root : Fin (r + 1))
    (χ ψ : Fin q → Bool) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (κ : Fin t ⊕ Fin m → ReferenceSamplingPlane) (σ : Equiv.Perm (Fin q))
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e) :
    (∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
        planeRoutedReadoutTermAtRatio D a j A pick root χ ψ dirs keepSource U κ σ =
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root} *
          ((((packet7C3Parameters D).sqrtDisc : ℂ) /
              ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q *
            ∫ k, (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
                a (if χ (σ e) then 1 else -1)
                ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k e)))) *
              ∏ v, planeLeafSymbolTerm (packet7C3Parameters D) (planeHalf_pos D) (U v) (dirs v)
                (planeLegMomentum pick keepSource σ
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
              ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)))) := by
  unfold planeRoutedReadoutTermAtRatio
  rw [dite_eq_left hc, dite_eq_left hm]
  have hint : (∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
        ∫ k, (∏ e : Fin q, planeWickSpectrumAtRatio D a j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
              (planeWhiteDirs pick dirs e)
              ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                (retainedCharge (retainedVertex pick keepSource) κ) k e)) *
            ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
              (planeLegMomentum pick keepSource σ
                ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                  (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
            ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) =
      (((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q *
        ∫ k, (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
                a (if χ (σ e) then 1 else -1)
                ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k e)))) *
              ∏ v, planeLeafSymbolTerm (packet7C3Parameters D) (planeHalf_pos D) (U v) (dirs v)
                (planeLegMomentum pick keepSource σ
                  ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                    (retainedCharge (retainedVertex pick keepSource) κ) k) κ v)
              ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun k => ?_)
    have h := routed_integrand_eq_leafSymbols_atRatio D a j pick keepSource χ dirs σ
      ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
        (retainedCharge (retainedVertex pick keepSource) κ) k) κ U
    calc _ = ((∏ e : Fin q, planeWickSpectrumAtRatio D a j (χ (σ e)) (planeBlackDirs pick dirs (σ e))
              (planeWhiteDirs pick dirs e)
              ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                (retainedCharge (retainedVertex pick keepSource) κ) k e)) *
            ∏ a : Fin t, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D) (κ (.inl a))
          (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
            ∏ v, planeLeafReadout (packet7C3Parameters D) (planeHalf_pos D) (U v)
              (planeLegMomentum pick keepSource σ
                ((diracWickConnectedIncidence root A.blackVertex A.whiteVertex σ hc).routeMomenta
                  (retainedCharge (retainedVertex pick keepSource) κ) k) κ v) := by ring
      _ = _ := h
      _ = _ := by ring
  rw [mul_left_comm _ (((Equiv.Perm.sign σ : ℤ) : ℂ)), mul_left_comm _
    ((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^ Fintype.card {v : Fin (r + 1) // v ≠ root}), hint]

end Matchings

section Lattice

variable {r q n : ℕ} {f : Fin (r+1) → ℕ}

/-- The lattice-routed matching and the plane-routed matching agree
at the supplied entry of the same scalar history. -/
theorem latticeRouted_mul_eq_atRatio
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (j : ℕ)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (hret : ∀ a, (pick (.inr (.inr a))).1 = A.owner (Fin.natAdd (q + q) a))
    (d : Fin (r + 1) → ℕ) (hf : ∀ v, f v = d v + 2) (hd : ∀ v, (A.words v).length = d v + 2)
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (u : Fin (n + 1) → ℝ × ℝ) (χ ψ : Fin q → Bool)
    (hc : (diracWickContractionGraph A.blackVertex A.whiteVertex σ).reachableSetoid = ⊤)
    (hm : ∀ e, χ (σ e) = ψ e)
    (hchir : ∀ e, χ (σ e) =
      decide (packet7C3Chirality (referenceLatticeOrientedFlavor D (w e)) = 1))
    (hcons : ∑ i, infraredPhysicalMomenta D.shell.p α u i = 0)
    (hneutral : ∀ v, ∑ i, referenceFlavorCharge (routedSlotLabels σ w α ((A.words v).get i)) = 0)
    (U : ∀ v, VectorMeasure ((Fin (f v) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (dirs : ∀ v, Fin (f v) → List (Fin 2)) :
    ((((((packet7InitialRadius D / 2) ^ 2 : ℝ) : ℂ) ^
          Fintype.card {v : Fin (r + 1) // v ≠ A.owner (Fin.natAdd (q + q) 0)}) *
        ((((packet7C3Parameters D).sqrtDisc : ℂ) / ((packet7InitialRadius D / 2 : ℝ) : ℂ)) ^ q)) *
      packet7C3NativeWickRoutedIntegral D z j A σ w α u d hd
        (fun v β ℓ => planeLatticeLeaf D (U v) (dirs v) (fun x => β (Fin.cast (hf v) x))
          (fun x => ℓ (Fin.cast (hf v) x))) (fun _ _ => True)) =
      jetKernelOneStepDatumNormalization A *
        ((∏ a : Fin (n + 1), planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
            (planeRetainedMomenta α u (.inl a))
            (dirs (pick (.inr (.inr a))).1 (pick (.inr (.inr a))).2)) *
          planeRoutedReadoutTermAtRatio (src := fun _ => 0) D (z j) j A pick (A.owner (Fin.natAdd (q + q) 0))
            χ ψ dirs (noSource r) U (planeRetainedMomenta α u) σ) := by
  have hs := planeHalf_pos D
  rw [planeRoutedReadoutTerm_atRatio_mul_retained_eq (src := fun _ => 0) D (z j) j A pick
    (A.owner (Fin.natAdd (q + q) 0)) χ ψ dirs (noSource r) U
    (planeRetainedMomenta α u) σ hc hm]
  unfold packet7C3NativeWickRoutedIntegral
  rw [dite_eq_left hc]
  dsimp only
  have hcharge : A.wickCenterCharges σ D.shell.p w α u =
      retainedCharge (retainedVertex pick (noSource r)) (planeRetainedMomenta α u) := by
    funext v
    have h1 := wickCenterCharges_eq_retainedCharge A σ D.shell.p w α u v (hneutral v)
    rw [h1]
    have h2 : (fun k : Fin (n + 1) ⊕ Fin 0 =>
        Sum.elim (fun i => A.owner (Fin.natAdd (q + q) i)) finZeroElim k) =
        retainedVertex pick (noSource r) := by
      funext k
      rcases k with i | l
      · simp [retainedVertex, hret]
      · exact l.elim0
    rw [h2]
  rw [hcharge]
  set G := diracWickConnectedIncidence (A.owner (Fin.natAdd (q + q) 0)) A.blackVertex
    A.whiteVertex σ hc with hG
  set a := retainedCharge (retainedVertex pick (noSource r)) (planeRetainedMomenta α u)
    with ha
  have hint : ∀ (F : ({e : Fin q // e ∉ Set.range G.parentLine} → ReferenceSamplingPlane) → ℂ),
      (∀ k, F k =
        (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier (packet7InitialRadius D) j
          (z j) (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (G.routeMomenta a k e)))) *
        ∏ v, planeLeafSymbolTerm (src := fun _ => 0) (packet7C3Parameters D) (planeHalf_pos D)
          (U v) (dirs v) (planeLegMomentum pick (noSource r) σ (G.routeMomenta a k)
            (planeRetainedMomenta α u) v)) →
      (∫ k, F k) = ∫ k, (∏ e : Fin q, (packet7C3Parameters D).shellMultiplier
          (packet7InitialRadius D) j (z j) (if χ (σ e) then 1 else -1)
          ((packet7C3Parameters D).chartInv (referenceWickAngularMomentum (G.routeMomenta a k e)))) *
        ∏ v, planeLeafSymbolTerm (src := fun _ => 0) (packet7C3Parameters D) (planeHalf_pos D)
          (U v) (dirs v) (planeLegMomentum pick (noSource r) σ (G.routeMomenta a k)
            (planeRetainedMomenta α u) v)
        ∂(Measure.pi fun _ => (volume : Measure ReferenceSamplingPlane)) :=
    fun F hF => integral_congr_ae (ae_of_all _ hF)
  rw [hint]
  · ring
  · intro k
    rw [ite_eq_left hcons]
    have hmm : ∀ e, G.routeMomenta a k e =
        referenceWickCenterMomentum ((referenceWickAngularMomentum ∘ G.routeMomenta a k) e) := by
      intro e
      exact (referenceWickCenterMomentum_angular _).symm
    congr 1
    · refine Finset.prod_congr rfl fun e _ => ?_
      rw [← chirality_of_orientedFlavor D (w e), hchir e]
      rfl
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [ite_eq_left trivial]
      unfold planeLatticeLeaf
      congr 1
      funext x
      rcases x with x | l
      · simp only [Sum.elim_inl]
        rw [planeLegMomentum_inl_eq pick (noSource r) σ w α u (G.routeMomenta a k)
          (referenceWickAngularMomentum ∘ G.routeMomenta a k) hmm (planeRetainedMomenta α u)
          (fun a => rfl) v x]
        simp only [Function.comp_apply, routedSlotsEquiv_eq A pick hwords d hf hd v]
        have hx : Fin.cast (hf v).symm (Fin.cast (hf v) x) = x := Fin.ext rfl
        rw [hx]
        rfl
      · exact l.elim0

end Lattice

end TiltedIsing.Impl.Reference.Packet7R1
