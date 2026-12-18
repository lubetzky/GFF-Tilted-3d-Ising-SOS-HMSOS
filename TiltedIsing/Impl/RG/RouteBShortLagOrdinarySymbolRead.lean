-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSignedFibreComparison
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedReceiverCertificate
public import TiltedIsing.Impl.RG.JetKernelSymbolJets
import TiltedIsing.Impl.RG.RouteBReferenceProjectedChildFactorial
import all TiltedIsing.Impl.RG.RouteBReferenceSeedOrdinary
import TiltedIsing.Impl.Reference.C3QuarticSeedPhysicalUnits

/-! # Ordinary incoming Fourier read of the prepared receiver -/

public section

open MeasureTheory TiltedIsing.Impl.Reference Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 PlaneContract

/-- The exact incoming clause identifies the ordinary receiver action on the
conserving shell with the sampled bulk symbol, including the field-unit factor. -/
theorem routeB_preparedOrdinarySymbol_of_incoming
    (D : AdaptedInfraredCutoffData) (j M : ℕ) (band : ℝ)
    (K : JetKernel D.shell.p) (Q : SourceWord → Raw) (B : SelectedPlaneWords)
    (hQ : Q [] = K.value)
    (hIn : Packet9RouteBPreparedIncomingOnBand D j band M Q (routeBReceiverAlternated B))
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hFin : K.FiniteAt κ ρ s)
    (n : ℕ) (he : Even (n+2)) (α : Fin (n+2) → Fin 4) (u : Fin (n+2) → ℝ × ℝ)
    (hα : ∑ l, referenceFlavorCharge (α l) = 0)
    (hu : ∀ l, momentumNorm (D.A (u l)) < 2 * infraredScale D.shell j)
    (hCons : ∑ l, infraredPhysicalMomenta D.shell.p α u l = 0) :
    (packet7C3SeedPhysicalFactor D (n+2) : ℂ) *
      receiverAction D B Fin.elim0 (planeColourOfLabel D ∘ α)
        (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l))
          Fin.elim0) = K.symbol (n+1) α u := by
  have hf : 2 ≤ n+2 := by omega
  have hRec : InfraredReciprocalMomentum ((∑ l, infraredPhysicalMomenta D.shell.p α u l) +
      ∑ l : Fin 0, referenceWickAngularMomentum (Fin.elim0 l)) := by
    simp only [hCons, Finset.sum_of_isEmpty, add_zero]
    exact ⟨0, 0, by simp; rfl⟩
  have hIn := hIn (n+2) 0 hf he (Nat.zero_le _) α u Fin.elim0 Fin.elim0 hα hu
    (fun l => l.elim0) hRec
  have hPin (y : RGAnchoredPositionTuple (n+1)) :
      (y.val ∘ (nativeUVC3LatticeSlots (n+2) 0 hf).symm) ∘ Sum.inl = y.val := by
    funext l
    exact congrArg y.val (Fin.ext rfl)
  simp only [Nat.add_zero, List.ofFn_zero, Finset.sum_of_isEmpty, add_zero,
    Finset.prod_of_isEmpty, mul_one, hPin] at hIn
  have hKRead := finiteSymbolHasSum hFin hκ hρ hs n α u
  rw [← hQ] at hKRead
  have hRead := hKRead.unique hIn
  rw [if_pos hCons] at hRead
  have hCancel := routeB_projectedChildFactorial_cancel D B Fin.elim0 α
    (Sum.elim (fun l => referenceWickCenterMomentum (jetLabelSign (α l) • u l)) Fin.elim0)
    (fun β => complexMeasure_isFiniteMeasure_variation _)
  simp only [Nat.factorial_zero, Nat.cast_one, div_one] at hRead hCancel
  exact hCancel.symm.trans (by simpa only [routeBReceiverAlternated] using hRead.symm)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
