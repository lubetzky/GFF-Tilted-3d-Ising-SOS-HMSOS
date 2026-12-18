-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarAdaptedUVConnected
public import TiltedIsing.Impl.RG.SharpTwoEdgeWardCarrierQuartic

/-! # GMT20 interaction in the adapted finite-shell transport

The finite-carrier interaction identity and the adapted shell transport apply
to the same interaction. This is a finite-volume identity; it does not identify
the continuum selected-measure endpoint.
-/

public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Reference

/-- The connected shell coefficients of the mapped GMT20 interaction transport
with the adapted covariance at every finite shell sequence and order. -/
theorem referencePlanar_gmt20_integerShell_connected
    (P : GMT20Parameters) (hP : P.HasHoneycombProfile) (lam : ℝ)
    (L : ℝ) (hL : 0 < L) (N : ℕ)
    (D : AdaptedInfraredCutoffData) (hχ : D.shell.chi = honeycombShellCutoff)
    (q : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → ℝ × ℝ)
    (chirality : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) → Bool)
    (js : List ℤ) (k : ℕ) :
    let b := fun i => ((infraredScale D.shell 0 : ℂ) *
      (if chirality i then Complex.I else -Complex.I))⁻¹
    let C : ℤ → Matrix _ _ ℂ := fun j => Matrix.of fun i l =>
      if i = l then referenceDensityShellProfilePropagator j (chirality i)
        (D.A ((infraredScale D.shell 0)⁻¹ • q i)) else 0
    let Cadapt : ℤ → Matrix _ _ ℂ := fun j => Matrix.of fun i l =>
      if i = l then (referencePlanar_adaptedIntegerShellCutoff D j (q i) : ℂ) /
        linearDispersion D.shell (if chirality i then 0 else 1) (q i) else 0
    diracSuccessiveConnectedCoefficient (js.map C)
      (ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
        (fun i l => if i = l then b i else 0)
        (fun i l => if i = l then 1 else 0))
        (GMT20Parameters.carrierMap hP hL N (P.scaledInteraction L (N : ℤ) lam))) k =
    ExteriorAlgebra.map (firstStepGaussianLinearGeneratorMap
      (fun i l => if i = l then b i else 0)
      (fun i l => if i = l then 1 else 0))
      (diracSuccessiveConnectedCoefficient (js.map Cadapt)
        (gmt20WardInteraction (P.toWard lam) L hL N) k) := by
  rw [GMT20Parameters.carrierMap_scaledInteraction hP lam hL N]
  exact referencePlanar_integerShellSequence_connected D hχ q chirality js _ k

end TiltedIsing.Impl.RG
